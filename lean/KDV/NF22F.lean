import KDV.NF22E

/-!
# Lemma 2.2(3): the row form (`stmt_lem22_row_form`)

In the coordinates of the normal form `mkNF22`: `R₁(B) = R(B) F_r`, and its column span is
`C = Σ_B im(R(B) F_r)`, of dimension `k_t ≤ rank(R(B₀) F_r)`, `k_t ≤ |YI|` (`kt_bounds`, from the Krylov stage (e)).
An adapted splitting `(T₁; T₂)` of `C` gives `W`; then `T₂ R(B) F_r = 0`, and `R₂bot Q₂₁ = 0` from `R Q = 0`.
-/

namespace KDV.NF22

open Matrix Module MLNC StageN Krylov

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- `dim C ≤ rank(R(B₀) F_r)` and `dim C ≤ |YI|` for `C = Σ_B im(R(B) F_r)`. -/
theorem kt_bounds [Infinite K] (N : Norm (L.map (Params.pr1 K r c b))) (T : KrylovTerminal N.setup)
    (hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0) (hw0 : N.w₀ = Params.pr1 K r c b B₀) :
    finrank K (Cspan L (N.Fr T)) ≤ (B₀.toBlocks₂₁ * N.Fr T).rank ∧
      finrank K (Cspan L (N.Fr T)) ≤ Fintype.card (SyzGen.YI T.ε) := by
  have hRQ' : ∀ w ∈ L.map (Params.pr1 K r c b), w.2 * w.1 = 0 := by
    rintro _ ⟨B, hB, rfl⟩
    exact hRQ B hB
  obtain ⟨h1, h2, h3⟩ := StageF.stage_e N.setup T (N.Ψ N.w₀) (N.Ψ N.w₁) (N.Ψ N.w₂) (N.hR hRQ')
  have hC : Cspan L (N.Fr T) = Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T).mulVecLin) := by
    rw [← N.kt_eq T, Cspan, Submodule.map_coe, Set.biUnion_image]
    congr 1
    refine Set.iUnion₂_congr fun B _ => ?_
    rw [range_map_mulVecLin, LinearMap.coe_range]
    rfl
  have h0 : N.Ψ N.w₀ * StageF.Xi T = B₀.toBlocks₂₁ * N.Fr T := by
    rw [← N.snd_mul_Fr T, hw0]
    rfl
  rw [h0] at h3
  rw [hC]
  exact ⟨h1.trans h3, h1.trans h2⟩

/-- **Lemma 2.2(3)** of the paper (`stmt_lem22_row_form`). -/
theorem lem22_row_form : NF.stmt_lem22_row_form := by
  intro K _ _ r c b L hA hrk B₀ B₁ B₂ h₀ h₁ h₂ hspan hli hmax hpos
  obtain ⟨N, hw0, hw1, hw2, hrq⟩ := norm_of_triple L B₀ B₁ B₂ h₀ h₁ h₂ hspan hli hmax hpos
  have hHI := fun B (hB : B ∈ N.Qn) => MLNC.lem_higher_id K N.rq N.c' N.b' N.Qn N.Aq_mem N.rank_le B hB
  have hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hHI' : ∀ B ∈ N.Qn, ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0 := fun B hB => (hHI B hB).2
  obtain ⟨T, hKry⟩ := exists_terminal kcf N.setup N.Aq_mem hHI'
  obtain ⟨Cr⟩ := exists_comp (N.Fr T) (leftInv_Fr N T)
  obtain ⟨Cb⟩ := exists_comp (N.Fb T) (leftInv_Fb N T)
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (MLNC.lem_higher_id K r c b L hA hrk B hB).2 0
  obtain ⟨hk1, hk2⟩ := kt_bounds N T hRQ hw0
  obtain ⟨DC⟩ := Stage1.exists_adaptedC (Cspan L (N.Fr T))
  have hR1 : ∀ B, NF.R1NF (mkNF22 N T h₁ h₂ hspan hw0 hw1 hw2 hrq hS hHI' hKry Cr Cb) B =
      B.toBlocks₂₁ * N.Fr T := fun B => R1_gen Cr B.toBlocks₂₁
  refine ⟨mkNF22 N T h₁ h₂ hspan hw0 hw1 hw2 hrq hS hHI' hKry Cr Cb, finrank K (Cspan L (N.Fr T)), DC.p',
    (compOfAdapted DC).e, (compOfAdapted DC).Srow,
    Matrix.isUnit_det_of_right_inverse (compOfAdapted DC).Srow_mul_Fcol, fun B hB => ?_, fun B hB => ?_, ?_, ?_,
    ?_, hk2⟩
  · show (((compOfAdapted DC).Srow * B.toBlocks₂₁ * Cr.Srow⁻¹).reindex (compOfAdapted DC).e Cr.e).toBlocks₂₁ = 0
    rw [blocks_row, Matrix.toBlocks_fromBlocks₂₁]
    exact low_zero DC le_rfl hB
  · show (((compOfAdapted DC).Srow * B.toBlocks₂₁ * Cr.Srow⁻¹).reindex (compOfAdapted DC).e Cr.e).toBlocks₂₂ *
      ((Cr.Srow * B.toBlocks₁₂ * Tmat N T Cb).reindex Cr.e (Cb.e.trans (Equiv.sumComm _ _))).toBlocks₂₁ = 0
    rw [blocks_row, Matrix.toBlocks_fromBlocks₂₂, Tmat, Q21_gen]
    exact bot_mul_zero Cr DC.T₂ _ _ _ (hRQ B hB) (low_zero DC le_rfl hB)
  · simp only [hR1]
    exact crk_eq h₀ hk1
  · refine congrArg (fun S : Submodule K (Fin c → K) => finrank K S) ?_
    simp only [hR1]
    rfl
  · simp only [hR1]
    exact ncrk_eq _ h₀ hk1

end KDV.NF22
