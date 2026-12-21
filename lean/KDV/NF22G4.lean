import KDV.NF22F
import KDV.NF22G3

/-!
# Lemma 2.2(3) for every spanning triple (`stmt_lem22_row_form_gen`)

In the coordinates of the normal form `mkNF22gen`, `R₁(B) = R(B) F_r`, and the row form follows as for
`lem22_row_form`: `k_t = dim Σ_B im(R(B) F_r)` with the bounds of `kt_bounds`, `W` from an adapted splitting of the
column span, `T₂ R(B) F_r = 0` and `R₂bot Q₂₁ = 0` from `R Q = 0`.
-/

namespace KDV.NF22

open Matrix Module MLNC StageN Krylov

/-- **Lemma 2.2(3)** of the paper for every spanning triple (`stmt_lem22_row_form_gen`). -/
theorem lem22_row_form_gen : NF.stmt_lem22_row_form_gen := by
  intro K _ _ r c b L hA hrk B₀ B₁ B₂ h₀ h₁ h₂ hspan hmax hpos
  obtain ⟨N, α₁, β₁, γ₁, α₂, β₂, γ₂, hw0, hc1, hc2, hrq, hcase⟩ :=
    exists_coords L B₀ B₁ B₂ h₀ h₁ h₂ hspan hmax hpos
  have hHI := fun B (hB : B ∈ N.Qn) => MLNC.lem_higher_id K N.rq N.c' N.b' N.Qn N.Aq_mem N.rank_le B hB
  have hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hHI' : ∀ B ∈ N.Qn, ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0 := fun B hB => (hHI B hB).2
  obtain ⟨T, hKry⟩ := exists_terminal kcf N.setup N.Aq_mem hHI'
  obtain ⟨Cr⟩ := exists_comp (N.Fr T) (leftInv_Fr N T)
  obtain ⟨Cb⟩ := exists_comp (N.Fb T) (leftInv_Fb N T)
  obtain ⟨hLX, hLY⟩ := lpad_of_cases T hS hcase
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (MLNC.lem_higher_id K r c b L hA hrk B hB).2 0
  obtain ⟨hk1, hk2⟩ := kt_bounds N T hRQ hw0
  obtain ⟨DC⟩ := Stage1.exists_adaptedC (Cspan L (N.Fr T))
  have hR1 : ∀ B, NF.R1NF (mkNF22gen N T h₁ h₂ hspan hw0 hc1 hc2 hLX hLY hrq hS hHI' hKry Cr Cb) B =
      B.toBlocks₂₁ * N.Fr T := fun B => R1_gen Cr B.toBlocks₂₁
  refine ⟨mkNF22gen N T h₁ h₂ hspan hw0 hc1 hc2 hLX hLY hrq hS hHI' hKry Cr Cb, finrank K (Cspan L (N.Fr T)),
    DC.p', (compOfAdapted DC).e, (compOfAdapted DC).Srow,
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
