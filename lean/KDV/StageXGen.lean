import KDV.StageX
import KDV.SpecSyzGen

/-!
# The explicit Krylov stage for general blocks (`stmt_stage_explicit_gen`)

For a normalization `N` of `W` and a terminal configuration `T` (blocks `L_{ε_i}`, `z₀` zero columns) with `R₀ ΞY`
of full column rank (`R_i = Ψ(w_i)`), the bases `F_x = F_b|_X` and `F_r` satisfy
`Q(t w₀ + x w₁ + y w₂) F_x = F_r Q°(t, x, y)` (`Q°` the first `s` columns of `M(t, x, y)`). Completing `R₀ ΞY` to a
basis (`S₁ R₀ ΞY = 1`, `S₂ R₀ ΞY = 0`) gives `Wr = (S₁; S₂)` with `Wr R(t w₀ + x w₁ + y w₂) F_r = (R°(t, x, y); 0)`:
by the coefficient extraction (`StageF.coeffs`), `R (ΞX; 0) = −R₀ ΞY (x L_x + y L_y)`, and the rows killing
`R₀ ΞY` kill `R₁ ΞY` and `R₂ ΞY` (`explicit_gen_of`). When `k_t = r₁`, `R₀ ΞY` has full column rank
(`StageF.stage_e`). If `r_Q = 0`, there are no blocks and the data is empty (`explicit_zero`).
-/

namespace KDV
namespace StageN

open Matrix Module MLNC Krylov

variable {K : Type} [Field K]

namespace Norm

variable {ρ β γ : ℕ} {W : Submodule K (Pr K ρ β γ)} (N : Norm W) (T : KrylovTerminal N.setup)

/-- **The explicit terminal data** when `R₀ ΞY` has full column rank. -/
theorem explicit_gen_of [Infinite K] (hRQ : ∀ w ∈ W, w.2 * w.1 = 0) (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0)
    (hrk : (N.Ψ N.w₀ * T.ΞY).rank = Fintype.card (Σ i, Fin (T.ε i))) :
    SyzGen.StageExplicitGen W T.ε T.z0 (LinearMap.range (N.Fb T).mulVecLin)
      (LinearMap.range (N.Fr T).mulVecLin) := by
  -- the `R`-side
  obtain ⟨hc0, hc1, hc2, hcv⟩ := StageF.coeffs N.setup T _ _ _ (N.hR hRQ)
  set F₀ := N.Ψ N.w₀ * T.ΞY with hF₀
  have hinj : Function.Injective F₀.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have h1 := LinearMap.finrank_range_add_finrank_ker F₀.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 : F₀.rank = finrank K (LinearMap.range F₀.mulVecLin) := rfl
    omega
  obtain ⟨SF, hSF⟩ := Residual.exists_leftInv_of_injective F₀ hinj
  obtain ⟨p', F₂, S₁, S₂, -, h11, h12, h21, h22, hcard⟩ := Residual.extend_basis F₀ hSF
  let eW : Fin γ ≃ (Σ i, Fin (T.ε i)) ⊕ Fin p' :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum]; simp only [Fintype.card_fin] at hcard ⊢; omega)
  have hS₂R : ∀ M : Matrix (Fin γ) (Σ i, Fin (T.ε i)) K, (∀ v : Fin γ → K, v ᵥ* F₀ = 0 → v ᵥ* M = 0) →
      S₂ * M = 0 := by
    intro M hM
    refine Matrix.ext fun a b => ?_
    have hv : S₂ a ᵥ* F₀ = 0 := funext fun b' => congrFun (congrFun h21 a) b'
    exact congrFun (hM (S₂ a) hv) b
  have hS₂1 : S₂ * (N.Ψ N.w₁ * T.ΞY) = 0 := hS₂R _ fun v hv => (hcv v hv).1
  have hS₂2 : S₂ * (N.Ψ N.w₂ * T.ΞY) = 0 := hS₂R _ fun v hv => (hcv v hv).2
  -- `R(t, x, y) Ξ`
  have hG : ∀ t x y : K, (t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T =
      Matrix.fromCols (-(F₀ * (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0)))
        (t • F₀ + x • (N.Ψ N.w₁ * T.ΞY) + y • (N.Ψ N.w₂ * T.ΞY)) := by
    intro t x y
    rw [StageF.Xi, Matrix.mul_fromCols]
    congr 1
    · rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hc0, hc1, hc2]
      simp only [smul_zero, zero_add, Matrix.mul_add, Matrix.mul_smul, smul_neg, neg_add]
    · rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  have hS₁G : ∀ t x y : K, S₁ * ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T) =
      Matrix.fromCols (-(x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0))
        (t • 1 + x • (S₁ * (N.Ψ N.w₁ * T.ΞY)) + y • (S₁ * (N.Ψ N.w₂ * T.ΞY))) := by
    intro t x y
    rw [hG, Matrix.mul_fromCols, Matrix.mul_neg, ← Matrix.mul_assoc, h11, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, h11]
  have hS₂G : ∀ t x y : K, S₂ * ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T) = 0 := by
    intro t x y
    rw [hG, Matrix.mul_fromCols, Matrix.mul_neg, ← Matrix.mul_assoc, h21, Matrix.zero_mul, neg_zero,
      Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, h21, hS₂1, hS₂2]
    simp
  -- `Wr`
  set Wr : Matrix (Fin γ) (Fin γ) K := (Matrix.fromRows S₁ S₂).submatrix eW id with hWr
  have hWW : Wr * (Matrix.fromCols F₀ F₂).submatrix id eW = 1 := by
    rw [hWr, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.fromRows_mul_fromCols, h11, h12, h21,
      h22, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  have hR : ∀ t x y : K, (Wr * (t • N.w₀ + x • N.w₁ + y • N.w₂).2 * N.Fr T).reindex eW (Equiv.refl _) =
      Matrix.fromRows (SyzGen.RcircG T.ε T.z0 (S₁ * (N.Ψ N.w₁ * T.ΞY)) (S₁ * (N.Ψ N.w₂ * T.ΞY)) t x y) 0 := by
    intro t x y
    have hfr : (t • N.w₀ + x • N.w₁ + y • N.w₂).2 * N.Fr T =
        (t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T := by
      rw [N.snd_mul_Fr T, N.Ψ_lin]
    rw [Matrix.mul_assoc, hfr, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl, hWr,
      submatrix_rows_cancel, Matrix.fromRows_mul, hS₁G, hS₂G]
    rfl
  -- the `Q`-identity
  have hQ : ∀ t x y : K, (t • N.w₀ + x • N.w₁ + y • N.w₂).1 * (N.Fb T).submatrix id Sum.inl =
      N.Fr T * SyzGen.QcircG T.ε T.z0 T.Pst₁ T.Pst₂ t x y := by
    intro t x y
    have hM : (Mt T t x y).submatrix id Sum.inl = SyzGen.QcircG T.ε T.z0 T.Pst₁ T.Pst₂ t x y := by
      rw [SyzGen.QcircG, add_assoc]
      ext i j
      rcases i with i | i <;> rfl
    rw [← sub_cols_mul, N.fst_mul_Fb_lin T hS, sub_cols_mul, hM]
  -- left inverses
  have hLr : (T.Λ.submatrix id N.er * N.U₁) * N.Fr T = 1 := by
    show T.Λ.submatrix id N.er * N.U₁ * (N.U₁⁻¹ * (Ξ T).submatrix N.er id) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc N.U₁, Matrix.mul_nonsing_inv _ N.hU₁, Matrix.one_mul,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    exact T.hΛ
  have hLb : ((Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0 (1 : Matrix (Fin N.b') (Fin N.b') K)).submatrix id N.eb *
      N.V₁⁻¹) * N.Fb T = 1 := by
    show (Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0 (1 : Matrix (Fin N.b') (Fin N.b') K)).submatrix id N.eb *
      N.V₁⁻¹ * (N.V₁ * (Zb T).submatrix N.eb id) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc N.V₁⁻¹, Matrix.nonsing_inv_mul _ N.hV₁, Matrix.one_mul,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Zb, Matrix.fromBlocks_multiply, N.leftInv_X T]
    simp [Matrix.fromBlocks_one]
  refine ⟨T.hε, N.w₀, N.w₁, N.w₂, (N.Fb T).submatrix id Sum.inl, N.Fr T, T.Pst₁, T.Pst₂,
    S₁ * (N.Ψ N.w₁ * T.ΞY), S₁ * (N.Ψ N.w₂ * T.ΞY), p', eW, Wr, N.hw₀, N.hw₁, N.hw₂, N.hspan, rfl,
    ⟨T.Λ.submatrix id N.er * N.U₁, hLr⟩, fun v => ?_,
    ⟨((Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0 (1 : Matrix (Fin N.b') (Fin N.b') K)).submatrix id N.eb *
      N.V₁⁻¹).submatrix Sum.inl id, ?_⟩, Matrix.isUnit_det_of_right_inverse hWW, hQ, hR⟩
  · refine ⟨(1 : Matrix (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ Fin N.b')
      (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ Fin N.b') K).submatrix id Sum.inl *ᵥ v, ?_⟩
    show N.Fb T *ᵥ _ = _
    rw [Matrix.mulVec_mulVec, ← sub_cols_mul, Matrix.mul_one]
  · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hLb, Matrix.submatrix_one _ Sum.inl_injective]

end Norm

/-- A space of dimension at most `3` is spanned by three of its elements. -/
theorem exists_span3_of_le {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] {W : Submodule K M}
    (hdim : finrank K W ≤ 3) :
    ∃ w₀ w₁ w₂ : M, w₀ ∈ W ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ ∀ w ∈ W, ∃ t x y : K, w = t • w₀ + x • w₁ + y • w₂ := by
  by_cases hW : W = ⊥
  · refine ⟨0, 0, 0, W.zero_mem, W.zero_mem, W.zero_mem, fun w hw => ⟨0, 0, 0, ?_⟩⟩
    rw [hW, Submodule.mem_bot] at hw
    simp [hw]
  · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨w₁, w₂, h₁, h₂, hsp, -⟩ := exists_span3 ha ha0 hdim
    exact ⟨a, w₁, w₂, ha, h₁, h₂, hsp⟩

/-- **The empty explicit data**: no blocks, no zero columns, `U` everything and `V = 0`. -/
theorem explicit_zero {ρ β γ : ℕ} {W : Submodule K (Pr K ρ β γ)} (hdim : finrank K W ≤ 3) :
    SyzGen.StageExplicitGen W (Fin.elim0 : Fin 0 → ℕ) 0 ⊤ ⊥ := by
  obtain ⟨w₀, w₁, w₂, h₀, h₁, h₂, hsp⟩ := exists_span3_of_le hdim
  let eW : Fin γ ≃ SyzGen.YI (Fin.elim0 : Fin 0 → ℕ) ⊕ Fin γ :=
    Fintype.equivOfCardEq (by simp)
  refine ⟨fun i => i.elim0, w₀, w₁, w₂, 0, 0, 0, 0, 0, 0, γ, eW, 1, h₀, h₁, h₂, hsp, ?_, ⟨0, ?_⟩,
    fun _ => Submodule.mem_top, ⟨0, ?_⟩, by simp, fun t x y => by rw [Matrix.mul_zero, Matrix.zero_mul],
    fun t x y => ?_⟩
  · rw [eq_bot_iff]
    rintro _ ⟨v, rfl⟩
    simp
  · ext i j
    rcases i with (⟨i, _⟩ | i) | ⟨i, _⟩ <;> exact i.elim0
  · ext i j
    rcases i with ⟨i, _⟩ | i <;> exact i.elim0
  · ext i j
    rcases j with (⟨j, _⟩ | j) | ⟨j, _⟩ <;> exact j.elim0

end StageN

open Matrix Module MLNC Krylov StageN

/-- **The explicit Krylov stage** for general blocks, from `[Tom26c, Theorem 1.4(1)]`, the Kronecker canonical form
and the bound `RQQBound`. -/
theorem stage_explicit_gen_of (h2 : H_dim2) (hK : H_KCF) (hE4 : RQQBound) : SyzGen.stmt_stage_explicit_gen := by
  intro K _ _ ρ β γ W hdim hRQ rQ
  have hbdd : BddAbove ((fun w : Pr K ρ β γ => w.1.rank) '' (W : Set (Pr K ρ β γ))) :=
    ⟨ρ, by rintro _ ⟨w, -, rfl⟩; simpa using w.1.rank_le_card_height⟩
  rcases Nat.eq_zero_or_pos rQ with h0 | hpos
  · -- `r_Q = 0`
    have hQ0 : ∀ w ∈ W, LinearMap.range w.1.mulVecLin = ⊥ := by
      intro w hw
      have h1 : w.1.rank ≤ rQ := le_csSup hbdd ⟨w, hw, rfl⟩
      have h1' : finrank K (LinearMap.range w.1.mulVecLin) = 0 := by
        change w.1.rank = 0
        omega
      exact Submodule.finrank_eq_zero.mp h1'
    have hmem : ∀ w ∈ W, ∀ u : Fin β → K, w.1 *ᵥ u ∈ (⊥ : Submodule K (Fin ρ → K)) := by
      intro w hw u
      have hu : w.1 *ᵥ u ∈ LinearMap.range w.1.mulVecLin := ⟨u, rfl⟩
      rwa [hQ0 w hw] at hu
    have hncrk : ncrkOver K ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1) ''
        (W : Set (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K))) = 0 := by
      apply Nat.le_zero.mp
      apply Popcount.ncrk_le_of_hasComp
      refine ⟨⊤, ⊥, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩ u -
        exact hmem w hw u
      · rw [finrank_bot, finrank_top, Module.finrank_fin_fun, Fintype.card_fin]
        omega
    refine ⟨0, 0, 0, 0, 0, 0, ⊤, ⊥, fun w hw u _ => hmem w hw u, by simp, ?_, by omega, Nat.zero_le _, ?_,
      by omega, ⟨0, W.zero_mem, Nat.zero_le _⟩, ?_, rfl, le_refl _, fun _ => rfl, le_refl _, ?_⟩
    · rw [finrank_top, Module.finrank_fin_fun]
      omega
    · rw [hncrk]
      exact Nat.zero_le _
    · intro w hw
      simp [Submodule.map_top, hQ0 w hw]
    · intro kt
      have hkt : kt = 0 := by
        apply Nat.le_zero.mp
        calc kt ≤ finrank K (⊥ : Submodule K (Fin γ → K)) := by
              apply Submodule.finrank_mono
              rw [Submodule.span_le]
              intro v hv
              simp only [Set.mem_iUnion] at hv
              obtain ⟨w, -, hv⟩ := hv
              rwa [Submodule.map_bot] at hv
          _ = 0 := finrank_bot K _
      refine ⟨by omega, ⟨0, W.zero_mem, by omega⟩, by omega, fun d E _ => by omega, fun _ => ?_⟩
      exact ⟨0, Fin.elim0, by simp, by simp, explicit_zero hdim⟩
  · -- `r_Q ≥ 1`
    obtain ⟨N, hN⟩ := exists_norm hdim hpos
    have hHI := fun B (hB : B ∈ N.Qn) => MLNC.lem_higher_id K N.rq N.c' N.b' N.Qn N.Aq_mem N.rank_le B hB
    have hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
    have hHI' : ∀ B ∈ N.Qn, ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0 :=
      fun B hB => (hHI B hB).2
    obtain ⟨T, hKry⟩ := exists_terminal hK N.setup N.Aq_mem hHI'
    have hRt := N.hR hRQ
    obtain ⟨he1, he2, he3⟩ := StageF.stage_e N.setup T _ _ _ hRt
    have hg := StageF.stage_g N.setup T _ _ _ hRt
    obtain ⟨k, hk, hkf⟩ := StageF.stage_f h2 N.setup T hS _ _ _ hRt
    have hrQ : rQ = N.rq := hN.symm
    have hβ : β = N.rq + N.b' := by
      have := Fintype.card_congr N.eb
      simpa using this
    have hX := N.card_X_le T
    have hXe := card_X_eq T
    have hm1 := m1one_le T
    refine ⟨Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0), Fintype.card (Σ i, Fin (T.ε i)), T.z0,
      sSup ((fun Y : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K => Y.toBlocks₁₂.rank) ''
        (N.Qn : Set _)), T.k, (Finset.univ.filter fun i => T.ε i = 1).card,
      LinearMap.range (N.Fb T).mulVecLin, LinearMap.range (N.Fr T).mulVecLin,
      fun w hw u hu => N.comp_mem T hS hw hu, ?_, ?_, N.card_Y_add_le T, by omega, ?_, T.hrQQ, ?_, ?_, by omega,
      hm1, fun h => ?_, hE4 K N.rq N.c' N.b' N.Qn N.setup T hS, ?_⟩
    · have := (N.Fr T).rank_le_card_width
      rw [Fintype.card_sum] at this
      exact this
    · have h1 := N.rank_Fb T
      change β - (N.Fb T).rank ≤ rQ - _
      rw [h1]
      omega
    · rw [hrQ]
      exact N.ncrk_fst_le_QQ h2 hdim hS
    · refine ⟨N.w₀, N.hw₀, ?_⟩
      rw [N.map_eq_range T]
      exact N.le_rank_w₀ T
    · intro w hw
      rw [N.map_eq_range T]
      exact N.rank_le_s T hS hHI' hKry hw
    · rw [card_Y (eps_one_of T h)]
    · intro kt
      have hkt : kt = finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
          Set.range ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T).mulVecLin)) :=
        congrArg (fun S : Submodule K (Fin γ → K) => finrank K S) (N.kt_eq T)
      have hncrk : ncrkOver K ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1) ''
          (W : Set (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K))) ≤ k :=
        Popcount.ncrk_le_of_hasComp _ (N.hasComp_fst hk)
      refine ⟨by omega, ⟨N.w₀, N.hw₀, ?_⟩, by omega, ?_, ?_⟩
      · rw [range_map_mulVecLin]
        change kt ≤ (N.w₀.2 * N.Fr T).rank
        rw [N.snd_mul_Fr T]
        omega
      · intro d E hE
        have h1 := StageF.drow_le_of_range_le N.w₀.2 N.w₁.2 N.w₂.2 (N.Fr T) E hE.symm.le
        rw [N.drow_Fr T] at h1
        rw [N.drow_W E]
        omega
      · intro hkt1
        have hrk : (N.Ψ N.w₀ * T.ΞY).rank = Fintype.card (Σ i, Fin (T.ε i)) := by
          have := (N.Ψ N.w₀ * T.ΞY).rank_le_card_width
          omega
        exact ⟨T.k, T.ε, rfl, rfl, N.explicit_gen_of T hRQ hS hrk⟩

end KDV
