import KDV.NF23A

/-!
# `r_R' ≥ 1` in Lemma 2.3 (`stmt_lem23_rR_pos`)

If `R_{2,bot} ≡ 0`, the rows of `W R` below `R_{1,top}` vanish, so `R(L)` has the compression `(F^r, W⁻¹ F^{k_t})`
and `N ≤ ncrk R(L) ≤ k_t` (Lemma 3.1(2)). Since `k_t = crk(R₁) ≤ r_R` and `k_t ≤ r₁* ≤ s* ≤ rank Q(B₀) ≤ r_Q`, and
`r_Q + r_R ≤ r` (Lemma 3.1(2)), this gives `2N ≤ r`.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

variable {K : Type} [Field K]

theorem eq_zero_of_rank_eq_zero {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n K)
    (h : M.rank = 0) : M = 0 := by
  have hr : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have hv : M *ᵥ Pi.single j 1 ∈ LinearMap.range M.mulVecLin := ⟨_, rfl⟩
  rw [hr, Submodule.mem_bot] at hv
  have e := congrFun hv i
  rw [Matrix.mulVec_single_one] at e
  exact e

theorem card_YI_le {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) : Fintype.card (YI ε) ≤ Fintype.card (XI ε z0) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have : ∑ i, ε i ≤ ∑ i, (ε i + 1) := Finset.sum_le_sum fun i _ => Nat.le_succ _
  omega

/-- **`r_R' ≥ 1`** (`stmt_lem23_rR_pos`). -/
theorem lem23_rR_pos : stmt_lem23_rR_pos := by
  intro K _ _ r c b L hA hrk N hN B₀ B₁ B₂ hB₀ F kt c'' eW W hW hW0 hkt hktY
  have hNdef : N = (EightFifths.ncrkB L : ℤ) - r := rfl
  obtain ⟨hsum, hHI2⟩ := MLNC.lem_higher_id_2 K r c b L hA hrk
  have hNR : EightFifths.ncrkB L ≤ r + ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      B.toBlocks₂₁) '' (L : Set _)) := hHI2.trans (Nat.add_le_add_left (min_le_right _ _) _)
  by_contra hlt
  rw [not_le] at hlt
  -- `R_{2,bot} ≡ 0`
  have hbdd2 : BddAbove ((fun B => (R2botNF F eW W B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) :=
    ⟨c'', by rintro _ ⟨B, -, rfl⟩; simpa using (R2botNF F eW W B).rank_le_card_height⟩
  have h0 : ∀ B ∈ L, R2botNF F eW W B = 0 := by
    intro B hB
    apply eq_zero_of_rank_eq_zero
    have h1 : (R2botNF F eW W B).rank ≤
        sSup ((fun B => (R2botNF F eW W B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) :=
      le_csSup hbdd2 ⟨B, hB, rfl⟩
    omega
  -- the rows below `R_{1,top}` vanish
  have hrows : ∀ B ∈ L, ∀ (k : Fin c'') (j : Fin r), (W * B.toBlocks₂₁) (eW.symm (Sum.inr k)) j = 0 := by
    intro B hB k j
    have hY : ∀ j' : Fin r, (W * B.toBlocks₂₁ * F.S⁻¹) (eW.symm (Sum.inr k)) j' = 0 := by
      intro j'
      rcases hj : F.eR j' with j₁ | j₂
      · have e := congrFun (congrFun (hW0 B hB) k) j₁
        simp only [Matrix.toBlocks₂₁, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
          Matrix.zero_apply] at e
        rw [← hj, Equiv.symm_apply_apply] at e
        exact e
      · have e := congrFun (congrFun (h0 B hB) k) j₂
        simp only [R2botNF, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
          Matrix.zero_apply] at e
        rw [← hj, Equiv.symm_apply_apply] at e
        exact e
    have hS : W * B.toBlocks₂₁ = W * B.toBlocks₂₁ * F.S⁻¹ * F.S := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ F.hS, Matrix.mul_one]
    rw [hS, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [hY l, zero_mul]
  -- the compression of `R(L)` of size `k_t`
  let Sel : Matrix (Fin c) (Fin kt) K := Matrix.of fun p i => if p = eW.symm (Sum.inl i) then 1 else 0
  have hcomp : ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)) ≤
      kt := by
    apply Popcount.ncrk_le_of_hasComp
    refine ⟨⊤, LinearMap.range (W⁻¹ * Sel).mulVecLin, ?_, ?_⟩
    · rintro _ ⟨B, hB, rfl⟩ u -
      set z := (W * B.toBlocks₂₁) *ᵥ u with hz
      have hzS : z = Sel *ᵥ fun i => z (eW.symm (Sum.inl i)) := by
        funext p
        simp only [Matrix.mulVec, dotProduct, Sel, Matrix.of_apply, ite_mul, one_mul, zero_mul]
        rcases hp : eW p with i₀ | k
        · have hp' : p = eW.symm (Sum.inl i₀) := by rw [← hp, Equiv.symm_apply_apply]
          rw [Finset.sum_eq_single i₀ (fun i _ hi => by
            rw [ite_eq_right]
            rw [hp']
            exact fun h => hi (Sum.inl_injective (eW.symm.injective h)).symm) (by simp), ite_eq_left hp', hp']
        · have hp' : p = eW.symm (Sum.inr k) := by rw [← hp, Equiv.symm_apply_apply]
          rw [Finset.sum_eq_zero fun i _ => by
            rw [ite_eq_right]
            rw [hp']
            exact fun h => Sum.inr_ne_inl (eW.symm.injective h)]
          rw [hz, hp']
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun j _ => by rw [hrows B hB k j, zero_mul]
      refine ⟨fun i => z (eW.symm (Sum.inl i)), ?_⟩
      show (W⁻¹ * Sel) *ᵥ _ = B.toBlocks₂₁ *ᵥ u
      rw [← Matrix.mulVec_mulVec, ← hzS, hz, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hW, Matrix.one_mul]
    · rw [finrank_top, Module.finrank_fin_fun, Fintype.card_fin, Nat.sub_self, add_zero]
      simpa using LinearMap.finrank_range_le (W⁻¹ * Sel).mulVecLin
  -- `k_t ≤ r_R`, `k_t ≤ r_Q`
  have hbddR : BddAbove ((fun X : Matrix (Fin c) (Fin r) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _))) :=
    ⟨r, by rintro _ ⟨X, -, rfl⟩; simpa using X.rank_le_card_width⟩
  have hbddQ : BddAbove ((fun X : Matrix (Fin r) (Fin b) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _))) :=
    ⟨r, by rintro _ ⟨X, -, rfl⟩; simpa using X.rank_le_card_height⟩
  have hktR : kt ≤ sSup ((fun X : Matrix (Fin c) (Fin r) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _))) := by
    rw [← hkt]
    refine csSup_le ⟨_, _, hA, rfl⟩ ?_
    rintro _ ⟨B, hB, rfl⟩
    calc (R1NF F B).rank ≤ (B.toBlocks₂₁ * F.S⁻¹).rank := by
          rw [R1NF]
          calc (((B.toBlocks₂₁ * F.S⁻¹).reindex (Equiv.refl _) F.eR).toCols₁).rank ≤
              ((B.toBlocks₂₁ * F.S⁻¹).reindex (Equiv.refl _) F.eR).rank :=
                Matrix.rank_submatrix_le _ id Sum.inl
            _ = (B.toBlocks₂₁ * F.S⁻¹).rank := Matrix.rank_reindex _ _ _
      _ ≤ B.toBlocks₂₁.rank := Matrix.rank_mul_le_left _ _
      _ ≤ _ := le_csSup hbddR ⟨_, ⟨B, hB, rfl⟩, rfl⟩
  have hktQ : kt ≤ sSup ((fun X : Matrix (Fin r) (Fin b) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _))) := by
    have h1 := card_YI_le F.ε F.z0
    have h2 := F.hq
    have h3 : B₀.toBlocks₁₂.rank ≤ _ := le_csSup hbddQ ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
    omega
  have := hNR.trans (Nat.add_le_add_left hcomp _)
  omega

end NF
end KDV
