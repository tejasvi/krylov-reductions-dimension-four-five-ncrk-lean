import KDV.Spec2
import MLNC.Popcount

/-!
# Linear algebra for the residual compression bound

* `finrank_comap_le`: `dim f⁻¹(W) ≤ dim (W ∩ im f) + dim ker f`.
* `exists_adapted`: a subspace `V ⊆ K^ι` in adapted coordinates, `K^ι = V ⊕ V'` with embeddings `E₁, E₂` and
  coordinate maps `T₁, T₂` (`E₁ T₁ + E₂ T₂ = 1`, `T_i E_j = δ_{ij}`, `T₂ V = 0`, `im E₁ ⊆ V`).
* `rank_residual_le`: for `𝓜 = (P₂₁ Q₂₁; R₁ 0)` with `R₁ Q₁₂ = 0`, `(R₁ P₁₁ + R₂ P₂₁) Q₁₂ = 0` and
  `R₁ Q₁₁ + R₂ Q₂₁ = 0`: `rank 𝓜 + rank (R₁ R₂) + rank Q₁₂ ≤ p' + p + rank R₁`. With `W = im Q₁₂ ⊕ K^q`,
  `𝓜(W)` lies in `{x : R₂ x ∈ im R₁} ⊕ 0`, whose dimension is `p' − rank (R₁ R₂) + rank R₁`, and
  `rank 𝓜 ≤ dim 𝓜(W) + codim W` (Sylvester's inequality).
* Compressions, ranks and row spans are unchanged by reindexing (`hasComp_of_reindex`, `sSup_rank_reindex`,
  `finrank_rowSpan_le_reindex`).
* `exists_generic3`: over an infinite field, three rank conditions on linear images, each attained in `L`, are
  attained at a common point of `L` (along lines, each fails for finitely many parameters).
-/

namespace KDV
namespace Residual

open Matrix Module MLNC

variable {K : Type} [Field K]

/-! ### Dimension counts -/

/-- `dim f⁻¹(W) ≤ dim (W ∩ im f) + dim ker f`. -/
theorem finrank_comap_le {M₁ M₂ : Type} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [FiniteDimensional K M₁] [FiniteDimensional K M₂] (f : M₁ →ₗ[K] M₂) (W : Submodule K M₂) :
    finrank K (W.comap f) ≤ finrank K (W ⊓ LinearMap.range f : Submodule K M₂) + finrank K (LinearMap.ker f) := by
  have hc : W.comap f = (W ⊓ LinearMap.range f).comap f := by
    ext x
    simp [Submodule.mem_comap]
  have H := LinearMap.lift_rank_comap_le (f := f) (W ⊓ LinearMap.range f)
  rw [← hc] at H
  simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at H
  exact_mod_cast H

/-- `dim W ≤ dim f(W) + dim ker f`. -/
theorem finrank_le_map_add {M₁ M₂ : Type} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [FiniteDimensional K M₁] [FiniteDimensional K M₂] (f : M₁ →ₗ[K] M₂) (W : Submodule K M₁) :
    finrank K W ≤ finrank K (W.map f) + finrank K (LinearMap.ker f) := by
  have h1 := Submodule.finrank_mono (Submodule.le_comap_map f W)
  have h2 := finrank_comap_le f (W.map f)
  have h3 := Submodule.finrank_mono (inf_le_left : W.map f ⊓ LinearMap.range f ≤ W.map f)
  omega

theorem rank_add_le_res {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have h : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := LinearMap.ext fun v => Matrix.add_mulVec A B v
  rw [h]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-! ### Adapted coordinates -/

/-- **Adapted coordinates** for a subspace `V ⊆ K^ι`. -/
theorem exists_adapted {ι : Type} [Fintype ι] [DecidableEq ι] (V : Submodule K (ι → K)) :
    ∃ (p' : ℕ) (E₁ : Matrix ι (Fin (finrank K V)) K) (E₂ : Matrix ι (Fin p') K)
      (T₁ : Matrix (Fin (finrank K V)) ι K) (T₂ : Matrix (Fin p') ι K),
      E₁ * T₁ + E₂ * T₂ = 1 ∧ T₁ * E₁ = 1 ∧ T₁ * E₂ = 0 ∧ T₂ * E₁ = 0 ∧ T₂ * E₂ = 1 ∧
      (∀ v ∈ V, T₂ *ᵥ v = 0) ∧ (∀ α, E₁ *ᵥ α ∈ V) ∧ finrank K V + p' = Fintype.card ι := by
  obtain ⟨V', hV'⟩ := Submodule.exists_isCompl V
  let bV := Module.finBasis K V
  let bV' := Module.finBasis K V'
  let Φ : (Fin (finrank K V) ⊕ Fin (finrank K V') → K) ≃ₗ[K] (ι → K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
      ((LinearEquiv.prodCongr bV.equivFun.symm bV'.equivFun.symm).trans (Submodule.prodEquivOfIsCompl V V' hV'))
  let E := LinearMap.toMatrix' Φ.toLinearMap
  let T := LinearMap.toMatrix' Φ.symm.toLinearMap
  have hET : E * T = 1 := by
    rw [← LinearMap.toMatrix'_comp, show Φ.toLinearMap ∘ₗ Φ.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun x => Φ.apply_symm_apply x, LinearMap.toMatrix'_id]
  have hTE : T * E = 1 := by
    rw [← LinearMap.toMatrix'_comp, show Φ.symm.toLinearMap ∘ₗ Φ.toLinearMap = LinearMap.id from
      LinearMap.ext fun x => Φ.symm_apply_apply x, LinearMap.toMatrix'_id]
  have hE : E = Matrix.fromCols E.toCols₁ E.toCols₂ := (Matrix.fromCols_toCols E).symm
  have hT : T = Matrix.fromRows T.toRows₁ T.toRows₂ := (Matrix.fromRows_toRows T).symm
  have h1 : E.toCols₁ * T.toRows₁ + E.toCols₂ * T.toRows₂ = 1 := by
    rw [← Matrix.fromCols_mul_fromRows, ← hE, ← hT, hET]
  have h2 : Matrix.fromBlocks (T.toRows₁ * E.toCols₁) (T.toRows₁ * E.toCols₂) (T.toRows₂ * E.toCols₁)
      (T.toRows₂ * E.toCols₂) = Matrix.fromBlocks 1 0 0 1 := by
    rw [← Matrix.fromRows_mul_fromCols, ← hE, ← hT, hTE, Matrix.fromBlocks_one]
  rw [Matrix.fromBlocks_inj] at h2
  obtain ⟨h21, h22, h23, h24⟩ := h2
  refine ⟨finrank K V', E.toCols₁, E.toCols₂, T.toRows₁, T.toRows₂, h1, h21, h22, h23, h24, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : T *ᵥ v = Φ.symm v := LinearMap.toMatrix'_mulVec _ v
    have hsymm : (Submodule.prodEquivOfIsCompl V V' hV').symm v = ((⟨v, hv⟩ : V), 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left V V' hV' (⟨v, hv⟩ : V)
    funext j
    have : (T *ᵥ v) (Sum.inr j) = 0 := by
      rw [hv']
      simp [Φ, hsymm]
    exact this
  · intro α
    have hα : E *ᵥ Sum.elim α 0 = Φ (Sum.elim α 0) := LinearMap.toMatrix'_mulVec _ _
    have he : E.toCols₁ *ᵥ α = E *ᵥ Sum.elim α 0 := by
      rw [hE, Matrix.fromCols_mulVec]
      simp
    rw [he, hα]
    simp only [Φ, LinearEquiv.trans_apply]
    simp
    exact Submodule.sum_mem _ fun x _ => V.smul_mem _ (bV x).2
  · rw [Submodule.finrank_add_eq_of_isCompl hV', Module.finrank_fintype_fun_eq_card]

/-! ### The residual rank bound -/

/-- **`rank 𝓜 + rank (R₁ R₂) + rank Q₁₂ ≤ p' + p + rank R₁`** for `𝓜 = (P₂₁ Q₂₁; R₁ 0)`. -/
theorem rank_residual_le {p p' q u c : ℕ} (P11 : Matrix (Fin p) (Fin p) K) (P21 : Matrix (Fin p') (Fin p) K)
    (Q11 : Matrix (Fin p) (Fin q) K) (Q21 : Matrix (Fin p') (Fin q) K) (Q12 : Matrix (Fin p) (Fin u) K)
    (R1 : Matrix (Fin c) (Fin p) K) (R2 : Matrix (Fin c) (Fin p') K)
    (h1 : R1 * Q12 = 0) (h2 : R1 * P11 * Q12 + R2 * P21 * Q12 = 0) (h3 : R1 * Q11 + R2 * Q21 = 0) :
    (Matrix.fromBlocks P21 Q21 R1 (0 : Matrix (Fin c) (Fin q) K)).rank + (Matrix.fromCols R1 R2).rank +
      Q12.rank ≤ p' + p + R1.rank := by
  let X : Matrix (Fin p ⊕ Fin q) (Fin u ⊕ Fin q) K := Matrix.fromBlocks Q12 0 0 1
  have hS := Matrix.rank_mul_ge (Matrix.fromBlocks P21 Q21 R1 (0 : Matrix (Fin c) (Fin q) K)) X
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hS
  have hX : Q12.rank + q ≤ X.rank := by
    obtain ⟨X₀, Y₀, hXY⟩ := HigherId2.exists_mul_mul_eq_one Q12 (le_refl Q12.rank)
    have h : Matrix.fromBlocks X₀ 0 0 (1 : Matrix (Fin q) (Fin q) K) * X *
        Matrix.fromBlocks Y₀ 0 0 (1 : Matrix (Fin q) (Fin q) K) = 1 := by
      simp only [X, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_one, hXY, Matrix.fromBlocks_one]
    have h1' : (1 : Matrix (Fin Q12.rank ⊕ Fin q) (Fin Q12.rank ⊕ Fin q) K).rank = Q12.rank + q := by
      rw [Matrix.rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc Q12.rank + q = _ := h1'.symm
      _ = _ := by rw [h]
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hMX1 : Matrix.fromBlocks P21 Q21 R1 (0 : Matrix (Fin c) (Fin q) K) * X =
      Matrix.fromBlocks (P21 * Q12) Q21 (0 : Matrix (Fin c) (Fin u) K) 0 := by
    simp only [X, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, h1]
  have hMX : Matrix.fromBlocks P21 Q21 R1 (0 : Matrix (Fin c) (Fin q) K) * X =
      Matrix.fromRows (1 : Matrix (Fin p') (Fin p') K) 0 * Matrix.fromCols (P21 * Q12) Q21 := by
    rw [hMX1, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (i | i) (j | j) <;> rfl
  have hMXr : (Matrix.fromBlocks P21 Q21 R1 (0 : Matrix (Fin c) (Fin q) K) * X).rank ≤
      (Matrix.fromCols (P21 * Q12) Q21).rank := by
    rw [hMX]
    exact Matrix.rank_mul_le_right _ _
  have hZ : LinearMap.range (Matrix.fromCols (P21 * Q12) Q21).mulVecLin ≤
      (LinearMap.range R1.mulVecLin).comap R2.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    have e1 : R2 * (P21 * Q12) = R1 * (-(P11 * Q12)) := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact eq_neg_of_add_eq_zero_right h2
    have e2 : R2 * Q21 = R1 * (-Q11) := by
      rw [Matrix.mul_neg]
      exact eq_neg_of_add_eq_zero_right h3
    refine ⟨(-(P11 * Q12)) *ᵥ (w ∘ Sum.inl) + (-Q11) *ᵥ (w ∘ Sum.inr), ?_⟩
    show R1 *ᵥ ((-(P11 * Q12)) *ᵥ (w ∘ Sum.inl) + (-Q11) *ᵥ (w ∘ Sum.inr)) =
      R2 *ᵥ (Matrix.fromCols (P21 * Q12) Q21 *ᵥ w)
    rw [Matrix.fromCols_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e1, e2]
  have hK' : finrank K ((LinearMap.range R1.mulVecLin).comap R2.mulVecLin) + (Matrix.fromCols R1 R2).rank ≤
      p' + R1.rank := by
    have k1 := finrank_comap_le R2.mulVecLin (LinearMap.range R1.mulVecLin)
    have k2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range R1.mulVecLin)
      (LinearMap.range R2.mulVecLin)
    have k3 := LinearMap.finrank_range_add_finrank_ker R2.mulVecLin
    rw [Module.finrank_fin_fun] at k3
    have k4 : (Matrix.fromCols R1 R2).rank ≤
        finrank K (LinearMap.range R1.mulVecLin ⊔ LinearMap.range R2.mulVecLin : Submodule K _) := by
      apply Submodule.finrank_mono
      rintro _ ⟨w, rfl⟩
      show Matrix.fromCols R1 R2 *ᵥ w ∈ _
      rw [Matrix.fromCols_mulVec]
      exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
    have e1 : R1.rank = finrank K (LinearMap.range R1.mulVecLin) := rfl
    have e2 : R2.rank = finrank K (LinearMap.range R2.mulVecLin) := rfl
    omega
  have hZr : (Matrix.fromCols (P21 * Q12) Q21).rank ≤
      finrank K ((LinearMap.range R1.mulVecLin).comap R2.mulVecLin) := Submodule.finrank_mono hZ
  omega

/-! ### Reindexing -/

/-- Compressions pull back along a reindexing. -/
theorem hasComp_of_reindex {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] (e₁ : m ≃ m')
    (e₂ : n ≃ n') (S : Set (Matrix m n K)) {k : ℕ} (h : Popcount.HasComp ((Matrix.reindex e₁ e₂) '' S) k) :
    Popcount.HasComp S k := by
  obtain ⟨U, V, hUV, hk⟩ := h
  let φ : (n → K) ≃ₗ[K] (n' → K) := LinearEquiv.funCongrLeft K K e₂.symm
  let ψ : (m → K) ≃ₗ[K] (m' → K) := LinearEquiv.funCongrLeft K K e₁.symm
  refine ⟨U.comap (φ : _ →ₗ[K] _), V.comap (ψ : _ →ₗ[K] _), fun A hA u hu => ?_, ?_⟩
  · have h1 := hUV _ ⟨A, hA, rfl⟩ _ hu
    show (A *ᵥ u) ∘ e₁.symm ∈ V
    have e : Matrix.reindex e₁ e₂ A *ᵥ (u ∘ e₂.symm) = (A *ᵥ u) ∘ e₁.symm := by
      rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
      congr 2
      funext x
      simp
    rw [← e]
    exact h1
  · rw [Submodule.comap_equiv_eq_map_symm, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
      LinearEquiv.finrank_map_eq, Fintype.card_congr e₂]
    exact hk

theorem sSup_rank_reindex {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] (e₁ : m ≃ m')
    (e₂ : n ≃ n') (S : Set (Matrix m n K)) :
    sSup ((fun X : Matrix m' n' K => X.rank) '' ((Matrix.reindex e₁ e₂) '' S)) =
      sSup ((fun X : Matrix m n K => X.rank) '' S) := by
  rw [Set.image_image]
  congr 1
  exact Set.image_congr fun X _ => Matrix.rank_reindex e₁ e₂ X

/-- The span of the row spaces of a set of matrices. -/
noncomputable def rowSpan {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n K)) : Submodule K (n → K) :=
  Submodule.span K (⋃ X ∈ S, Set.range Xᵀ.mulVecLin)

theorem finrank_rowSpan_le_reindex {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (S : Set (Matrix m n K)) :
    finrank K (rowSpan S) ≤ finrank K (rowSpan ((Matrix.reindex e₁ e₂) '' S)) := by
  let φ : (n → K) ≃ₗ[K] (n' → K) := LinearEquiv.funCongrLeft K K e₂.symm
  have hle : (rowSpan S).map (φ : _ →ₗ[K] _) ≤ rowSpan ((Matrix.reindex e₁ e₂) '' S) := by
    unfold rowSpan
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, hX, w, rfl⟩ := hx
    apply Submodule.subset_span
    simp only [Set.mem_iUnion]
    refine ⟨Matrix.reindex e₁ e₂ X, ⟨X, hX, rfl⟩, w ∘ e₁.symm, ?_⟩
    show (Matrix.reindex e₁ e₂ X)ᵀ *ᵥ (w ∘ e₁.symm) = (Xᵀ *ᵥ w) ∘ e₂.symm
    rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    congr 2
    funext x
    simp
  have h := Submodule.finrank_mono hle
  rwa [LinearEquiv.finrank_map_eq] at h

/-! ### A common generic point -/

/-- **Three rank conditions, each attained in `L`, are attained at a common point of `L`.** -/
theorem exists_generic3 [Infinite K] {M : Type} [AddCommGroup M] [Module K M] {ι₁ κ₁ ι₂ κ₂ ι₃ κ₃ : Type}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂] [Fintype ι₃] [Fintype κ₃] [DecidableEq ι₁]
    [DecidableEq κ₁] [DecidableEq ι₂] [DecidableEq κ₂] [DecidableEq ι₃] [DecidableEq κ₃] (L : Submodule K M)
    (g₁ : M →ₗ[K] Matrix ι₁ κ₁ K) (g₂ : M →ₗ[K] Matrix ι₂ κ₂ K) (g₃ : M →ₗ[K] Matrix ι₃ κ₃ K) {k₁ k₂ k₃ : ℕ}
    {B₁ B₂ B₃ : M} (hB₁ : B₁ ∈ L) (hB₂ : B₂ ∈ L) (hB₃ : B₃ ∈ L) (h₁ : k₁ ≤ (g₁ B₁).rank)
    (h₂ : k₂ ≤ (g₂ B₂).rank) (h₃ : k₃ ≤ (g₃ B₃).rank) :
    ∃ B ∈ L, k₁ ≤ (g₁ B).rank ∧ k₂ ≤ (g₂ B).rank ∧ k₃ ≤ (g₃ B).rank := by
  classical
  have line : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (g : M →ₗ[K] Matrix ι κ K)
      (X Y : M) (t₀ : K) {k : ℕ}, k ≤ (g (X + t₀ • (Y - X))).rank →
      {t : K | (g (X + t • (Y - X))).rank < k}.Finite := by
    intro ι κ _ _ _ _ g X Y t₀ k hk
    have e : ∀ t : K, g (X + t • (Y - X)) = g X + t • g (Y - X) := fun t => by rw [map_add, map_smul]
    simp only [e] at hk ⊢
    exact HigherId2.finite_rank_lt _ _ t₀ hk
  have at0 : ∀ X Y : M, X + (0 : K) • (Y - X) = X := fun X Y => by rw [zero_smul, add_zero]
  have at1 : ∀ X Y : M, X + (1 : K) • (Y - X) = Y := fun X Y => by rw [one_smul, add_sub_cancel]
  -- a point good for `g₁` and `g₂`
  have f1 := line g₁ B₁ B₂ 0 (k := k₁) (by rwa [at0])
  have f2 := line g₂ B₁ B₂ 1 (k := k₂) (by rwa [at1])
  obtain ⟨t, ht⟩ := (f1.union f2).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at ht
  set B₁₂ := B₁ + t • (B₂ - B₁) with hB₁₂
  have hB₁₂L : B₁₂ ∈ L := L.add_mem hB₁ (L.smul_mem t (L.sub_mem hB₂ hB₁))
  -- a point good for all three
  have f3 := line g₁ B₁₂ B₃ 0 (k := k₁) (by rw [at0]; exact ht.1)
  have f4 := line g₂ B₁₂ B₃ 0 (k := k₂) (by rw [at0]; exact ht.2)
  have f5 := line g₃ B₁₂ B₃ 1 (k := k₃) (by rwa [at1])
  obtain ⟨s, hs⟩ := ((f3.union f4).union f5).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hs
  exact ⟨B₁₂ + s • (B₃ - B₁₂), L.add_mem hB₁₂L (L.smul_mem s (L.sub_mem hB₃ hB₁₂L)), hs.1.1, hs.1.2, hs.2⟩

end Residual
end KDV
