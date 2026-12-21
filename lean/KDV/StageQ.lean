import KDV.StageNorm
import KDV.StageBlk
import KDV.Dim3
import KDV.Residual

/-!
# Items (a)–(d) of a Krylov stage, in the original coordinates

Let `N` normalize the pair space `W` (`StageN.Norm`), `T` be a terminal configuration of the normalized space
`Q' = Φ(W)` whose `X = im ΞX` contains the Krylov space pointwise. Pull back `Z = diag(ΞX, 1)` and
`Ξ = (ΞX ⊕ 0 | ΞY)`: `F_b = V₁ Z` and `F_r = U₁⁻¹ Ξ` (reindexed), `U = im F_b`, `V = im F_r`. Then
`Q(w) F_b = U₁⁻¹ (Φ(w) Z)` (`fst_mul_Fb`), and with `s = |ιX| = Σ (ε_i + 1) + z₀`, `r₁ = |ιY| = Σ ε_i`:

* (a) `(U, V)` is a compression of `Q(W)` with `dim V ≤ s + r₁`, `β − dim U = r_Q − s`, `r₁ + z₀ ≤ s ≤ r_Q`;
* (b) `ncrk Q(W) ≤ r_Q + r_{Q_Q}` (Lemma 3.1(2) and `[Tom26c, Theorem 1.4(1)]` for the `2`-dimensional `Q_Q(Q')`);
* (c), (d) `dim Q(w₀) U ≥ s` and `dim Q(w) U ≤ s` for all `w ∈ W` (`StageN.rank_mul_Z_le`).
-/

namespace KDV
namespace StageN

open Matrix Module MLNC Krylov

variable {K : Type} [Field K] {ρ β γ : ℕ} {W : Submodule K (Pr K ρ β γ)}

theorem rank_submatrix_id {m n m' : Type} [Fintype m] [Fintype n] [Fintype m'] (A : Matrix m n K) (e : m' ≃ m) :
    (A.submatrix e id).rank = A.rank :=
  Matrix.rank_submatrix A e (Equiv.refl n)

namespace Norm

variable (N : Norm W) (T : KrylovTerminal N.setup)

/-- `F_b = V₁ Z` (reindexed). -/
def Fb : Matrix (Fin β) (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ Fin N.b') K := N.V₁ * (Zb T).submatrix N.eb id

/-- `F_r = U₁⁻¹ Ξ` (reindexed). -/
noncomputable def Fr : Matrix (Fin ρ) (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ (Σ i, Fin (T.ε i))) K :=
  N.U₁⁻¹ * (Ξ T).submatrix N.er id

theorem fst_mul_Fb (w : Pr K ρ β γ) : w.1 * N.Fb T = N.U₁⁻¹ * (N.Φ w * Zb T).submatrix N.er id := by
  rw [N.fst_eq w, Fb]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc N.V₁⁻¹ N.V₁, Matrix.nonsing_inv_mul _ N.hV₁, Matrix.one_mul, Matrix.submatrix_mul_equiv]

theorem rank_fst_mul_Fb (w : Pr K ρ β γ) : (w.1 * N.Fb T).rank = (N.Φ w * Zb T).rank := by
  rw [fst_mul_Fb, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ N.hU₁),
    rank_submatrix_id]

/-- `Q(t w₀ + x w₁ + y w₂) F_b = F_r M(t, x, y)`. -/
theorem fst_mul_Fb_lin (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0) (t x y : K) :
    (t • N.w₀ + x • N.w₁ + y • N.w₂).1 * N.Fb T = N.Fr T * Mt T t x y := by
  rw [fst_mul_Fb, Φ_lin, block_id T hS, sub_rows_mul, Fr, Matrix.mul_assoc]

/-- The left inverse of `ΞX`. -/
theorem leftInv_X : T.Λ.toRows₁.toCols₁ * T.ΞX = 1 := by
  have h := T.hΛ
  rw [← Matrix.fromRows_toRows T.Λ, Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one] at h
  have h1 := (Matrix.fromBlocks_inj.mp h).1
  rw [← Matrix.fromCols_toCols T.Λ.toRows₁, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero] at h1
  exact h1

theorem card_X_le_rank : Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ≤ T.ΞX.rank := by
  have := Matrix.rank_mul_le_right T.Λ.toRows₁.toCols₁ T.ΞX
  rw [leftInv_X, Matrix.rank_one] at this
  exact this

theorem card_X_le : Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ≤ N.rq := by
  have h := T.ΞX.rank_le_card_height
  rw [Fintype.card_fin] at h
  exact (card_X_le_rank N T).trans h

theorem card_Y_add_le :
    Fintype.card (Σ i, Fin (T.ε i)) + T.z0 ≤ Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_sigma]
  have : ∑ i, Fintype.card (Fin (T.ε i)) ≤ ∑ i, Fintype.card (Fin (T.ε i + 1)) :=
    Finset.sum_le_sum fun i _ => by simp
  omega

theorem rank_Fb : (N.Fb T).rank = Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) + N.b' := by
  rw [Fb, Matrix.rank_mul_eq_right_of_isUnit_det _ _ N.hV₁, rank_submatrix_id]
  apply le_antisymm
  · have := (Zb T).rank_le_card_width
    rw [Fintype.card_sum, Fintype.card_fin] at this
    exact this
  · have h : Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0 (1 : Matrix (Fin N.b') (Fin N.b') K) * Zb T = 1 := by
      rw [Zb, Matrix.fromBlocks_multiply, leftInv_X]
      simp [Matrix.fromBlocks_one]
    have := Matrix.rank_mul_le_right (Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0
      (1 : Matrix (Fin N.b') (Fin N.b') K)) (Zb T)
    rw [h, Matrix.rank_one, Fintype.card_sum, Fintype.card_fin] at this
    exact this

theorem map_eq_range (w : Pr K ρ β γ) :
    (LinearMap.range (N.Fb T).mulVecLin).map w.1.mulVecLin = LinearMap.range (w.1 * N.Fb T).mulVecLin := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

/-- **(a)** `(im F_b, im F_r)` is a compression of `Q(W)`. -/
theorem comp_mem (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0) {w : Pr K ρ β γ} (hw : w ∈ W) {u : Fin β → K}
    (hu : u ∈ LinearMap.range (N.Fb T).mulVecLin) : w.1 *ᵥ u ∈ LinearMap.range (N.Fr T).mulVecLin := by
  obtain ⟨v, rfl⟩ := hu
  obtain ⟨t, x, y, rfl⟩ := N.hspan w hw
  refine ⟨Mt T t x y *ᵥ v, ?_⟩
  show N.Fr T *ᵥ (Mt T t x y *ᵥ v) = _ *ᵥ (N.Fb T *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, fst_mul_Fb_lin N T hS]

/-- **(c)** `dim Q(w₀) U ≥ s`. -/
theorem le_rank_w₀ : Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ≤ (N.w₀.1 * N.Fb T).rank := by
  rw [rank_fst_mul_Fb, Φ_w₀, Zb, Aq, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero]
  rw [LBlock.rank_fromBlocks_zero]
  exact card_X_le_rank N T

/-- **(d)** `dim Q(w) U ≤ s`. -/
theorem rank_le_s (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0)
    (hHI : ∀ B ∈ N.Qn, ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0) (hKry : Kry N.setup T.ΞX)
    {w : Pr K ρ β γ} (hw : w ∈ W) :
    (w.1 * N.Fb T).rank ≤ Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) := by
  obtain ⟨t, x, y, rfl⟩ := N.hspan w hw
  rw [rank_fst_mul_Fb, Φ_lin]
  exact rank_mul_Z_le T hS hHI hKry t x y

/-- `ncrk Q(W) ≤ ncrk Q'`. -/
theorem ncrk_fst_le : ncrkOver K ((fun w : Pr K ρ β γ => w.1) '' (W : Set (Pr K ρ β γ))) ≤
    ncrkOver K ((fun B : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (N.Qn : Set _)) := by
  apply Popcount.ncrk_le_of_hasComp
  let er' : Fin (N.rq + N.c') ≃ Fin ρ := finSumFinEquiv.symm.trans N.er.symm
  let eb' : Fin (N.rq + N.b') ≃ Fin β := finSumFinEquiv.symm.trans N.eb.symm
  refine Popcount.HasComp.of_mul (N.U₁.submatrix er' id) (N.V₁.submatrix id eb') (N.U₁⁻¹.submatrix id er')
    (N.V₁⁻¹.submatrix eb' id) ?_ ?_ ?_ (Popcount.hasComp_ncrk _)
  · rw [Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ N.hU₁, Matrix.submatrix_id_id]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ N.hV₁, Matrix.submatrix_id_id]
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨N.Φ w, ⟨w, hw, rfl⟩, ?_⟩
    rw [← Popcount.submatrix_mul_mul]
    rfl

/-- **(b)** `ncrk Q(W) ≤ r_Q + r_{Q_Q}`. -/
theorem ncrk_fst_le_QQ (h2 : H_dim2) [IsAlgClosed K] (hdim : finrank K W ≤ 3)
    (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0) :
    ncrkOver K ((fun w : Pr K ρ β γ => w.1) '' (W : Set (Pr K ρ β γ))) ≤
      N.rq + sSup ((fun Y : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K => Y.toBlocks₁₂.rank) ''
        (N.Qn : Set _)) := by
  have h1 := N.ncrk_fst_le
  have h2' := HigherId2.ncrk_le_Q (N.Qn : Set (Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K))
    (fun B hB => hS B hB)
  have hA0 : Aq K N.rq N.c' N.b' ≠ 0 := by
    intro h
    have := congrFun (congrFun h (Sum.inl ⟨0, N.hpos⟩)) (Sum.inl ⟨0, N.hpos⟩)
    simp [Aq] at this
  have hdim2 : finrank K (N.Qn.map (Residual.blk₁₂ (r := N.rq) (c := N.c') (b := N.b'))) ≤ 2 := by
    have := Dim3.finrank_map_add_one_le (Residual.blk₁₂ (r := N.rq) (c := N.c') (b := N.b')) N.Qn N.Aq_mem
      (show (Aq K N.rq N.c' N.b').toBlocks₁₂ = 0 by simp [Aq]) hA0
    have h3 := N.finrank_Qn
    omega
  have h3 := h2 K N.rq N.b' _ hdim2
  rw [Submodule.map_coe] at h3
  have e : ((Residual.blk₁₂ (r := N.rq) (c := N.c') (b := N.b')) '' (N.Qn : Set _)) =
      (fun B : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K => B.toBlocks₁₂) '' (N.Qn : Set _) := rfl
  rw [e, Set.image_image] at h3
  rw [h3] at h2'
  exact h1.trans h2'

end Norm

end StageN
end KDV
