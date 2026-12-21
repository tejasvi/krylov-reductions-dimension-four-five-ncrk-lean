import KDV.NF22A
import KDV.StageXGen

/-!
# Lemma 2.2(1): completing the terminal bases

Let `N` normalize `W = {(Q(B), R(B))}` and `T` be a terminal configuration of `Q' = Φ(W)`. The bases
`F_r = U₁⁻¹ Ξ` (of `V`, `r × (s* + r₁*)`) and `F_b = V₁ Z` (of `U`) have left inverses (`leftInv_Fr`, `leftInv_Fb`), so
they extend to invertible matrices (`Comp`, `exists_comp`). With `S = (S₁; S₂)` (inverse `(F_r | F₂)`) and
`T = (G₂ | F_b)` (inverse `(H₂; H₁)`), the identity `Q(t, x, y) F_b = F_r M(t, x, y)` (`StageN.Norm.fst_mul_Fb_lin`)
gives `S Q(t, x, y) T = (S₁ Q G₂  M; S₂ Q G₂  0)` (`form_blocks`).
-/

namespace KDV.NF22

open Matrix Module MLNC StageN Krylov

variable {K : Type} [Field K]

/-- A completion of a left-invertible `F` to an invertible `(F | F₂)` with inverse `(S₁; S₂)`. -/
structure Comp {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix (Fin n) ι K) where
  p : ℕ
  F₂ : Matrix (Fin n) (Fin p) K
  S₁ : Matrix ι (Fin n) K
  S₂ : Matrix (Fin p) (Fin n) K
  h1 : F * S₁ + F₂ * S₂ = 1
  h11 : S₁ * F = 1
  h12 : S₁ * F₂ = 0
  h21 : S₂ * F = 0
  h22 : S₂ * F₂ = 1
  hcard : Fintype.card ι + p = n

theorem exists_comp {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix (Fin n) ι K)
    {G : Matrix ι (Fin n) K} (hG : G * F = 1) : Nonempty (Comp F) := by
  obtain ⟨p, F₂, S₁, S₂, h1, h11, h12, h21, h22, hcard⟩ := Residual.extend_basis F hG
  exact ⟨⟨p, F₂, S₁, S₂, h1, h11, h12, h21, h22, by simpa using hcard⟩⟩

section Comp

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {F : Matrix (Fin n) ι K} (C : Comp F)

/-- The splitting `Fin n ≃ ι ⊕ Fin p`. -/
noncomputable def Comp.e : Fin n ≃ ι ⊕ Fin C.p :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, C.hcard])

/-- `(S₁; S₂)`, indexed by `Fin n`. -/
noncomputable def Comp.Srow : Matrix (Fin n) (Fin n) K := (Matrix.fromRows C.S₁ C.S₂).submatrix C.e id

/-- `(F | F₂)`, indexed by `Fin n`. -/
noncomputable def Comp.Fcol : Matrix (Fin n) (Fin n) K := (Matrix.fromCols F C.F₂).submatrix id C.e

theorem Comp.fromRows_mul_fromCols : Matrix.fromRows C.S₁ C.S₂ * Matrix.fromCols F C.F₂ = 1 := by
  rw [Matrix.fromRows_mul_fromCols, C.h11, C.h12, C.h21, C.h22, Matrix.fromBlocks_one]

theorem Comp.fromCols_mul_fromRows : Matrix.fromCols F C.F₂ * Matrix.fromRows C.S₁ C.S₂ = 1 := by
  rw [Matrix.fromCols_mul_fromRows, C.h1]

theorem Comp.Srow_mul_Fcol : C.Srow * C.Fcol = 1 := by
  rw [Comp.Srow, Comp.Fcol, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, C.fromRows_mul_fromCols,
    Matrix.submatrix_one_equiv]

theorem Comp.Fcol_mul_Srow : C.Fcol * C.Srow = 1 := by
  rw [Comp.Srow, Comp.Fcol, Matrix.submatrix_mul_equiv, C.fromCols_mul_fromRows, Matrix.submatrix_id_id]

theorem Comp.Srow_inv : C.Srow⁻¹ = C.Fcol := Matrix.inv_eq_right_inv C.Srow_mul_Fcol

end Comp

/-! ### The left inverses of `F_r` and `F_b` -/

section Terminal

variable {ρ β γ : ℕ} {W : Submodule K (Pr K ρ β γ)} (N : Norm W) (T : KrylovTerminal N.setup)

theorem leftInv_Fr : (T.Λ.submatrix id N.er * N.U₁) * N.Fr T = 1 := by
  show T.Λ.submatrix id N.er * N.U₁ * (N.U₁⁻¹ * (Ξ T).submatrix N.er id) = 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc N.U₁, Matrix.mul_nonsing_inv _ N.hU₁, Matrix.one_mul,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  exact T.hΛ

theorem leftInv_Fb : ((Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0 (1 : Matrix (Fin N.b') (Fin N.b') K)).submatrix id
    N.eb * N.V₁⁻¹) * N.Fb T = 1 := by
  show (Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0 (1 : Matrix (Fin N.b') (Fin N.b') K)).submatrix id N.eb *
    N.V₁⁻¹ * (N.V₁ * (Zb T).submatrix N.eb id) = 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc N.V₁⁻¹, Matrix.nonsing_inv_mul _ N.hV₁, Matrix.one_mul,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Zb, Matrix.fromBlocks_multiply, N.leftInv_X T]
  simp [Matrix.fromBlocks_one]

/-- The rank of `F_r M` is the rank of `M`. -/
theorem rank_Fr_mul {n : Type} [Fintype n] (M : Matrix (SyzGen.XI T.ε T.z0 ⊕ SyzGen.YI T.ε) n K) :
    (N.Fr T * M).rank = M.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  calc M.rank = ((T.Λ.submatrix id N.er * N.U₁) * N.Fr T * M).rank := by rw [leftInv_Fr, Matrix.one_mul]
    _ ≤ (N.Fr T * M).rank := by rw [Matrix.mul_assoc]; exact Matrix.rank_mul_le_right _ _

end Terminal

/-! ### The block form -/

theorem form_blocks {r b : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Fr : Matrix (Fin r) ι K} {Fb : Matrix (Fin b) κ K} (Cr : Comp Fr) (Cb : Comp Fb)
    (Q : Matrix (Fin r) (Fin b) K) (M : Matrix ι κ K) (hQ : Q * Fb = Fr * M) :
    (Cr.Srow * Q * (Matrix.fromCols Cb.F₂ Fb).submatrix id (Cb.e.trans (Equiv.sumComm _ _))).reindex Cr.e
        (Cb.e.trans (Equiv.sumComm _ _)) =
      Matrix.fromBlocks (Cr.S₁ * Q * Cb.F₂) M (Cr.S₂ * Q * Cb.F₂) 0 := by
  rw [Matrix.reindex_apply, Comp.Srow, ← Popcount.submatrix_mul_mul, Matrix.submatrix_submatrix]
  simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [Matrix.mul_assoc, Matrix.mul_fromCols, hQ, Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc Cr.S₁ Fr M,
    Cr.h11, Matrix.one_mul, ← Matrix.mul_assoc Cr.S₂ Fr M, Cr.h21, Matrix.zero_mul]
  simp only [Matrix.mul_assoc]

end KDV.NF22
