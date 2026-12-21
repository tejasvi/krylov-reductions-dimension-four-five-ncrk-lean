import KDV.KrylovX

/-!
# Lemma 2.2(1): construction of the terminal configuration

At a terminal admissible `X` (adapted coordinates `E₁, E₂, T₁, T₂`, pencil in the form `U M_i V = (⊕ L_ε | 0)` with
empty injective part) put `ΞX = E₁ V` (non-injective columns), `ΞY = (E₂ ⊕ 1) U⁻¹ Sel`, `P*_i = V⁻¹ T₁ P_i E₁ V`
and `Q*_i = V⁻¹ T₁ Q_i`. The identities of `KrylovTerminal` follow from `P_i = (E₁ T₁ + E₂ T₂) P_i`, `T₂ Q_i = 0`,
the block form, and (for `(⊕ L_ε | 0) Q_Q* = 0`) the generic identity `M_X T₁ Q_Q = 0`.
-/

namespace KDV
namespace Krylov

open Matrix Module MLNC

variable {K : Type} [Field K] {rq c' b' : ℕ} {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

/-- The columns of a member on the terminal basis of `X`. -/
theorem cols_X {s p' a zr z0 k : ℕ} {ε : Fin k → ℕ} {E₁ : Matrix (Fin rq) (Fin s) K}
    {E₂ : Matrix (Fin rq) (Fin p') K} {T₁ : Matrix (Fin s) (Fin rq) K} {T₂ : Matrix (Fin p') (Fin rq) K}
    (hE : E₁ * T₁ + E₂ * T₂ = 1) {eR : Fin (p' + c') ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin (p' + c')) (Fin (p' + c')) K}
    {V : Matrix (Fin s) (Fin s) K} (hU : IsUnit U.det) (hVd : IsUnit V.det)
    {B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K} {A' : Matrix (Fin a) (Fin 0) K}
    {BD : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K}
    (h : (U * pencil E₁ T₂ B * V).reindex eR eC = Matrix.fromBlocks A' 0 0 (Matrix.fromBlocks BD 0 0 0)) :
    Matrix.fromRows (B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)))
        (B.toBlocks₂₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j))) =
      Matrix.fromRows (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)) 0 *
          (V⁻¹ * T₁ * B.toBlocks₁₁ * E₁ * V).submatrix (fun j => eC.symm (Sum.inr j))
            (fun j => eC.symm (Sum.inr j)) +
        (Matrix.fromBlocks E₂ 0 0 (1 : Matrix (Fin c') (Fin c') K) *
          (U⁻¹ * Sel eR).submatrix finSumFinEquiv id) * Matrix.fromCols BD 0 := by
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVd
  have hUU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  -- the `X`-component
  have h1 : E₁ * (T₁ * B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j))) =
      (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)) *
        (V⁻¹ * T₁ * B.toBlocks₁₁ * E₁ * V).submatrix (fun j => eC.symm (Sum.inr j))
          (fun j => eC.symm (Sum.inr j)) := by
    calc _ = E₁ * V * (V⁻¹ * T₁ * B.toBlocks₁₁ * E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc V V⁻¹, hVV, Matrix.one_mul]
      _ = _ := by
          rw [mul_reindex_empty eC]
          rfl
  -- the pencil component
  have e2 : pencil E₁ T₂ B * V.submatrix id (fun j => eC.symm (Sum.inr j)) =
      U⁻¹ * (U * pencil E₁ T₂ B * V).submatrix id (fun j => eC.symm (Sum.inr j)) := by
    rw [show U⁻¹ * (U * pencil E₁ T₂ B * V).submatrix id (fun j => eC.symm (Sum.inr j)) =
        (U⁻¹ * (U * pencil E₁ T₂ B * V)).submatrix id (fun j => eC.symm (Sum.inr j)) from
        (sub_cols_mul _ _ _).symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rfl
  have h2 : Matrix.fromRows (T₂ * B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)))
      (B.toBlocks₂₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j))) =
      (U⁻¹ * Sel eR * Matrix.fromCols BD 0).submatrix finSumFinEquiv id := by
    calc _ = Matrix.fromRows (T₂ * B.toBlocks₁₁ * E₁) (B.toBlocks₂₁ * E₁) *
          V.submatrix id (fun j => eC.symm (Sum.inr j)) := by
          rw [Matrix.fromRows_mul]
          simp only [Matrix.mul_assoc]
      _ = (pencil E₁ T₂ B).submatrix finSumFinEquiv id * V.submatrix id (fun j => eC.symm (Sum.inr j)) := by
          congr 1
          ext i j
          simp [pencil]
      _ = (pencil E₁ T₂ B * V.submatrix id (fun j => eC.symm (Sum.inr j))).submatrix finSumFinEquiv id :=
          (sub_rows_mul _ _ _).symm
      _ = _ := by rw [e2, block_cols h, Matrix.mul_assoc]
  have hsplit : B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)) =
      E₁ * (T₁ * B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j))) +
        E₂ * (T₂ * B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j))) := by
    calc _ = (E₁ * T₁ + E₂ * T₂) * B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)) := by
          rw [hE, Matrix.one_mul]
      _ = _ := by simp only [Matrix.add_mul, Matrix.mul_assoc]
  have h3 : Matrix.fromRows (B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)))
      (B.toBlocks₂₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j))) =
      Matrix.fromRows (E₁ * (T₁ * B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)))) 0 +
        Matrix.fromBlocks E₂ 0 0 (1 : Matrix (Fin c') (Fin c') K) *
          Matrix.fromRows (T₂ * B.toBlocks₁₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)))
            (B.toBlocks₂₁ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j))) := by
    rw [Matrix.fromBlocks_mul_fromRows, hsplit]
    ext (i | i) j <;> simp
  rw [h3, h2, h1, sub_rows_mul, ← Matrix.mul_assoc, Matrix.fromRows_mul, Matrix.zero_mul]

end Krylov
end KDV
