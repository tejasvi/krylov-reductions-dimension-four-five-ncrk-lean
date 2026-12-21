import KDV.R9Frame2

/-!
# The relations of the frame at `r = 9`

With `Π = E₂ N₂ Z T₂ = 1 − F_r Λ − E₂ N₃ F_{r,2}ᵀ T₂` (the projection onto `B₂`, from `X X⁻¹ = 1`), the relations of
`R9Data.Rel` follow from `R Q = 0`, `R P Q = 0` (Lemma 3.1(1)), `T_{2,C} R F_r = 0` (`R V ⊆ C`), the stage
identities and the decomposition `F_{r,2}ᵀ T₂ P F_r = D W₁ + A₁ R°`:

* `rel_rv_aux`: `r_top v₅ = 0`;
* `rel_rPQ_aux`: `r_top P̃_{B₂,S₁} Q° = 0`;
* `rel_CPv_aux`: `C P̃_{B₃,B₂} v₅ = 0`.

`lin3_of_add_smul` evaluates coefficient triples of maps preserving sums and scalar multiples.
-/

namespace KDV
namespace R9
namespace FrameC

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- Coefficient triples of an additive, homogeneous map. -/
theorem lin3_of_add_smul {α β : Type} {m n : Type} (f : Matrix α β K → Matrix m n K)
    (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsmul : ∀ (a : K) X, f (a • X) = a • f X) (b₀ b₁ b₂ : Matrix α β K)
    (t x y : K) : Syz.SEP.lin3 (fun j => f (![b₀, b₁, b₂] j)) t x y = f (t • b₀ + x • b₁ + y • b₂) := by
  rw [hadd, hadd, hsmul, hsmul, hsmul]
  rfl

section Rel

variable {n p pc : ℕ} {m : Type} [Fintype m] [DecidableEq m] {ι : Type} [Fintype ι]
  {Fr : Matrix (Fin n) S3 K} {Λ : Matrix S3 (Fin n) K} {E₂ : Matrix (Fin n) (Fin p) K}
  {T₂ : Matrix (Fin p) (Fin n) K} {N2 : Matrix (Fin p) (Fin 3) K} {N3 : Matrix (Fin p) S3 K}
  {Z : Matrix (Fin 3) (Fin p) K} {Fr₂ : Matrix (Fin p) S3 K}

theorem proj_B2 (hX : Fr * Λ + (E₂ * N2 * (Z * T₂) + E₂ * N3 * (Fr₂ᵀ * T₂)) = 1) :
    E₂ * N2 * (Z * T₂) = 1 - Fr * Λ - E₂ * N3 * (Fr₂ᵀ * T₂) := by
  rw [← hX]
  abel

/-- **`r_top v₅ = 0`** (row `R2`, column `col5` of `R Q = 0`). -/
theorem rel_rv_aux (hX : Fr * Λ + (E₂ * N2 * (Z * T₂) + E₂ * N3 * (Fr₂ᵀ * T₂)) = 1) {c : ℕ}
    (G : Matrix (Fin pc) (Fin 1) K) (T₂c : Matrix (Fin pc) (Fin c) K) (R : Matrix (Fin c) (Fin n) K)
    (Q : Matrix (Fin n) ι K) (v : Matrix ι (Fin 1) K) (hRQ : R * Q = 0) (hRC : T₂c * R * Fr = 0)
    (hq5 : Fr₂ᵀ * T₂ * Q * v = 0) :
    Gᵀ * T₂c * R * E₂ * N2 * (Z * T₂ * Q * v) = 0 := by
  calc Gᵀ * T₂c * R * E₂ * N2 * (Z * T₂ * Q * v) = Gᵀ * T₂c * R * (E₂ * N2 * (Z * T₂)) * (Q * v) := by
        simp only [Matrix.mul_assoc]
    _ = Gᵀ * T₂c * (R * Q) * v - Gᵀ * (T₂c * R * Fr) * (Λ * (Q * v)) -
          Gᵀ * T₂c * R * E₂ * N3 * (Fr₂ᵀ * T₂ * Q * v) := by
        rw [proj_B2 hX]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = 0 := by rw [hRQ, hRC, hq5]; simp

/-- **`r_top P̃_{B₂,S₁} Q° = 0`** (row `R2`, the columns `F_x` of `R P Q = 0`). -/
theorem rel_rPQ_aux (hX : Fr * Λ + (E₂ * N2 * (Z * T₂) + E₂ * N3 * (Fr₂ᵀ * T₂)) = 1) {c : ℕ}
    (G : Matrix (Fin pc) (Fin 1) K) (T₂c : Matrix (Fin pc) (Fin c) K) (R : Matrix (Fin c) (Fin n) K)
    (P : Matrix (Fin n) (Fin n) K) (Q : Matrix (Fin n) ι K) (Fx : Matrix ι (Fin 1 ⊕ Fin 1) K)
    (u4 : Matrix ι (Fin 1) K) (W₁ : Matrix (Fin 1) S3 K) (A₁ : Matrix S3 (Fin 1) K)
    (Dp : Matrix S3 (Fin 1) K) (Rc : Matrix (Fin 1) S3 K) (Qc : Matrix S3 (Fin 1 ⊕ Fin 1) K)
    (hRQ : R * Q = 0) (hRPQ : R * P * Q = 0) (hRC : T₂c * R * Fr = 0) (hQid : Q * Fx = Fr * Qc)
    (hdec : Fr₂ᵀ * T₂ * P * Fr = Dp * W₁ + A₁ * Rc) (hq4 : Fr₂ᵀ * T₂ * Q * u4 = Dp) (hRQc : Rc * Qc = 0) :
    Gᵀ * T₂c * R * E₂ * N2 * (Z * T₂ * P * Fr - Z * T₂ * Q * u4 * W₁) * Qc = 0 := by
  have hRY : R * (P * Fr * Qc - Q * u4 * W₁ * Qc) = 0 := by
    have e1 : R * (P * Fr * Qc) = R * P * Q * Fx := by
      rw [Matrix.mul_assoc P, ← hQid]
      simp only [Matrix.mul_assoc]
    have e2 : R * (Q * u4 * W₁ * Qc) = R * Q * (u4 * W₁ * Qc) := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, e1, e2, hRPQ, hRQ, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hFY : Fr₂ᵀ * T₂ * (P * Fr * Qc - Q * u4 * W₁ * Qc) = 0 := by
    have e1 : Fr₂ᵀ * T₂ * (P * Fr * Qc) = (Fr₂ᵀ * T₂ * P * Fr) * Qc := by simp only [Matrix.mul_assoc]
    have e2 : Fr₂ᵀ * T₂ * (Q * u4 * W₁ * Qc) = (Fr₂ᵀ * T₂ * Q * u4) * (W₁ * Qc) := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, e1, e2, hdec, hq4, Matrix.add_mul, Matrix.mul_assoc A₁, hRQc, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc, sub_self]
  calc Gᵀ * T₂c * R * E₂ * N2 * (Z * T₂ * P * Fr - Z * T₂ * Q * u4 * W₁) * Qc =
      Gᵀ * T₂c * R * (E₂ * N2 * (Z * T₂)) * (P * Fr * Qc - Q * u4 * W₁ * Qc) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Gᵀ * T₂c * (R * (P * Fr * Qc - Q * u4 * W₁ * Qc)) -
          Gᵀ * (T₂c * R * Fr) * (Λ * (P * Fr * Qc - Q * u4 * W₁ * Qc)) -
          Gᵀ * T₂c * R * E₂ * N3 * (Fr₂ᵀ * T₂ * (P * Fr * Qc - Q * u4 * W₁ * Qc)) := by
        rw [proj_B2 hX]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
    _ = 0 := by rw [hRY, hRC, hFY]; simp

/-- **`C P̃_{B₃,B₂} v₅ = 0`** (the rows `C`, column `col5` of `R P Q = 0`). -/
theorem rel_CPv_aux (hX : Fr * Λ + (E₂ * N2 * (Z * T₂) + E₂ * N3 * (Fr₂ᵀ * T₂)) = 1) {c d : ℕ}
    (E₁ : Matrix (Fin n) (Fin d) K) (T₁ : Matrix (Fin d) (Fin n) K) (Fl : Matrix S3 (Fin n) K)
    (hE : E₁ * T₁ + E₂ * T₂ = 1) (hFlE : Fr * Fl * E₁ = E₁)
    (Fx₂ : Matrix (Fin pc) (Fin 1 ⊕ Fin 1) K) (T₂c : Matrix (Fin pc) (Fin c) K) (R : Matrix (Fin c) (Fin n) K)
    (P : Matrix (Fin n) (Fin n) K) (Q : Matrix (Fin n) ι K) (ω : Matrix (Fin 1) (Fin c) K)
    (u5 : Matrix ι (Fin 1) K) (W₁ : Matrix (Fin 1) S3 K) (A₁ : Matrix S3 (Fin 1) K)
    (Dp : Matrix S3 (Fin 1) K) (Rc : Matrix (Fin 1) S3 K) (Cp : Matrix (Fin 1 ⊕ Fin 1) S3 K)
    (hRQ : R * Q = 0) (hRPQ : R * P * Q = 0) (hRC : T₂c * R * Fr = 0) (hω : ω * R * Fr = Rc)
    (hQid₂ : Fx₂ᵀ * T₂c * R * E₂ = Cp * Fr₂ᵀ) (hdec : Fr₂ᵀ * T₂ * P * Fr = Dp * W₁ + A₁ * Rc)
    (hCD : Cp * Dp = 0) (hq5 : Fr₂ᵀ * T₂ * Q * u5 = 0) :
    Cp * (Fr₂ᵀ * T₂ * P * E₂ * N2 - A₁ * (ω * R * E₂ * N2)) * (Z * T₂ * Q * u5) = 0 := by
  have hCT : Cp * (Fr₂ᵀ * T₂) = Fx₂ᵀ * T₂c * R := by
    have e1 : Cp * (Fr₂ᵀ * T₂) = Fx₂ᵀ * T₂c * R * (E₂ * T₂) := by
      rw [← Matrix.mul_assoc, ← hQid₂]
      simp only [Matrix.mul_assoc]
    have e2 : E₂ * T₂ = 1 - E₁ * T₁ := by rw [← hE]; abel
    have e3 : Fx₂ᵀ * T₂c * R * E₁ = 0 := by
      rw [← hFlE]
      calc Fx₂ᵀ * T₂c * R * (Fr * Fl * E₁) = Fx₂ᵀ * (T₂c * R * Fr) * (Fl * E₁) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hRC, Matrix.mul_zero, Matrix.zero_mul]
    rw [e1, e2, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e3, Matrix.zero_mul, sub_zero]
  have hS : Fr₂ᵀ * T₂ * P * Fr - A₁ * (ω * R * Fr) = Dp * W₁ := by
    rw [hdec, hω, add_sub_cancel_right]
  calc Cp * (Fr₂ᵀ * T₂ * P * E₂ * N2 - A₁ * (ω * R * E₂ * N2)) * (Z * T₂ * Q * u5) =
      Cp * (Fr₂ᵀ * T₂ * P - A₁ * (ω * R)) * (E₂ * N2 * (Z * T₂)) * (Q * u5) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Cp * (Fr₂ᵀ * T₂) * (P * Q) * u5 - Cp * A₁ * ω * (R * Q) * u5 -
          Cp * (Fr₂ᵀ * T₂ * P * Fr - A₁ * (ω * R * Fr)) * (Λ * (Q * u5)) -
          Cp * (Fr₂ᵀ * T₂ * P - A₁ * (ω * R)) * E₂ * N3 * (Fr₂ᵀ * T₂ * Q * u5) := by
        rw [proj_B2 hX]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = 0 := by
        rw [hCT, hS, hRQ, hq5]
        have e4 : Fx₂ᵀ * T₂c * R * (P * Q) * u5 = 0 := by
          rw [← Matrix.mul_assoc (Fx₂ᵀ * T₂c * R), show Fx₂ᵀ * T₂c * R * P * Q = Fx₂ᵀ * T₂c * (R * P * Q) by
            simp only [Matrix.mul_assoc], hRPQ]
          simp
        have e5 : Cp * (Dp * W₁) * (Λ * (Q * u5)) = 0 := by
          rw [← Matrix.mul_assoc Cp, hCD]
          simp
        rw [e4, e5]
        simp

end Rel

end FrameC
end R9
end KDV
