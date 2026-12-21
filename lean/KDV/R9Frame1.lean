import KDV.SpecR9
import KDV.KrylovNF

/-!
# Coordinates for the frame at `r = 9`

Generic matrix constructions for the frame of `KDV.R9.stmt_r9_frame`:

* `exists_B23`: a basis `F_{r,2}` (`S3`-indexed, with a left inverse) of a `3`-dimensional subspace of `K⁶` and its
  dual rows `F_{r,2}ᵀ` extend to dual bases `(N₂ | N₃)`, `(Z; F_{r,2}ᵀ)`;
* `Xm`, `Xi`: the basis `X = (F_r | E₂ N₂ | E₂ N₃)` of the first nine coordinates (`S₁ ⊔ B₂ ⊔ B₃`) and its inverse
  `X⁻¹ = (Λ; Z T₂; F_{r,2}ᵀ T₂)`;
* `Yr`, `Yi`: the `R`-rows `(ω; G₂ᵀ T₂; G₁ᵀ T₂)` (`R1 ⊔ R2 ⊔ rest`) and a right inverse;
* `Yc`, `Hc`: the `Q`-columns `(G₂ W s₄ | G₂ W s₅ | G₁)` (`col4 ⊔ col5 ⊔ rest`) and a left inverse;
* `Xrf`, `Xcf`: the block-triangular operations `(X⁻¹, Δr; 0, Yr)`, `(X, 0; Δc, Yc)`, their inverses and the
  reindexing identity `reindex_mul`.
-/

namespace KDV
namespace R9
namespace FrameC

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- **Dual bases** extending `F_{r,2}` and `F_{r,2}ᵀ`. -/
theorem exists_B23 {p : ℕ} (Fr₂ : Matrix (Fin p) S3 K) (Fl₂ : Matrix S3 (Fin p) K) (hFl₂ : Fl₂ * Fr₂ = 1)
    (hp : p = 6) :
    ∃ (Z : Matrix (Fin 3) (Fin p) K) (N2 : Matrix (Fin p) (Fin 3) K) (N3 : Matrix (Fin p) S3 K),
      Z * N2 = 1 ∧ Z * N3 = 0 ∧ Fr₂ᵀ * N2 = 0 ∧ Fr₂ᵀ * N3 = 1 ∧ N2 * Z + N3 * Fr₂ᵀ = 1 := by
  obtain ⟨p'', F₂, S₁, S₂, h1, h11, h12, h21, h22, hcard⟩ := Residual.extend_basis Fr₂ hFl₂
  have hp'' : p'' = 3 := by
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  subst hp''
  refine ⟨F₂ᵀ, S₂ᵀ, S₁ᵀ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, h22, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, h12, Matrix.transpose_zero]
  · rw [← Matrix.transpose_mul, h21, Matrix.transpose_zero]
  · rw [← Matrix.transpose_mul, h11, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add, add_comm, h1, Matrix.transpose_one]

/-! ### The first nine coordinates -/

/-- `X = (F_r | E₂ N₂ | E₂ N₃)`. -/
def Xm {n p : ℕ} (Fr : Matrix (Fin n) S3 K) (E₂ : Matrix (Fin n) (Fin p) K) (N2 : Matrix (Fin p) (Fin 3) K)
    (N3 : Matrix (Fin p) S3 K) : Matrix (Fin n) RB K :=
  Matrix.fromCols Fr (Matrix.fromCols (E₂ * N2) (E₂ * N3))

/-- `X⁻¹ = (Λ; Z T₂; F_{r,2}ᵀ T₂)`. -/
def Xi {n p : ℕ} (Λ : Matrix S3 (Fin n) K) (Z : Matrix (Fin 3) (Fin p) K) (Fr₂ : Matrix (Fin p) S3 K)
    (T₂ : Matrix (Fin p) (Fin n) K) : Matrix RB (Fin n) K :=
  Matrix.fromRows Λ (Matrix.fromRows (Z * T₂) (Fr₂ᵀ * T₂))

section XY

variable {n p : ℕ} {Fr : Matrix (Fin n) S3 K} {E₂ : Matrix (Fin n) (Fin p) K} {N2 : Matrix (Fin p) (Fin 3) K}
  {N3 : Matrix (Fin p) S3 K} {Λ : Matrix S3 (Fin n) K} {Z : Matrix (Fin 3) (Fin p) K} {Fr₂ : Matrix (Fin p) S3 K}
  {T₂ : Matrix (Fin p) (Fin n) K}

theorem Xi_mul_Xm (hΛFr : Λ * Fr = 1) (hΛE : Λ * E₂ = 0) (hT₂Fr : T₂ * Fr = 0) (hT₂E₂ : T₂ * E₂ = 1)
    (hZN2 : Z * N2 = 1) (hZN3 : Z * N3 = 0) (hFN2 : Fr₂ᵀ * N2 = 0) (hFN3 : Fr₂ᵀ * N3 = 1) :
    Xi Λ Z Fr₂ T₂ * Xm Fr E₂ N2 N3 = 1 := by
  have e1 : Λ * (E₂ * N2) = 0 := by rw [← Matrix.mul_assoc, hΛE, Matrix.zero_mul]
  have e2 : Λ * (E₂ * N3) = 0 := by rw [← Matrix.mul_assoc, hΛE, Matrix.zero_mul]
  have e3 : Z * T₂ * Fr = 0 := by rw [Matrix.mul_assoc, hT₂Fr, Matrix.mul_zero]
  have e4 : Fr₂ᵀ * T₂ * Fr = 0 := by rw [Matrix.mul_assoc, hT₂Fr, Matrix.mul_zero]
  have e5 : Z * T₂ * (E₂ * N2) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T₂, hT₂E₂, Matrix.one_mul, hZN2]
  have e6 : Z * T₂ * (E₂ * N3) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T₂, hT₂E₂, Matrix.one_mul, hZN3]
  have e7 : Fr₂ᵀ * T₂ * (E₂ * N2) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T₂, hT₂E₂, Matrix.one_mul, hFN2]
  have e8 : Fr₂ᵀ * T₂ * (E₂ * N3) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T₂, hT₂E₂, Matrix.one_mul, hFN3]
  rw [Xi, Xm, Matrix.fromRows_mul_fromCols, Matrix.mul_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
    e1, e2, e3, e4, e5, e6, e7, e8, hΛFr, Matrix.fromCols_zero, Matrix.fromRows_zero, Matrix.fromBlocks_one,
    Matrix.fromBlocks_one]

theorem Xm_mul_Xi (hN : N2 * Z + N3 * Fr₂ᵀ = 1) (hFrΛ : Fr * Λ + E₂ * T₂ = 1) :
    Xm Fr E₂ N2 N3 * Xi Λ Z Fr₂ T₂ = 1 := by
  rw [Xm, Xi, Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows]
  calc Fr * Λ + (E₂ * N2 * (Z * T₂) + E₂ * N3 * (Fr₂ᵀ * T₂)) = Fr * Λ + E₂ * (N2 * Z + N3 * Fr₂ᵀ) * T₂ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hN, Matrix.mul_one, hFrΛ]

end XY

/-! ### The `R`-rows -/

/-- The `R`-rows `(ω; G₂ᵀ T₂; G₁ᵀ T₂)`. -/
def Yr {c p d : ℕ} (ω : Matrix (Fin 1) (Fin c) K) (G₂ : Matrix (Fin p) (Fin 1) K) (G₁ : Matrix (Fin p) (Fin d) K)
    (T₂ : Matrix (Fin p) (Fin c) K) : Matrix (RR d) (Fin c) K :=
  Matrix.fromRows ω (Matrix.fromRows (G₂ᵀ * T₂) (G₁ᵀ * T₂))

/-- A right inverse of `Yr`: `(e | (1 − e ω) E₂ (H₂ᵀ | H₁ᵀ))`. -/
def Yi {c p d : ℕ} (ω : Matrix (Fin 1) (Fin c) K) (e : Matrix (Fin c) (Fin 1) K) (E₂ : Matrix (Fin c) (Fin p) K)
    (H₂ : Matrix (Fin 1) (Fin p) K) (H₁ : Matrix (Fin d) (Fin p) K) : Matrix (Fin c) (RR d) K :=
  Matrix.fromCols e (((1 : Matrix (Fin c) (Fin c) K) - e * ω) * E₂ * Matrix.fromCols H₂ᵀ H₁ᵀ)

theorem Yr_mul_Yi {c p d : ℕ} {ω : Matrix (Fin 1) (Fin c) K} {G₂ : Matrix (Fin p) (Fin 1) K}
    {G₁ : Matrix (Fin p) (Fin d) K} {T₂ : Matrix (Fin p) (Fin c) K} {e : Matrix (Fin c) (Fin 1) K}
    {E₂ : Matrix (Fin c) (Fin p) K} {H₂ : Matrix (Fin 1) (Fin p) K} {H₁ : Matrix (Fin d) (Fin p) K}
    (hωe : ω * e = 1) (hT₂e : T₂ * e = 0) (hT₂E₂ : T₂ * E₂ = 1) (h22 : H₂ * G₂ = 1) (h12 : H₁ * G₂ = 0)
    (h21 : H₂ * G₁ = 0) (h11 : H₁ * G₁ = 1) : Yr ω G₂ G₁ T₂ * Yi ω e E₂ H₂ H₁ = 1 := by
  have f1 : ω * (((1 : Matrix (Fin c) (Fin c) K) - e * ω) * E₂ * Matrix.fromCols H₂ᵀ H₁ᵀ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hωe,
      Matrix.one_mul, sub_self, Matrix.zero_mul, Matrix.zero_mul]
  have hT : T₂ * (((1 : Matrix (Fin c) (Fin c) K) - e * ω) * E₂) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hT₂E₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT₂e,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have f3 : ∀ (m : ℕ) (G : Matrix (Fin p) (Fin m) K), Gᵀ * T₂ * e = 0 := fun m G => by
    rw [Matrix.mul_assoc, hT₂e, Matrix.mul_zero]
  have f4 : ∀ (m : ℕ) (G : Matrix (Fin p) (Fin m) K),
      Gᵀ * T₂ * (((1 : Matrix (Fin c) (Fin c) K) - e * ω) * E₂ * Matrix.fromCols H₂ᵀ H₁ᵀ) =
        Matrix.fromCols (Gᵀ * H₂ᵀ) (Gᵀ * H₁ᵀ) := by
    intro m G
    calc Gᵀ * T₂ * (((1 : Matrix (Fin c) (Fin c) K) - e * ω) * E₂ * Matrix.fromCols H₂ᵀ H₁ᵀ) =
        Gᵀ * (T₂ * (((1 : Matrix (Fin c) (Fin c) K) - e * ω) * E₂)) * Matrix.fromCols H₂ᵀ H₁ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT, Matrix.mul_one, Matrix.mul_fromCols]
  rw [Yr, Yi, Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul, hωe, f1, f3, f3, f4, f4,
    ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul, h22, h12, h21,
    h11]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromRows_zero,
    Matrix.fromRows_fromCols_eq_fromBlocks, Matrix.fromBlocks_one]

/-! ### The `Q`-columns -/

/-- The `Q`-columns `(G₂ W s₄ | G₂ W s₅ | G₁)`. -/
def Yc {b q d : ℕ} (G₂ : Matrix (Fin b) (Fin q) K) (W : Matrix (Fin q) (Fin q) K) (s4 s5 : Matrix (Fin q) (Fin 1) K)
    (G₁ : Matrix (Fin b) (Fin d) K) : Matrix (Fin b) (QC d) K :=
  Matrix.fromCols (G₂ * W * s4) (Matrix.fromCols (G₂ * W * s5) G₁)

/-- A left inverse of `Yc`: `(s₄ᵀ W' H₂; s₅ᵀ W' H₂; H₁)`. -/
def Hc {b q d : ℕ} (H₂ : Matrix (Fin q) (Fin b) K) (W' : Matrix (Fin q) (Fin q) K) (s4 s5 : Matrix (Fin q) (Fin 1) K)
    (H₁ : Matrix (Fin d) (Fin b) K) : Matrix (QC d) (Fin b) K :=
  Matrix.fromRows (s4ᵀ * W' * H₂) (Matrix.fromRows (s5ᵀ * W' * H₂) H₁)

theorem Hc_mul_Yc {b q d : ℕ} {G₂ : Matrix (Fin b) (Fin q) K} {W W' : Matrix (Fin q) (Fin q) K}
    {s4 s5 : Matrix (Fin q) (Fin 1) K} {G₁ : Matrix (Fin b) (Fin d) K} {H₂ : Matrix (Fin q) (Fin b) K}
    {H₁ : Matrix (Fin d) (Fin b) K} (hW : W' * W = 1) (h22 : H₂ * G₂ = 1) (h12 : H₁ * G₂ = 0) (h21 : H₂ * G₁ = 0)
    (h11 : H₁ * G₁ = 1) (h44 : s4ᵀ * s4 = 1) (h45 : s4ᵀ * s5 = 0) (h54 : s5ᵀ * s4 = 0) (h55 : s5ᵀ * s5 = 1) :
    Hc H₂ W' s4 s5 H₁ * Yc G₂ W s4 s5 G₁ = 1 := by
  have k : ∀ u v : Matrix (Fin q) (Fin 1) K, uᵀ * W' * H₂ * (G₂ * W * v) = uᵀ * v := fun u v => by
    calc uᵀ * W' * H₂ * (G₂ * W * v) = uᵀ * (W' * (H₂ * G₂) * W) * v := by simp only [Matrix.mul_assoc]
      _ = uᵀ * v := by rw [h22, Matrix.mul_one, hW, Matrix.mul_one]
  have k1 : ∀ u : Matrix (Fin q) (Fin 1) K, uᵀ * W' * H₂ * G₁ = 0 := fun u => by
    rw [Matrix.mul_assoc, h21, Matrix.mul_zero]
  have k2 : ∀ v : Matrix (Fin q) (Fin 1) K, H₁ * (G₂ * W * v) = 0 := fun v => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h12, Matrix.zero_mul, Matrix.zero_mul]
  rw [Hc, Yc, Matrix.fromRows_mul_fromCols, Matrix.mul_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
    k, k, k, k, k1, k1, k2, k2, h11, h44, h45, h54, h55, Matrix.fromCols_zero, Matrix.fromRows_zero,
    Matrix.fromBlocks_one, Matrix.fromBlocks_one]

/-! ### The block-triangular operations -/

/-- `(X⁻¹, Δr; 0, Yr)`. -/
def Xrf {α β γ δ : Type} (A : Matrix α γ K) (Δ : Matrix α δ K) (D : Matrix β δ K) :
    Matrix (α ⊕ β) (γ ⊕ δ) K :=
  Matrix.fromBlocks A Δ 0 D

/-- `(X, 0; Δc, Yc)`. -/
def Xcf {α β γ δ : Type} (A : Matrix α γ K) (Δ : Matrix β γ K) (D : Matrix β δ K) :
    Matrix (α ⊕ β) (γ ⊕ δ) K :=
  Matrix.fromBlocks A 0 Δ D

theorem Xrf_mul_inv {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α]
    [DecidableEq β] {A : Matrix α γ K} {Δ : Matrix α δ K} {D : Matrix β δ K} {A' : Matrix γ α K}
    {D' : Matrix δ β K} (hA : A * A' = 1) (hD : D * D' = 1) :
    Xrf A Δ D * Matrix.fromBlocks A' (-(A' * Δ * D')) 0 D' = 1 := by
  have h : A * -(A' * Δ * D') + Δ * D' = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.one_mul, neg_add_cancel]
  rw [Xrf, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, hA, hD, h, Matrix.fromBlocks_one]

theorem inv_mul_Xcf {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq γ]
    [DecidableEq δ] {A : Matrix α γ K} {Δ : Matrix β γ K} {D : Matrix β δ K} {A' : Matrix γ α K}
    {D' : Matrix δ β K} (hA : A' * A = 1) (hD : D' * D = 1) :
    Matrix.fromBlocks A' 0 (-(D' * Δ * A')) D' * Xcf A Δ D = 1 := by
  have h : -(D' * Δ * A') * A + D' * Δ = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, hA, Matrix.mul_one, neg_add_cancel]
  rw [Xcf, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, hA, hD, h, Matrix.fromBlocks_one]

/-- Reindexing the rows of the row operation and the columns of the column operation. -/
theorem reindex_mul {ι κ ρ σ : Type} [Fintype ι] [Fintype κ] (eR : ι ≃ ρ) (eC : κ ≃ σ) (A : Matrix ρ ι K)
    (B : Matrix ι κ K) (C : Matrix κ σ K) :
    (A.submatrix eR id * B * C.submatrix id eC).reindex eR eC = A * B * C := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.mul_apply]

end FrameC
end R9
end KDV
