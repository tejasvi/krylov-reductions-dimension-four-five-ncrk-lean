import KDV.Spec4

/-!
# The Kronecker reduction of the singular part of a matrix pencil (interface)

`toep d M₁ M₂` is the block-Toeplitz matrix whose kernel is the space of homogeneous polynomial kernel vectors
`v(x, y) = ∑_j x^{d−j} y^j v_j` of degree `d` of the pencil `x M₁ + y M₂`:
`M₁ v₀ = 0`, `M₂ v_j + M₁ v_{j+1} = 0` (`j < d`), `M₂ v_d = 0`.

`H_KCF'` is the statement of `H_KCF` over every infinite field. It is proved from three steps:
`stmt_kcf_min` (the coefficient vectors of a kernel vector of minimal degree `ε` and their images are linearly
independent), `stmt_kcf_split` (a pencil with a kernel vector of minimal degree `ε ≥ 1` is strictly equivalent to
`L_ε ⊕ Â`) and `stmt_kcf_gen` (a pencil without polynomial kernel vectors has full column rank at some point).
-/

namespace KDV

open Matrix Module

/-- The block-Toeplitz matrix of the pencil `x M₁ + y M₂` in degree `d`. -/
def toep {K : Type} [Field K] {m s : ℕ} (d : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin s) K) :
    Matrix (Fin (d + 2) × Fin m) (Fin (d + 1) × Fin s) K :=
  Matrix.of fun p q =>
    if p.1.val = q.1.val then M₁ p.2 q.2 else if p.1.val = q.1.val + 1 then M₂ p.2 q.2 else 0

/-- Minimal degree: the coefficient vectors `v₀, …, v_ε` of a nonzero kernel vector of minimal degree `ε` are
linearly independent, and so are `M₂ v₀, …, M₂ v_{ε−1}`. -/
def stmt_kcf_min : Prop :=
  ∀ (K : Type) [Field K] (m s : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin s) K) (ε : ℕ) (v : Fin (ε + 1) × Fin s → K),
    toep ε M₁ M₂ *ᵥ v = 0 → v ≠ 0 → (∀ d < ε, ∀ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 → w = 0) →
      LinearIndependent K (fun j : Fin (ε + 1) => fun b => v (j, b)) ∧
      LinearIndependent K (fun j : Fin ε => M₂ *ᵥ fun b => v (j.castSucc, b))

/-- Splitting off `L_ε`: a pencil with a nonzero kernel vector of minimal degree `ε ≥ 1` is strictly equivalent to
`L_ε ⊕ Â`. -/
def stmt_kcf_split : Prop :=
  ∀ (K : Type) [Field K] (m s : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin s) K) (ε : ℕ) (v : Fin (ε + 1) × Fin s → K),
    1 ≤ ε → toep ε M₁ M₂ *ᵥ v = 0 → v ≠ 0 →
    (∀ d < ε, ∀ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 → w = 0) →
      ∃ (m' s' : ℕ) (eR : Fin m ≃ Fin ε ⊕ Fin m') (eC : Fin s ≃ Fin (ε + 1) ⊕ Fin s')
        (U : Matrix (Fin m) (Fin m) K) (V : Matrix (Fin s) (Fin s) K) (A₁ A₂ : Matrix (Fin m') (Fin s') K),
        IsUnit U.det ∧ IsUnit V.det ∧
        (U * M₁ * V).reindex eR eC = Matrix.fromBlocks (LBx ε) 0 0 A₁ ∧
        (U * M₂ * V).reindex eR eC = Matrix.fromBlocks (LBy ε) 0 0 A₂

/-- The generic step: over an infinite field, a pencil without nonzero polynomial kernel vectors has full column
rank at some point. -/
def stmt_kcf_gen : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (m s : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin s) K),
    (∀ (d : ℕ) (w : Fin (d + 1) × Fin s → K), toep d M₁ M₂ *ᵥ w = 0 → w = 0) →
      ∃ x₀ y₀ : K, (x₀ • M₁ + y₀ • M₂).rank = s

/-- `H_KCF` over every infinite field. -/
def H_KCF' : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (m s : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin s) K),
    ∃ (a b zr z0 k : ℕ) (ε : Fin k → ℕ) (eR : Fin m ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr))
      (eC : Fin s ≃ Fin b ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0))
      (U : Matrix (Fin m) (Fin m) K) (V : Matrix (Fin s) (Fin s) K) (A₁ A₂ : Matrix (Fin a) (Fin b) K),
      (∀ i, 1 ≤ ε i) ∧ IsUnit U.det ∧ IsUnit V.det ∧
      (U * M₁ * V).reindex eR eC =
        Matrix.fromBlocks A₁ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 0 0) ∧
      (U * M₂ * V).reindex eR eC =
        Matrix.fromBlocks A₂ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 0 0) ∧
      ∃ x₀ y₀ : K, (x₀ • A₁ + y₀ • A₂).rank = b

end KDV
