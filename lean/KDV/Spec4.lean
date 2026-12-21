import KDV.Spec3
import Mathlib.Data.Matrix.Block

/-!
# The Kronecker canonical form of a matrix pencil (the form used); statements for the first Krylov stage

The Krylov reduction of the paper places auxiliary `2`-dimensional pencils in Kronecker canonical form over `F̄`
[Gan59, Ch. XII]. Only the following consequence of that theorem is used (`H_KCF`, proved in `KDV.KCFMain`): after
row and column operations, a pencil `x M₁ + y M₂` is block diagonal, with a part that is injective at some point
`(x₀, y₀)` (the regular and left-singular blocks) and a part that is a direct sum of right-singular blocks
`L_ε(x, y)` (`ε ≥ 1`: `x` on the diagonal, `y` on the superdiagonal, size `ε × (ε + 1)`) together with zero rows and
columns.
-/

namespace KDV

open MLNC Matrix Module

/-- The `x`-part of the right-singular block `L_ε`: ones in positions `(i, i)`. -/
def LBx (ε : ℕ) {K : Type} [Field K] : Matrix (Fin ε) (Fin (ε + 1)) K :=
  fun i j => if j.val = i.val then 1 else 0

/-- The `y`-part of the right-singular block `L_ε`: ones in positions `(i, i + 1)`. -/
def LBy (ε : ℕ) {K : Type} [Field K] : Matrix (Fin ε) (Fin (ε + 1)) K :=
  fun i j => if j.val = i.val + 1 then 1 else 0

/-- The consequence of the **Kronecker canonical form** [Gan59, Ch. XII] used here (proved as `KDV.kcf`): for matrices
`M₁, M₂` over an algebraically closed field there are invertible `U`, `V`, a splitting of the rows as
`Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin z_r)` and of the columns as `Fin b ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z₀)` (`ε i ≥ 1`)
such that `U Mⱼ V` (`j = 1, 2`) is block diagonal with blocks `Aⱼ` (the injective part: `x₀ A₁ + y₀ A₂` has rank
`b` for some `x₀, y₀`), `⊕ᵢ L_{ε i}` (its `x`- and `y`-parts) and a zero block. -/
def H_KCF : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (m s : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin s) K),
    ∃ (a b zr z0 k : ℕ) (ε : Fin k → ℕ) (eR : Fin m ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr))
      (eC : Fin s ≃ Fin b ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0))
      (U : Matrix (Fin m) (Fin m) K) (V : Matrix (Fin s) (Fin s) K) (A₁ A₂ : Matrix (Fin a) (Fin b) K),
      (∀ i, 1 ≤ ε i) ∧ IsUnit U.det ∧ IsUnit V.det ∧
      (U * M₁ * V).reindex eR eC =
        Matrix.fromBlocks A₁ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 0 0) ∧
      (U * M₂ * V).reindex eR eC =
        Matrix.fromBlocks A₂ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 0 0) ∧
      ∃ x₀ y₀ : K, (x₀ • A₁ + y₀ • A₂).rank = b

/-- **Lemma 2.2(2)**, the compression inequality of the first Krylov stage (for a standalone space, as the lemma
allows): let `Q'` be a matrix space over an algebraically closed field `K`, of `(r_Q + c') × (r_Q + b')` matrices,
with `dim Q' ≤ 3`, all ranks `≤ r_Q`, containing `diag(I_{r_Q}, 0)`, and let `r_{Q_Q}` be the maximal rank of its
top-right block `Q_Q`. Then `Q'` has a compression `(p, q)` with `p + 2q ≤ 2 r_Q − r_{Q_Q}`. -/
def stmt_krylov_comp : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (rq c' b' : ℕ)
    (Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)),
    finrank K Q' ≤ 3 → Matrix.fromBlocks 1 0 0 0 ∈ Q' → (∀ X ∈ Q', X.rank ≤ rq) →
      ∃ (U : Submodule K (Fin rq ⊕ Fin b' → K)) (V : Submodule K (Fin rq ⊕ Fin c' → K)),
        (∀ X ∈ Q', ∀ u ∈ U, X *ᵥ u ∈ V) ∧
        finrank K V + 2 * (rq + b' - finrank K U) + sSup ((fun X : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K =>
          X.toBlocks₁₂.rank) '' Q') ≤ 2 * rq

/-- The single-stage bound at the end of **Lemma 2.2(3)**: `ncrk(L) ≤ (8/5) r` for every `L` with `dim_F(L) ≤ 4`. -/
def stmt_eight_fifths : Prop :=
  ∀ (F : Type) [Field F] (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ 4 →
    5 * ncrkL M ≤ 8 * commRank M

end KDV
