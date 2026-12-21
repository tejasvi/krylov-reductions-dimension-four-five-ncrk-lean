import MLNC.Spec5
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Lean statements: Krylov reductions and dimension-four/five non-commutative rank bounds

A linear subspace `L ⊆ Mat_{c×b}(F)` of dimension `≤ m` is encoded as the matrix space `span{A_1, …, A_k}` (`k ≤ m`)
of a linear matrix `∑_j x_j A_j` (an `ℳ_1`-matrix of the MLNC library, `MdMatrix F n (Fin c) (Fin b)` with
`n 0 = k`); `crk(L) = CR(M)` and `ncrk(L) = ncrk_{F̄}(L)`.
-/

namespace KDV

open MLNC Matrix Module

/-- `ncrk(L) := ncrk_{F̄}(L)` for the matrix space `L = span{A_j}` of a linear matrix. -/
noncomputable def ncrkL {F : Type} [Field F] {n : Fin 1 → ℕ} {c b : ℕ} (M : MdMatrix F n (Fin c) (Fin b)) : ℕ :=
  ncrkOver (AlgebraicClosure F) (Set.range (coeffMats M))

/-- `α_F(m) := sup {ncrk(L)/crk(L) : dim_F(L) ≤ m, crk(L) > 0}`. -/
noncomputable def alphaF (F : Type) [Field F] (m : ℕ) : ℝ :=
  sSup {x | ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
    n 0 ≤ m ∧ 0 < commRank M ∧ x = (ncrkL M : ℝ) / commRank M}

/-- `M_{F,m}(r) := max {ncrk(L) : dim_F(L) ≤ m, crk(L) = r}`. -/
noncomputable def MFm (F : Type) [Field F] (m r : ℕ) : ℕ :=
  sSup {s | ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
    n 0 ≤ m ∧ commRank M = r ∧ s = ncrkL M}

/-- **Theorem 1.1(1)**: for every field `F` and every `L` with `dim_F(L) ≤ 4`, `ncrk_F(L) = ncrk(L) ≤ (259/162) r`,
`r = crk(L)`. -/
def stmt_thm_alpha4 : Prop :=
  ∀ (F : Type) [Field F] (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ 4 →
    ncrkOver F (Set.range (coeffMats M)) = ncrkL M ∧ 162 * ncrkL M ≤ 259 * commRank M

/-- **Theorem 1.1(1)**, consequences: `3/2 ≤ α_F(4) ≤ 259/162` and `M_{F,4}(5t) ≤ 8t − 1` for `t ≥ 1`. -/
def stmt_thm_alpha4_cons : Prop :=
  ∀ (F : Type) [Field F], 3 / 2 ≤ alphaF F 4 ∧ alphaF F 4 ≤ 259 / 162 ∧ ∀ t : ℕ, 1 ≤ t → MFm F 4 (5 * t) ≤ 8 * t - 1

/-- **Theorem 1.1(2)**: `M_{F,4}(r) = ⌊3r/2⌋` for `r ∈ {0, …, 10} ∪ {12}`. (The comparison with `M(r)` in its last
sentence is `stmt_mr_comparison`, `SpecMr.lean`.) -/
def stmt_thm_alpha4_exact : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ), r ≤ 10 ∨ r = 12 → MFm F 4 r = 3 * r / 2

/-- **Theorem 1.2**: `M_{F,4}(5t + 2) ≤ 8t + 2` (`t ≥ 1`), `M_{F,4}(10u + 4) ≤ 16u + 5` (`u ≥ 2`),
`M_{F,4}(10u + 9) ≤ 16u + 13` (`u ≥ 4`). -/
def stmt_thm_syzygy : Prop :=
  ∀ (F : Type) [Field F],
    (∀ t : ℕ, 1 ≤ t → MFm F 4 (5 * t + 2) ≤ 8 * t + 2) ∧
    (∀ u : ℕ, 2 ≤ u → MFm F 4 (10 * u + 4) ≤ 16 * u + 5) ∧
    (∀ u : ℕ, 4 ≤ u → MFm F 4 (10 * u + 9) ≤ 16 * u + 13)

/-- **Theorem 1.3(1)**: for `L` over an algebraically closed field `K` with `dim(L) ≤ 4`, all ranks `≤ r`,
`r ≥ 1`, decomposed around `A = diag(I_r, 0) ∈ L` as `B = (P Q; R 0)`: if `dim Q(L) ≤ 2` or `dim R(L) ≤ 2`, then
`ncrk(L) ≤ (3/2) r`. -/
def stmt_thm_4d_span1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    finrank K L ≤ 4 → 1 ≤ r → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    (finrank K (Submodule.span K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' L)) ≤ 2 ∨
      finrank K (Submodule.span K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' L)) ≤ 2) →
    2 * ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) ≤ 3 * r

/-- **Theorem 1.3(2)**: for `L ⊆ Mat_{c×b}(K)`, `K` algebraically closed, `dim(L) ≤ 4`, `r = crk(L) ≥ 1` (the maximal
rank) and `N = ncrk(L) − r > r/2`: `99 d_col(L) + 1782 N ≤ 1237 r` and `99 d_row(L) + 1782 N ≤ 1237 r`, where
`d_col`, `d_row` are the dimensions of the spans of the column and row spaces of the members of `L`. -/
def stmt_thm_4d_span2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (c b : ℕ) (L : Submodule K (Matrix (Fin c) (Fin b) K)),
    finrank K L ≤ 4 → 1 ≤ sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' L) →
    let r := sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' L)
    let N := ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K)) - r
    r < 2 * N →
      99 * finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range B.mulVecLin)) +
          1782 * N ≤ 1237 * r ∧
      99 * finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range Bᵀ.mulVecLin)) +
          1782 * N ≤ 1237 * r

/-- **Theorem 1.4(1)**: for every field `F` and `L` with `dim_F(L) ≤ 5`, `ncrk_F(L) = ncrk(L) ≤ (6385/3564) r`. -/
def stmt_thm_alpha5 : Prop :=
  ∀ (F : Type) [Field F] (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ 5 →
    ncrkOver F (Set.range (coeffMats M)) = ncrkL M ∧ 3564 * ncrkL M ≤ 6385 * commRank M

/-- **Theorem 1.4**, consequences: `5/3 ≤ α_F(5) ≤ 6385/3564`; for every `m ≥ 5`,
`2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 743/(3564 · 2^{m−5})`; and `M_{F,5}(15) ≤ 26`, `M_{F,5}(20) ≤ 35`, `M_{F,5}(25) ≤ 44`,
`M_{F,5}(30) ≤ 53`. -/
def stmt_thm_alpha5_cons : Prop :=
  ∀ (F : Type) [Field F],
    5 / 3 ≤ alphaF F 5 ∧ alphaF F 5 ≤ 6385 / 3564 ∧
    (∀ m : ℕ, 5 ≤ m → 2 - 1 / (((m + 1) / 2 : ℕ) : ℝ) ≤ alphaF F m ∧
      alphaF F m ≤ 2 - 743 / (3564 * 2 ^ (m - 5))) ∧
    MFm F 5 15 ≤ 26 ∧ MFm F 5 20 ≤ 35 ∧ MFm F 5 25 ≤ 44 ∧ MFm F 5 30 ≤ 53

end KDV
