import KDV.Spec

/-!
# [Tom26c, Theorem 1.4(1)–(3)] (statements)

The paper uses [Tom26c, Theorem 1.4(1)–(3)] (the multilinear non-commutative rank paper, Zenodo
10.5281/zenodo.25458155) as tools. Parts (1) and (3) rest on the Kronecker canonical form of matrix pencils; both are
stated here and derived from the Kronecker canonical form statement `H_KCF` of `KDV.Spec4`
(`KDV.dim2`, `KDV.span3`), which is proved (`KDV.kcf`). Part (2) (the upper bound `⌊3r/2⌋`) follows from part (1)
and Lemma 3.1(2) of that paper.
-/

namespace KDV

open MLNC Matrix Module

/-- [Tom26c, Theorem 1.4(1)]: over an algebraically closed field, a matrix space of dimension `≤ 2` has
`ncrk(L) = crk(L)` (`crk(L)` = the maximal rank of a member). -/
def H_dim2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (c b : ℕ) (L : Submodule K (Matrix (Fin c) (Fin b) K)),
    finrank K L ≤ 2 →
      ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K)) = sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' L)

/-- [Tom26c, Theorem 1.4(3)] (the `3`-dimensional column-span inequality): over an algebraically closed field, a
matrix space `Q` of dimension `≤ 3` with `r_Q = crk(Q)` satisfies `d_col(Q) ≤ 3(2 r_Q − ncrk(Q))` and
`d_row(Q) ≤ 3(2 r_Q − ncrk(Q))`. -/
def H_span3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (c b : ℕ) (L : Submodule K (Matrix (Fin c) (Fin b) K)),
    finrank K L ≤ 3 →
      let rQ := sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' L)
      let n := ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K))
      (finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range B.mulVecLin)) : ℤ) ≤
          3 * (2 * rQ - n) ∧
        (finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range Bᵀ.mulVecLin)) : ℤ) ≤
          3 * (2 * rQ - n)

/-- [Tom26c, Theorem 1.4(2)], upper bound: over an algebraically closed field, a matrix space of dimension `≤ 3`
has `ncrk(L) ≤ ⌊3 crk(L)/2⌋`. -/
def stmt_dim3_ub : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (c b : ℕ) (L : Submodule K (Matrix (Fin c) (Fin b) K)),
    finrank K L ≤ 3 →
      2 * ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K)) ≤
        3 * sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' L)

end KDV
