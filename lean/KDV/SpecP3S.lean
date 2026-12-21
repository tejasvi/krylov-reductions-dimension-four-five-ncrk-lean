import KDV.SpecP3

/-!
# Lean statements: Theorem 1.4 of [Tom26c], the exactness of part (2) and the sharpness of part (3)

* `stmt_p3_dim3_full`: Theorem 1.4(2) together with the exactness of `⌊3r/2⌋` (`MLNC.stmt_thm_dim3_exact`).
* `stmt_p3_span3_sharp`, `stmt_p3_span3_sharp_row`: the sharpness clause of Theorem 1.4(3) ("this bound is sharp
  in every characteristic"), for the column span and for the row span. Equality `d_Q = 3(2 r_Q − ncrk(Q))` is
  required together with `ncrk(Q) > r_Q` for `r_Q ≥ 2`: when `ncrk(Q) = r_Q` the bound reduces to the trivial
  `d_Q ≤ 3 r_Q`, so the sharpness is informative exactly where `ncrk(Q) > crk(Q)`. With Theorem 1.4(2) the two
  conditions force `(r_Q, ncrk(Q), d_Q) = (1, 1, 3), (2, 3, 3), (3, 4, 6)`.
* `stmt_p3_span3_full`: Theorem 1.4(3) in full, i.e. `stmt_p3_span3` (`= H_span3`) with both sharpness clauses.

`stmt_p3_span3` itself (`KDV.SpecP3`) states only the inequality; the sharpness is stated here.
-/

namespace KDV

open MLNC Matrix Module

/-- **[Tom26c, Theorem 1.4(2)]** in full: the bound `ncrk_F(L) = ncrk(L) ≤ ⌊3 crk(L)/2⌋` and `α_F(3) = 3/2`
(`stmt_p3_dim3`), together with its exactness over every field and for every `r` (`MLNC.stmt_thm_dim3_exact`). -/
def stmt_p3_dim3_full : Prop := stmt_p3_dim3 ∧ MLNC.stmt_thm_dim3_exact

/-- **[Tom26c, Theorem 1.4(3)]**, sharpness of the column bound: over every algebraically closed field `K`, for
every `r_Q ∈ {1, 2, 3}` some `Q ⊆ Mat_{c×b}(K)` with `dim Q ≤ 3` and `crk(Q) = r_Q` has
`d_Q = 3(2 r_Q − ncrk(Q))`, and `ncrk(Q) > r_Q` when `r_Q ≥ 2`. -/
def stmt_p3_span3_sharp : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (rq : ℕ), 1 ≤ rq → rq ≤ 3 →
    ∃ (c b : ℕ) (Q : Submodule K (Matrix (Fin c) (Fin b) K)),
      finrank K Q ≤ 3 ∧ sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' Q) = rq ∧
      (finrank K (Submodule.span K (⋃ B ∈ (Q : Set (Matrix (Fin c) (Fin b) K)), Set.range B.mulVecLin)) : ℤ) =
        3 * (2 * rq - ncrkOver K (Q : Set (Matrix (Fin c) (Fin b) K))) ∧
      (2 ≤ rq → rq < ncrkOver K (Q : Set (Matrix (Fin c) (Fin b) K)))

/-- **[Tom26c, Theorem 1.4(3)]**, sharpness of the row bound: over every algebraically closed field `K`, for every
`r_Q ∈ {1, 2, 3}` some `Q ⊆ Mat_{c×b}(K)` with `dim Q ≤ 3` and `crk(Q) = r_Q` has
`d_Q^{row} = 3(2 r_Q − ncrk(Q))`, and `ncrk(Q) > r_Q` when `r_Q ≥ 2`. -/
def stmt_p3_span3_sharp_row : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (rq : ℕ), 1 ≤ rq → rq ≤ 3 →
    ∃ (c b : ℕ) (Q : Submodule K (Matrix (Fin c) (Fin b) K)),
      finrank K Q ≤ 3 ∧ sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' Q) = rq ∧
      (finrank K (Submodule.span K (⋃ B ∈ (Q : Set (Matrix (Fin c) (Fin b) K)), Set.range Bᵀ.mulVecLin)) : ℤ) =
        3 * (2 * rq - ncrkOver K (Q : Set (Matrix (Fin c) (Fin b) K))) ∧
      (2 ≤ rq → rq < ncrkOver K (Q : Set (Matrix (Fin c) (Fin b) K)))

/-- **[Tom26c, Theorem 1.4(3)]** in full: the column and row bounds (`stmt_p3_span3 = H_span3`) and their
sharpness. -/
def stmt_p3_span3_full : Prop := stmt_p3_span3 ∧ stmt_p3_span3_sharp ∧ stmt_p3_span3_sharp_row

end KDV
