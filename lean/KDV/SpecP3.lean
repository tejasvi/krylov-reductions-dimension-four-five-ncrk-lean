import KDV.Spec3

/-!
# Lean statements: Theorem 1.4 of the multilinear non-commutative rank paper [Tom26c] (dimension bounds)

A linear subspace `L ⊆ Mat_{c×b}(F)` of dimension `≤ m` is encoded, as in `KDV.Spec`, as the matrix space
`span{A_1, …, A_k}` (`k ≤ m`) of a linear matrix `∑_j x_j A_j` (an `ℳ_1`-matrix `M : MdMatrix F n (Fin c) (Fin b)`
with `n 0 = k`); `crk(L) = commRank M`, `ncrk(L) = ncrkL M = ncrk_{F̄}(L)` and `ncrk_F(L) = ncrkOver F (range A)`.
`α_F(m)` is `alphaF F m`.
-/

namespace KDV

open MLNC Matrix Module

/-- **[Tom26c, Theorem 1.4(1)]**: over every field `F`, a matrix space of dimension `≤ 2` has
`ncrk_F(L) = ncrk(L) = crk(L)`; so `α_F(1) = α_F(2) = 1`. -/
def stmt_p3_dim2 : Prop :=
  ∀ (F : Type) [Field F],
    (∀ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ 2 →
      ncrkOver F (Set.range (coeffMats M)) = ncrkL M ∧ ncrkL M = commRank M) ∧
    alphaF F 1 = 1 ∧ alphaF F 2 = 1

/-- **[Tom26c, Theorem 1.4(2)]**, the upper bound and `α_F(3)`: over every field `F`, a matrix space of dimension
`≤ 3` with `crk(L) = r` has `ncrk_F(L) = ncrk(L) ≤ ⌊3r/2⌋`; in particular `α_F(3) = 3/2`. (The exactness of
`⌊3r/2⌋` over every field and for every `r ≥ 0` is `MLNC.stmt_thm_dim3_exact`.) -/
def stmt_p3_dim3 : Prop :=
  ∀ (F : Type) [Field F],
    (∀ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ 3 →
      ncrkOver F (Set.range (coeffMats M)) = ncrkL M ∧ ncrkL M ≤ 3 * commRank M / 2) ∧
    alphaF F 3 = 3 / 2

/-- **[Tom26c, Theorem 1.4(3)]**, the `3`-dimensional column-span inequality over `F̄`: this is exactly `H_span3`
(`KDV.Spec3`): for `Q ⊆ Mat_{c×b}(K)`, `K` algebraically closed, `dim Q ≤ 3`, `r_Q = crk(Q)`,
`d_Q ≤ 3(2 r_Q − ncrk(Q))` and `d_Q^{row} ≤ 3(2 r_Q − ncrk(Q))`. (Its sharpness is stated in `KDV.SpecP3S`.) -/
def stmt_p3_span3 : Prop := H_span3

/-- **[Tom26c, Theorem 1.4(4)]**: over every field `F`, `α_F(4) ≤ 5/3`; for every `m ≥ 4`,
`2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 1/(3 · 2^{m−4})` (`⌈m/2⌉ = (m + 1)/2`); a matrix space of dimension `≤ 4` with
`crk(L) = 6` has `ncrk(L) ≤ 9`, attained over every field; and `ncrk(L) = 10` at `crk(L) = 6` is attained in
dimension `5` (by `X(2, 5)`). -/
def stmt_p3_dim4 : Prop :=
  ∀ (F : Type) [Field F],
    alphaF F 4 ≤ 5 / 3 ∧
    (∀ m : ℕ, 4 ≤ m →
      2 - 1 / (((m + 1) / 2 : ℕ) : ℝ) ≤ alphaF F m ∧ alphaF F m ≤ 2 - 1 / (3 * 2 ^ (m - 4))) ∧
    (∀ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ 4 → commRank M = 6 →
      ncrkL M ≤ 9) ∧
    (∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
      n 0 ≤ 4 ∧ commRank M = 6 ∧ ncrkL M = 9) ∧
    (∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
      n 0 ≤ 5 ∧ commRank M = 6 ∧ ncrkL M = 10)

end KDV
