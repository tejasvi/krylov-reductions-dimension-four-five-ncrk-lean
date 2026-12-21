import KDV.Spec

/-!
# Lean statements: the unconstrained maximum `M(r)` and the comparison in Theorem 1.1(2)

The paper writes `M(r) := max_{crk(L) = r} ncrk(L)` for the unconstrained maximum, with no bound on `dim L`.
Here it is `MF F r`, over a field `F`, with the same encoding as `MFm` (`KDV.Spec`): a linear subspace
`L ⊆ Mat_{c×b}(F)` is the span of the coefficient matrices of an `ℳ_1`-matrix `M : MdMatrix F n (Fin c) (Fin b)`,
`crk(L) = commRank M` and `ncrk(L) = ncrkL M`. Since `ncrk(L) ≤ 2 crk(L)`, the defining set is bounded above
(`stmt_mf_bddAbove`), so `MF F r` is a maximum. The lower bounds below hold over every field, so they also bound the
maximum taken over all fields.

* `HasCrkNcrk F r w`: some `L` over `F` has `crk(L) = r` and `ncrk(L) = w`.
* `stmt_witness_table`: the direct sums in independent variables `X(2, 5)`, `X(2, 5) ⊕ E₁₁`, `X(2, 5) ⊕ Alt₃`,
  `X(2, 5) ⊕ Alt₃ ⊕ E₁₁`, `X(2, 5) ⊕ Alt₃^{⊕ 2}` and `X(2, 5) ⊕ X(2, 5)` give `(crk, ncrk) = (6, 10)`, `(7, 11)`,
  `(8, 13)`, `(9, 14)`, `(10, 16)`, `(12, 20)` over every field.
* `stmt_mf_lower`: `M(6) ≥ 10`, `M(7) ≥ 11`, `M(8) ≥ 13`, `M(9) ≥ 14`, `M(10) ≥ 16` and `M(12) ≥ 20`
  (the paper's witnesses; `M(12) ≥ 20` is also the comparison of [Tom26d, Theorem 1.1(2)]).
* `stmt_mr_comparison`: **Theorem 1.1(2)**, last sentence: `M_{F,4}(r) < M(r)` for
  `r ∈ {6, 7, 8, 9, 10, 12}`, and `M_{F,4}(12) + 2 ≤ M(12)`.
* `stmt_mr_comparison_ne9`: the same without `r = 9` (whose instance is equivalent to `M_{F,4}(9) ≤ 13`, the rank
  `r = 9` of Theorem 1.1(2)).
-/

namespace KDV

open MLNC

/-- **`M(r) := max {ncrk(L) : crk(L) = r}`** over `F`, with no bound on `dim L`. -/
noncomputable def MF (F : Type) [Field F] (r : ℕ) : ℕ :=
  sSup {s | ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), commRank M = r ∧ s = ncrkL M}

/-- The set defining `MF F r` is bounded above (`ncrk(L) ≤ 2 crk(L)`), so `MF F r` is its maximum. -/
def stmt_mf_bddAbove : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ),
    BddAbove {s | ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), commRank M = r ∧ s = ncrkL M}

/-- Some linear subspace `L` over `F` has `crk(L) = r` and `ncrk(L) = w`. -/
def HasCrkNcrk (F : Type) [Field F] (r w : ℕ) : Prop :=
  ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), commRank M = r ∧ ncrkL M = w

/-- **The witness table** (direct sums in independent variables of `X(2, 5)`, `Alt₃` and `E₁₁`): over every field,
`(crk, ncrk) = (6, 10), (7, 11), (8, 13), (9, 14), (10, 16), (12, 20)` are attained. -/
def stmt_witness_table : Prop :=
  ∀ (F : Type) [Field F], HasCrkNcrk F 6 10 ∧ HasCrkNcrk F 7 11 ∧ HasCrkNcrk F 8 13 ∧ HasCrkNcrk F 9 14 ∧
    HasCrkNcrk F 10 16 ∧ HasCrkNcrk F 12 20

/-- **Lower bounds on `M(r)`** over every field: `M(6) ≥ 10`, `M(7) ≥ 11`, `M(8) ≥ 13`, `M(9) ≥ 14`,
`M(10) ≥ 16`, `M(12) ≥ 20`. -/
def stmt_mf_lower : Prop :=
  ∀ (F : Type) [Field F],
    10 ≤ MF F 6 ∧ 11 ≤ MF F 7 ∧ 13 ≤ MF F 8 ∧ 14 ≤ MF F 9 ∧ 16 ≤ MF F 10 ∧ 20 ≤ MF F 12

/-- **Theorem 1.1(2)**, the comparison with the unconstrained maximum: over every field `F`,
`M_{F,4}(r) < M(r)` for every `r ∈ {6, 7, 8, 9, 10, 12}`, and `M_{F,4}(12) = 18 ≤ M(12) − 2`. -/
def stmt_mr_comparison : Prop :=
  ∀ (F : Type) [Field F],
    (∀ r : ℕ, r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 12 → MFm F 4 r < MF F r) ∧
      MFm F 4 12 + 2 ≤ MF F 12

/-- **Theorem 1.1(2)**, the comparison with the unconstrained maximum at the ranks other than `9`: over every field
`F`, `M_{F,4}(r) < M(r)` for every `r ∈ {6, 7, 8, 10, 12}`, and `M_{F,4}(12) = 18 ≤ M(12) − 2`. -/
def stmt_mr_comparison_ne9 : Prop :=
  ∀ (F : Type) [Field F],
    (∀ r : ℕ, r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 10 ∨ r = 12 → MFm F 4 r < MF F r) ∧
      MFm F 4 12 + 2 ≤ MF F 12

end KDV
