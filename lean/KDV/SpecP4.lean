import KDV.Spec

/-!
# Lean statements: [Tom26d, Theorem 1.1]

[Tom26d, Theorem 1.1], in the encoding of `KDV.Spec` (a space `L ⊆ Mat_{c×b}(F)` of dimension `≤ m` is the span of the
coefficient matrices of a linear matrix `M`; `crk(L) = CR(M)`, `ncrk(L) = ncrk_{F̄}(L)`):

* (1) every `L` with `dim_F(L) ≤ 4` satisfies `ncrk_F(L) = ncrk(L) ≤ (160/97) crk(L)`; hence `3/2 ≤ α_F(4) ≤ 160/97`,
  and `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 34/(97 · 2^{m−4})` for every `m ≥ 4`;
* (2) `M_{F,4}(r) = ⌊3r/2⌋` for `0 ≤ r ≤ 8`, and `M_{F,4}(11) ≤ 17`, `M_{F,4}(12) ≤ 19`.
-/

namespace KDV

open MLNC

/-- **[Tom26d, Theorem 1.1(1)]**: for every field `F`, `ncrk_F(L) = ncrk(L) ≤ (160/97) crk(L)` when `dim_F(L) ≤ 4`;
`3/2 ≤ α_F(4) ≤ 160/97`; and `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 34/(97 · 2^{m−4})` for every `m ≥ 4`. -/
def stmt_p4_thm11_1 : Prop :=
  ∀ (F : Type) [Field F],
    (∀ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ 4 →
      ncrkOver F (Set.range (coeffMats M)) = ncrkL M ∧ 97 * ncrkL M ≤ 160 * commRank M) ∧
    3 / 2 ≤ alphaF F 4 ∧ alphaF F 4 ≤ 160 / 97 ∧
    ∀ m : ℕ, 4 ≤ m → 2 - 1 / (((m + 1) / 2 : ℕ) : ℝ) ≤ alphaF F m ∧
      alphaF F m ≤ 2 - 34 / (97 * 2 ^ (m - 4))

/-- **[Tom26d, Theorem 1.1(2)]**: `M_{F,4}(r) = ⌊3r/2⌋` for `0 ≤ r ≤ 8`, `M_{F,4}(11) ≤ 17` and `M_{F,4}(12) ≤ 19`. -/
def stmt_p4_thm11_2 : Prop :=
  ∀ (F : Type) [Field F], (∀ r : ℕ, r ≤ 8 → MFm F 4 r = 3 * r / 2) ∧ MFm F 4 11 ≤ 17 ∧ MFm F 4 12 ≤ 19

end KDV
