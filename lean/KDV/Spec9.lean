import KDV.Spec

/-!
# Lean statement: Theorem 1.1(2) away from `r = 9`

`M_{F,4}(r) = ⌊3r/2⌋` for `r ∈ {0, …, 8} ∪ {10, 12}`, i.e. Theorem 1.1(2) (`stmt_thm_alpha4_exact`) with the rank
`r = 9` omitted.
-/

namespace KDV

/-- **Theorem 1.1(2)** for `r ∈ {0, …, 8} ∪ {10, 12}`: `M_{F,4}(r) = ⌊3r/2⌋`. -/
def stmt_thm_alpha4_exact_ne9 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ), r ≤ 8 ∨ r = 10 ∨ r = 12 → MFm F 4 r = 3 * r / 2

end KDV
