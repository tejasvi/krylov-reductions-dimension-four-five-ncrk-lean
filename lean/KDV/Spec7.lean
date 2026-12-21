import KDV.Spec

/-!
# Theorem 1.1(2) at the ranks that follow from Theorem 1.1(1)

`M_{F,4}(r) = ⌊3r/2⌋` for `r ≤ 6`, `r = 8` and `r = 10`. (The values `r = 7` and `r = 12` follow from Theorem 1.2,
`KDV.Spec9`; the value `r = 9` is not formalized.)
-/

namespace KDV

/-- **Theorem 1.1(2)** for `r ∈ {0, …, 6, 8, 10}`. -/
def stmt_thm_alpha4_exact_part : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ), r ≤ 6 ∨ r = 8 ∨ r = 10 → MFm F 4 r = 3 * r / 2

end KDV
