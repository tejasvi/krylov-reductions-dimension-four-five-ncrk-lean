import KDV.Exact
import KDV.Spec9
import KDV.SpecSyz

/-!
# Theorem 1.1(2) for `r ∈ {0, …, 8} ∪ {10, 12}`

* `r ≤ 6`, `r = 8`, `r = 10`: `⌊259 r / 162⌋ = ⌊3r/2⌋`, so Theorem 1.1(1) suffices (`Exact.thm_alpha4_exact_part`).
* `r = 7 = 5 · 1 + 2`: Theorem 1.2(1) at `t = 1` gives `M_{F,4}(7) ≤ 8 + 2 = 10 = ⌊21/2⌋`.
* `r = 12`: `M_{F,4}(12) = 18`.

In each case the lower bound is `⌊3r/2⌋ ≤ M_{F,4}(r)` (`Lower.mfm4_lb`). `exact_ne9_of_exact` checks that the statement
is the restriction of `stmt_thm_alpha4_exact` to these ranks.
-/

namespace KDV.Exact3

/-- `M_{F,4}(7) = 10` from Theorem 1.2(1) at `t = 1`. -/
theorem mfm4_7 (hsyz : stmt_thm_syzygy) (F : Type) [Field F] : MFm F 4 7 = 3 * 7 / 2 := by
  apply le_antisymm
  · have h := (hsyz F).1 1 le_rfl
    norm_num at h ⊢
    exact h
  · exact Lower.mfm4_lb F 7

/-- **Theorem 1.1(2)** for `r ∈ {0, …, 8} ∪ {10, 12}`, from Theorem 1.1(1), Theorem 1.2 and `M_{F,4}(12) = 18`. -/
theorem thm_alpha4_exact_ne9_of (h4 : stmt_thm_alpha4) (hsyz : stmt_thm_syzygy)
    (h12 : Syz.stmt_thm_alpha4_exact_12) : stmt_thm_alpha4_exact_ne9 := by
  intro F _ r hr
  rcases hr with hr | hr | hr
  · by_cases h7 : r = 7
    · subst h7
      exact mfm4_7 hsyz F
    · exact Exact.thm_alpha4_exact_part h4 F r (by omega)
  · exact Exact.thm_alpha4_exact_part h4 F r (Or.inr (Or.inr hr))
  · subst hr
    rw [h12 F]

/-- The statement is Theorem 1.1(2) (`stmt_thm_alpha4_exact`) restricted to `r ≠ 9`. -/
theorem exact_ne9_of_exact (h : stmt_thm_alpha4_exact) : stmt_thm_alpha4_exact_ne9 := by
  intro F _ r hr
  exact h F r (by omega)

end KDV.Exact3
