import KDV.Lower

/-!
# Theorem 1.1(2) at `r ≤ 6`, `r = 8`, `r = 10`

At these ranks `⌊259 r / 162⌋ = ⌊3r/2⌋`, so the upper bound `162 ncrk(L) ≤ 259 crk(L)` of Theorem 1.1(1) and the lower
bound `⌊3r/2⌋ ≤ M_{F,4}(r)` (`Lower.mfm4_lb`) give `M_{F,4}(r) = ⌊3r/2⌋`.
-/

namespace KDV.Exact

open MLNC

/-- **Theorem 1.1(2)** for `r ∈ {0, …, 6} ∪ {8, 10}`, from Theorem 1.1(1): `M_{F,4}(r) = ⌊3r/2⌋`. -/
theorem thm_alpha4_exact_part (h : stmt_thm_alpha4) (F : Type) [Field F] (r : ℕ) (hr : r ≤ 6 ∨ r = 8 ∨ r = 10) :
    MFm F 4 r = 3 * r / 2 := by
  apply le_antisymm
  · apply csSup_le'
    rintro s ⟨n, c, b, M, hn, hcr, rfl⟩
    have h1 := (h F n c b M hn).2
    rw [hcr] at h1
    rcases hr with hr | hr | hr
    · interval_cases r <;> omega
    · subst hr
      omega
    · subst hr
      omega
  · exact Lower.mfm4_lb F r

end KDV.Exact
