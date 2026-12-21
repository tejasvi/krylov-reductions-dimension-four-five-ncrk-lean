import KDV.Spec8

/-!
# The remark after Theorem 1.3(2): `d_col(L), d_row(L) ≤ (170/99) r` at `N = (97/162) r`

`N = (97/162) r > r/2` (as `r ≥ 1`), so Theorem 1.3(2) applies, and `1782 N = 1782 · 97 r / 162 = 1067 r` gives
`99 d_col(L) ≤ 1237 r − 1067 r = 170 r`; the same for `d_row(L)`.
-/

namespace KDV.Remark13

/-- The arithmetic of the remark: `1782 · 97 = 1067 · 162` and `1237 − 1067 = 170`. -/
theorem remark_identity : (1782 : ℕ) * 97 = 1067 * 162 ∧ (1237 : ℕ) - 1067 = 170 := by norm_num

/-- **The remark after Theorem 1.3(2)**, from Theorem 1.3(2). -/
theorem thm_4d_span2_remark_of (h : stmt_thm_4d_span2) : stmt_thm_4d_span2_remark := by
  intro K _ _ c b L hdim hr
  dsimp only
  intro hN
  obtain ⟨h1, h2⟩ := h K c b L hdim hr (by omega)
  exact ⟨by omega, by omega⟩

end KDV.Remark13
