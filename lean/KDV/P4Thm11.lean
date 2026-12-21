import KDV.SpecP4
import KDV.Spec9
import KDV.Main

/-!
# [Tom26d, Theorem 1.1] from the results of this paper

* (1): `259/162 < 160/97` (`259 · 97 = 25123 < 25920 = 160 · 162`), so Theorem 1.1(1) gives the bound
  `ncrk ≤ (160/97) crk` and `α_F(4) ≤ 160/97 = 2 − 34/97`; for `m ≥ 5`, Theorem 1.4 gives
  `α_F(m) ≤ 2 − 743/(3564 · 2^{m−5}) ≤ 2 − 34/(97 · 2^{m−4})` (`17 · 3564 ≤ 743 · 97`). The lower bounds are
  `3/2 ≤ α_F(4)` (`m = 4`, where `2 − 1/⌈4/2⌉ = 3/2`) and `2 − 1/⌈m/2⌉ ≤ α_F(m)` for `m ≥ 5`.
* (2): `M_{F,4}(r) = ⌊3r/2⌋` for `r ≤ 8` and `M_{F,4}(12) = 18` are Theorem 1.1(2) (away from `r = 9`);
  `M_{F,4}(11) ≤ ⌊259 · 11/162⌋ = 17` is Theorem 1.1(1).
-/

namespace KDV.P4Thm11

open MLNC

/-- `M_{F,4}(11) ≤ 17` from `162 ncrk ≤ 259 crk`. -/
theorem mfm4_11 (h4 : stmt_thm_alpha4) (F : Type) [Field F] : MFm F 4 11 ≤ 17 := by
  apply csSup_le'
  rintro s ⟨n, c, b, M, hn, hr, rfl⟩
  have h1 := (h4 F n c b M hn).2
  rw [hr] at h1
  omega

/-- `2 − 743/(3564 · 2^{m−5}) ≤ 2 − 34/(97 · 2^{m−4})` for `m ≥ 5`. -/
theorem rec_le (m : ℕ) (hm : 5 ≤ m) :
    (2 : ℝ) - 743 / (3564 * 2 ^ (m - 5)) ≤ 2 - 34 / (97 * 2 ^ (m - 4)) := by
  have hp : (0 : ℝ) < 2 ^ (m - 5) := by positivity
  have h2 : (2 : ℝ) ^ (m - 4) = 2 * 2 ^ (m - 5) := by
    rw [show m - 4 = (m - 5) + 1 by omega, pow_succ]
    ring
  rw [h2]
  have key : (34 : ℝ) / (97 * (2 * 2 ^ (m - 5))) ≤ 743 / (3564 * 2 ^ (m - 5)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- **[Tom26d, Theorem 1.1(1)]** from Theorem 1.1(1) and the consequences of Theorem 1.4. -/
theorem p4_thm11_1_of (h4 : stmt_thm_alpha4) (h5c : stmt_thm_alpha5_cons) : stmt_p4_thm11_1 := by
  intro F _
  have hlb4 : 3 / 2 ≤ alphaF F 4 := Cons.alpha4_lb MLNC.thm_dim3_exact MLNC.ncrk_popcount F
  have hub4 : alphaF F 4 ≤ 160 / 97 := (Cons.alpha4_ub h4 F).trans (by norm_num)
  refine ⟨fun n c b M hn => ⟨(h4 F n c b M hn).1, ?_⟩, hlb4, hub4, fun m hm => ?_⟩
  · have h1 := (h4 F n c b M hn).2
    omega
  rcases Nat.eq_or_lt_of_le hm with rfl | hm5
  · refine ⟨?_, ?_⟩
    · norm_num
      linarith
    · norm_num
      linarith
  · obtain ⟨hl, hu⟩ := (h5c F).2.2.1 m hm5
    exact ⟨hl, hu.trans (rec_le m hm5)⟩

/-- **[Tom26d, Theorem 1.1(2)]** from Theorem 1.1(1) and Theorem 1.1(2) away from `r = 9`. -/
theorem p4_thm11_2_of (h4 : stmt_thm_alpha4) (hex : stmt_thm_alpha4_exact_ne9) : stmt_p4_thm11_2 := by
  intro F _
  refine ⟨fun r hr => hex F r (Or.inl hr), mfm4_11 h4 F, ?_⟩
  have h := hex F 12 (Or.inr (Or.inr rfl))
  omega

end KDV.P4Thm11
