import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# The integer linear-programming certificates

The rank bounds of Theorems 1.1(1), 1.3(2) and 1.4(1) are obtained by summing valid linear inequalities between
the integer invariants `N = ncrk − r`, `r`, `r_Q`, `r_R`, `d_Q`, `d_R`, … with explicit nonnegative integer
weights, so that every auxiliary invariant cancels. Here each such sum is checked by `linear_combination` with
exactly these weights; the variables range over `ℤ` and no sign conditions are needed for the sums themselves.

* `alpha4`: the 17 inequalities of Theorem 1.1(1) give `648 N ≤ 388 r`, hence `162 N ≤ 97 r`.
* `span4`: the 16 inequalities of Theorem 1.3(2) give `594 d^col(R) + 10692 N ≤ 6828 r`, hence
  `99 d^col(R) + 1782 N ≤ 1138 r` and `99 d^col(L) + 1782 N ≤ 1237 r`.
* `alpha5_half`, `alpha5_AA`, `alpha5_AB`, `alpha5_BB`: the cases of Theorem 1.4(1), each giving
  `3564 N ≤ 2821 r` (for `r ≥ 0`); `alpha5` combines the branches.
* `five_N_side`, `eight_fifths`: the end of Lemma 2.2(3), `10 N ≤ 6 r`.
* `M4_five_t`, `M5_small`, `alpha_rec`: the arithmetic consequences.
-/

namespace KDV.LP

/-! ### Theorem 1.1(1): `α_F(4) ≤ 259/162` -/

section Alpha4

variable {N r rQ rR rQQ r1Q sQ kQ dQ dR rR' rRR' r1R' sR' kR' z0Q z0R' : ℤ}

/-- **The certificate of Theorem 1.1(1)**: the 17 inequalities (i)–(xvii), with weights
`178, 19, 178, 35, 20, 5, 5, 210, 178, 19, 178, 35, 20, 13, 13, 13, 13`, sum to `648 N ≤ 388 r`. -/
theorem alpha4_sum
    (h1 : N - rQ - rQQ ≤ 0)
    (h2 : N - rQ - r1Q ≤ 0)
    (h3 : rQQ + r1Q - sQ ≤ 0)
    (h4 : kQ - r1Q ≤ 0)
    (h5 : 3 * N + dQ + 6 * rR + 5 * sQ - r1Q - 5 * kQ ≤ 6 * r)
    (h6 : 3 * N + dR + 6 * rR + 12 * rQ - 5 * dQ ≤ 7 * r)
    (h7 : 3 * N + dQ + 6 * rQ + 12 * rR - 5 * dR ≤ 7 * r)
    (h8 : rR' + kQ - rR ≤ 0)
    (h9 : N - kQ - rR' - rRR' ≤ 0)
    (h10 : N - kQ - rR' - r1R' ≤ 0)
    (h11 : rRR' + r1R' - sR' ≤ 0)
    (h12 : kR' - r1R' ≤ 0)
    (h13 : 3 * N + dR + 6 * rQ + 5 * sR' - r1R' - 5 * kR' ≤ 6 * r)
    (h14 : N - rQ - sQ + z0Q + kQ ≤ 0)
    (h15 : N - kQ - rR' - sR' + z0R' + kR' ≤ 0)
    (h16 : 3 * N + 3 * sQ + 4 * sR' + kQ + 3 * kR' - 3 * r1Q - 5 * r1R' - z0R' ≤ 3 * r)
    (h17 : 3 * N + 4 * sQ + 3 * sR' + 3 * kQ + kR' - 5 * r1Q - 3 * r1R' - z0Q ≤ 3 * r) :
    648 * N ≤ 388 * r := by
  linear_combination 178 * h1 + 19 * h2 + 178 * h3 + 35 * h4 + 20 * h5 + 5 * h6 + 5 * h7 + 210 * h8 +
    178 * h9 + 19 * h10 + 178 * h11 + 35 * h12 + 20 * h13 + 13 * h14 + 13 * h15 + 13 * h16 + 13 * h17

/-- **Theorem 1.1(1)**, the bound: under (i)–(xvii), `162 N ≤ 97 r`. -/
theorem alpha4
    (h1 : N - rQ - rQQ ≤ 0)
    (h2 : N - rQ - r1Q ≤ 0)
    (h3 : rQQ + r1Q - sQ ≤ 0)
    (h4 : kQ - r1Q ≤ 0)
    (h5 : 3 * N + dQ + 6 * rR + 5 * sQ - r1Q - 5 * kQ ≤ 6 * r)
    (h6 : 3 * N + dR + 6 * rR + 12 * rQ - 5 * dQ ≤ 7 * r)
    (h7 : 3 * N + dQ + 6 * rQ + 12 * rR - 5 * dR ≤ 7 * r)
    (h8 : rR' + kQ - rR ≤ 0)
    (h9 : N - kQ - rR' - rRR' ≤ 0)
    (h10 : N - kQ - rR' - r1R' ≤ 0)
    (h11 : rRR' + r1R' - sR' ≤ 0)
    (h12 : kR' - r1R' ≤ 0)
    (h13 : 3 * N + dR + 6 * rQ + 5 * sR' - r1R' - 5 * kR' ≤ 6 * r)
    (h14 : N - rQ - sQ + z0Q + kQ ≤ 0)
    (h15 : N - kQ - rR' - sR' + z0R' + kR' ≤ 0)
    (h16 : 3 * N + 3 * sQ + 4 * sR' + kQ + 3 * kR' - 3 * r1Q - 5 * r1R' - z0R' ≤ 3 * r)
    (h17 : 3 * N + 4 * sQ + 3 * sR' + 3 * kQ + kR' - 5 * r1Q - 3 * r1R' - z0Q ≤ 3 * r) :
    162 * N ≤ 97 * r := by
  have h := alpha4_sum h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  omega

end Alpha4

/-! ### Lemma 2.2(3): `ncrk ≤ (8/5) crk` -/

section EightFifths

variable {N r rQ rR rQQ : ℤ}

/-- `2N ≤ 3(r − r_R − r_{Q_Q})` plus `3 (N ≤ r_Q + r_{Q_Q})` gives `5N ≤ 3r + 3(r_Q − r_R)`. -/
theorem five_N_side (h1 : 2 * N ≤ 3 * (r - rR - rQQ)) (h2 : N ≤ rQ + rQQ) :
    5 * N ≤ 3 * r + 3 * (rQ - rR) := by
  linear_combination h1 + 3 * h2

/-- The two `5N`-side inequalities give `10 N ≤ 6 r`. -/
theorem eight_fifths (h1 : 5 * N ≤ 3 * r + 3 * (rQ - rR)) (h2 : 5 * N ≤ 3 * r + 3 * (rR - rQ)) :
    10 * N ≤ 6 * r := by
  linear_combination h1 + h2

end EightFifths

/-! ### Theorem 1.3(2): the column-span bound in dimension four -/

section Span4

variable {dcR dcol N r rQ rR rQQ r1Q sQ kQ dQ dR rR' rRR' r1R' sR' kR' z0R' : ℤ}

/-- The one-stage bound `d^col(R) ≤ k_Q + 3(2(r_R − k_Q) − (N − k_Q))` rearranges to inequality (i). -/
theorem span4_one_stage (h : dcR ≤ kQ + 3 * (2 * (rR - kQ) - (N - kQ))) :
    dcR - 6 * rR + 3 * N + 2 * kQ ≤ 0 := by
  linear_combination h

/-- **The certificate of Theorem 1.3(2)**: the 16 inequalities (i)–(xvi), with weights
`12, 582, 3342, 144, 3342, 2244, 552, 115, 23, 4206, 1386, 1386, 180, 358, 492, 134`, sum to
`594 d^col(R) + 10692 N ≤ 6828 r`. -/
theorem span4_sum
    (h1 : dcR - 6 * rR + 3 * N + 2 * kQ ≤ 0)
    (h2 : dcR - 4 * kQ - 4 * rR' - 2 * sR' + 3 * N ≤ 0)
    (h3 : N - rQ - rQQ ≤ 0)
    (h4 : N - rQ - r1Q ≤ 0)
    (h5 : rQQ + r1Q - sQ ≤ 0)
    (h6 : kQ - r1Q ≤ 0)
    (h7 : 3 * N + dQ + 6 * rR + 5 * sQ - r1Q - 5 * kQ ≤ 6 * r)
    (h8 : 3 * N + dR + 6 * rR + 12 * rQ - 5 * dQ ≤ 7 * r)
    (h9 : 3 * N + dQ + 6 * rQ + 12 * rR - 5 * dR ≤ 7 * r)
    (h10 : rR' + kQ - rR ≤ 0)
    (h11 : N - kQ - rR' - rRR' ≤ 0)
    (h12 : rRR' + r1R' - sR' ≤ 0)
    (h13 : kR' + sQ - rQ ≤ 0)
    (h14 : 3 * N + kQ + 6 * rQ + 7 * sR' - 2 * r1R' - 3 * kR' - z0R' ≤ 6 * r)
    (h15 : N - kQ - rR' - sR' + z0R' + kR' ≤ 0)
    (h16 : 3 * N + 3 * sQ + 4 * sR' + kQ + 3 * kR' - 3 * r1Q - 5 * r1R' - z0R' ≤ 3 * r) :
    594 * dcR + 10692 * N ≤ 6828 * r := by
  linear_combination 12 * h1 + 582 * h2 + 3342 * h3 + 144 * h4 + 3342 * h5 + 2244 * h6 + 552 * h7 +
    115 * h8 + 23 * h9 + 4206 * h10 + 1386 * h11 + 1386 * h12 + 180 * h13 + 358 * h14 + 492 * h15 +
    134 * h16

/-- **Theorem 1.3(2)**, the bound: under (i)–(xvi), `99 d^col(R) + 1782 N ≤ 1138 r`, and with
`d^col(L) = r + d^col(R)`, `99 d^col(L) + 1782 N ≤ 1237 r`. -/
theorem span4
    (h1 : dcR - 6 * rR + 3 * N + 2 * kQ ≤ 0)
    (h2 : dcR - 4 * kQ - 4 * rR' - 2 * sR' + 3 * N ≤ 0)
    (h3 : N - rQ - rQQ ≤ 0)
    (h4 : N - rQ - r1Q ≤ 0)
    (h5 : rQQ + r1Q - sQ ≤ 0)
    (h6 : kQ - r1Q ≤ 0)
    (h7 : 3 * N + dQ + 6 * rR + 5 * sQ - r1Q - 5 * kQ ≤ 6 * r)
    (h8 : 3 * N + dR + 6 * rR + 12 * rQ - 5 * dQ ≤ 7 * r)
    (h9 : 3 * N + dQ + 6 * rQ + 12 * rR - 5 * dR ≤ 7 * r)
    (h10 : rR' + kQ - rR ≤ 0)
    (h11 : N - kQ - rR' - rRR' ≤ 0)
    (h12 : rRR' + r1R' - sR' ≤ 0)
    (h13 : kR' + sQ - rQ ≤ 0)
    (h14 : 3 * N + kQ + 6 * rQ + 7 * sR' - 2 * r1R' - 3 * kR' - z0R' ≤ 6 * r)
    (h15 : N - kQ - rR' - sR' + z0R' + kR' ≤ 0)
    (h16 : 3 * N + 3 * sQ + 4 * sR' + kQ + 3 * kR' - 3 * r1Q - 5 * r1R' - z0R' ≤ 3 * r)
    (hcol : dcol = r + dcR) :
    99 * dcR + 1782 * N ≤ 1138 * r ∧ 99 * dcol + 1782 * N ≤ 1237 * r := by
  have h := span4_sum h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have h' : 99 * dcR + 1782 * N ≤ 1138 * r := by omega
  exact ⟨h', by linear_combination h' + 99 * hcol⟩

end Span4

/-! ### Theorem 1.4(1): `α_F(5) ≤ 6385/3564` -/

section Alpha5

variable {N NQ r rQ rR dQ dR cQ cR : ℤ}

/-- The case `N_Q ≤ r_Q/2`: `259 (2N ≤ 3 r_Q) + 3 (162 N ≤ 259 r_R) + 777 (r_Q + r_R ≤ r)` gives
`1004 N ≤ 777 r`, hence `3564 N ≤ 2821 r` for `r ≥ 0`. -/
theorem alpha5_half (hr : 0 ≤ r) (h1 : 2 * N ≤ 3 * rQ) (h2 : 162 * N ≤ 259 * rR) (hrr : rQ + rR ≤ r) :
    1004 * N ≤ 777 * r ∧ 3564 * N ≤ 2821 * r := by
  have h : 1004 * N ≤ 777 * r := by linear_combination 259 * h1 + 3 * h2 + 777 * hrr
  exact ⟨h, by omega⟩

/-- `(S_Q)` from Theorem 1.3(2) for `Q`: `99 d_Q + 1782 N_Q ≤ 1237 r_Q` and `N − r_Q ≤ N_Q`. -/
theorem alpha5_SQ (h1 : 99 * dQ + 1782 * NQ ≤ 1237 * rQ) (h2 : N - rQ ≤ NQ) :
    99 * dQ + 1782 * N ≤ 3019 * rQ := by
  linear_combination h1 + 1782 * h2

/-- `(M_{Q,A})` from `ncrk(𝓜_Q) ≤ (3/2) c_Q`, `N ≤ ncrk(𝓜_Q)` and `c_Q ≤ r − r_R − 2 r_Q + d_Q`. -/
theorem alpha5_MQA (h1 : 2 * N ≤ 3 * cQ) (h2 : cQ ≤ r - rR - 2 * rQ + dQ) :
    2 * N + 3 * rR + 6 * rQ - 3 * dQ ≤ 3 * r := by
  linear_combination h1 + 3 * h2

/-- `(M_{Q,B})` from Theorem 1.3(2) for `𝓜_Qᵀ` and `c_Q ≤ r − r_R − 2 r_Q + d_Q`. -/
theorem alpha5_MQB (h1 : 99 * (dR + dQ - r) + 1782 * (N - cQ) ≤ 1237 * cQ)
    (h2 : cQ ≤ r - rR - 2 * rQ + dQ) :
    1782 * N + 99 * dR - 2920 * dQ + 3019 * rR + 6038 * rQ ≤ 3118 * r := by
  linear_combination h1 + 3019 * h2

/-- **Branch `(A_Q, A_R)`**: `33 (M_{Q,A} + M_{R,A}) + (S_Q + S_R) + 2722 (r_Q + r_R ≤ r)` gives
`3696 N ≤ 2920 r`, i.e. `462 N ≤ 365 r`, hence `3564 N ≤ 2821 r` for `r ≥ 0`. -/
theorem alpha5_AA (hr : 0 ≤ r)
    (hSQ : 99 * dQ + 1782 * N ≤ 3019 * rQ) (hSR : 99 * dR + 1782 * N ≤ 3019 * rR)
    (hQA : 2 * N + 3 * rR + 6 * rQ - 3 * dQ ≤ 3 * r) (hRA : 2 * N + 3 * rQ + 6 * rR - 3 * dR ≤ 3 * r)
    (hrr : rQ + rR ≤ r) :
    3696 * N ≤ 2920 * r ∧ 462 * N ≤ 365 * r ∧ 3564 * N ≤ 2821 * r := by
  have h : 3696 * N ≤ 2920 * r := by
    linear_combination 33 * hQA + 33 * hRA + hSQ + hSR + 2722 * hrr
  have h' : 462 * N ≤ 365 * r := by omega
  exact ⟨h, h', by omega⟩

/-- **Branch `(A_Q, B_R)`**: `99627 M_{Q,A} + 99 M_{R,B} + 2920 (S_Q + S_R) + 7918837 (r_Q + r_R ≤ r)` gives
`10782552 N ≤ 8526400 r`, i.e. `1347819 N ≤ 1065800 r`, hence `3564 N ≤ 2821 r` for `r ≥ 0`. -/
theorem alpha5_AB (hr : 0 ≤ r)
    (hSQ : 99 * dQ + 1782 * N ≤ 3019 * rQ) (hSR : 99 * dR + 1782 * N ≤ 3019 * rR)
    (hQA : 2 * N + 3 * rR + 6 * rQ - 3 * dQ ≤ 3 * r)
    (hRB : 1782 * N + 99 * dQ - 2920 * dR + 3019 * rQ + 6038 * rR ≤ 3118 * r)
    (hrr : rQ + rR ≤ r) :
    10782552 * N ≤ 8526400 * r ∧ 1347819 * N ≤ 1065800 * r ∧ 3564 * N ≤ 2821 * r := by
  have h : 10782552 * N ≤ 8526400 * r := by
    linear_combination 99627 * hQA + 99 * hRB + 2920 * hSQ + 2920 * hSR + 7918837 * hrr
  have h' : 1347819 * N ≤ 1065800 * r := by omega
  exact ⟨h, h', by omega⟩

/-- **Branch `(B_Q, A_R)`**, the mirror of `(A_Q, B_R)`. -/
theorem alpha5_BA (hr : 0 ≤ r)
    (hSQ : 99 * dQ + 1782 * N ≤ 3019 * rQ) (hSR : 99 * dR + 1782 * N ≤ 3019 * rR)
    (hQB : 1782 * N + 99 * dR - 2920 * dQ + 3019 * rR + 6038 * rQ ≤ 3118 * r)
    (hRA : 2 * N + 3 * rQ + 6 * rR - 3 * dR ≤ 3 * r)
    (hrr : rQ + rR ≤ r) :
    10782552 * N ≤ 8526400 * r ∧ 1347819 * N ≤ 1065800 * r ∧ 3564 * N ≤ 2821 * r := by
  have h : 10782552 * N ≤ 8526400 * r := by
    linear_combination 99627 * hRA + 99 * hQB + 2920 * hSQ + 2920 * hSR + 7918837 * hrr
  have h' : 1347819 * N ≤ 1065800 * r := by omega
  exact ⟨h, h', by omega⟩

/-- **Branch `(B_Q, B_R)`**: `99 (M_{Q,B} + M_{R,B}) + 2821 (S_Q + S_R) + 7619956 (r_Q + r_R ≤ r)` gives
`10406880 N ≤ 8237320 r`, i.e. `3564 N ≤ 2821 r`. -/
theorem alpha5_BB
    (hSQ : 99 * dQ + 1782 * N ≤ 3019 * rQ) (hSR : 99 * dR + 1782 * N ≤ 3019 * rR)
    (hQB : 1782 * N + 99 * dR - 2920 * dQ + 3019 * rR + 6038 * rQ ≤ 3118 * r)
    (hRB : 1782 * N + 99 * dQ - 2920 * dR + 3019 * rQ + 6038 * rR ≤ 3118 * r)
    (hrr : rQ + rR ≤ r) :
    10406880 * N ≤ 8237320 * r ∧ 3564 * N ≤ 2821 * r := by
  have h : 10406880 * N ≤ 8237320 * r := by
    linear_combination 99 * hQB + 99 * hRB + 2821 * hSQ + 2821 * hSR + 7619956 * hrr
  exact ⟨h, by omega⟩

/-- **Theorem 1.4(1)**, the branch analysis: given `(S_Q)`, `(S_R)`, `r_Q + r_R ≤ r`, and one of the branches
`A`/`B` on each side, `3564 N ≤ 2821 r` (for `r ≥ 0`). -/
theorem alpha5 (hr : 0 ≤ r)
    (hSQ : 99 * dQ + 1782 * N ≤ 3019 * rQ) (hSR : 99 * dR + 1782 * N ≤ 3019 * rR)
    (hQ : 2 * N + 3 * rR + 6 * rQ - 3 * dQ ≤ 3 * r ∨
      1782 * N + 99 * dR - 2920 * dQ + 3019 * rR + 6038 * rQ ≤ 3118 * r)
    (hR : 2 * N + 3 * rQ + 6 * rR - 3 * dR ≤ 3 * r ∨
      1782 * N + 99 * dQ - 2920 * dR + 3019 * rQ + 6038 * rR ≤ 3118 * r)
    (hrr : rQ + rR ≤ r) :
    3564 * N ≤ 2821 * r := by
  rcases hQ with hQ | hQ <;> rcases hR with hR | hR
  · exact (alpha5_AA hr hSQ hSR hQ hR hrr).2.2
  · exact (alpha5_AB hr hSQ hSR hQ hR hrr).2.2
  · exact (alpha5_BA hr hSQ hSR hQ hR hrr).2.2
  · exact (alpha5_BB hSQ hSR hQ hR hrr).2

end Alpha5

/-! ### Arithmetic consequences -/

/-- `162 N ≤ 97 r` with `r = 5t`, `t ≥ 1` gives `r + N ≤ 8t − 1`. -/
theorem M4_five_t {N r t : ℤ} (h : 162 * N ≤ 97 * r) (hr : r = 5 * t) (ht : 1 ≤ t) :
    r + N ≤ 8 * t - 1 := by
  omega

/-- `3564 N ≤ 2821 r` at `r = 15, 20, 25, 30` gives `r + N ≤ 26, 35, 44, 53`. -/
theorem M5_small {N r : ℤ} (h : 3564 * N ≤ 2821 * r) :
    (r = 15 → r + N ≤ 26) ∧ (r = 20 → r + N ≤ 35) ∧ (r = 25 → r + N ≤ 44) ∧ (r = 30 → r + N ≤ 53) := by
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_⟩ <;> omega

/-- The numerical comparisons used in the text. -/
theorem numerics :
    (259 * 5 < 8 * 162 ∧ 259 * 5 = 8 * 162 - 1) ∧ 1782 * 97 = 1067 * 162 ∧ 1237 - 1067 = 170 ∧
      ((2 : ℚ) / 3 + 162 / 259 = 1004 / 777) ∧ (777 * 3564 = 2769228 ∧ 2769228 < 2832284 ∧
        1004 * 2821 = 2832284) ∧ ((827 : ℚ) / 462 < 6385 / 3564) ∧ ((2413619 : ℚ) / 1347819 < 6385 / 3564) ∧
      ((6385 : ℚ) / 3564 = 2 - 743 / 3564) ∧ 6385 * 15 / 3564 = 26 ∧ 6385 * 20 / 3564 = 35 ∧
      6385 * 25 / 3564 = 44 ∧ 6385 * 30 / 3564 = 53 := by
  norm_num

/-- **The recursion for `α(m)`**: if `a_5 ≤ 6385/3564` and `a_m ≤ 1 + a_{m−1}/2` for `m ≥ 6`, then
`a_m ≤ 2 − 743/(3564 · 2^{m−5})` for `m ≥ 5`. -/
theorem alpha_rec (a : ℕ → ℝ) (h5 : a 5 ≤ 6385 / 3564) (hrec : ∀ m, 6 ≤ m → a m ≤ 1 + a (m - 1) / 2) :
    ∀ m, 5 ≤ m → a m ≤ 2 - 743 / (3564 * 2 ^ (m - 5)) := by
  have key : ∀ k : ℕ, a (k + 5) ≤ 2 - 743 / (3564 * 2 ^ k) := by
    intro k
    induction k with
    | zero =>
      have e : (2 : ℝ) - 743 / (3564 * 2 ^ 0) = 6385 / 3564 := by norm_num
      rw [e]
      exact h5
    | succ k ih =>
      have h := hrec (k + 1 + 5) (by omega)
      have e : k + 1 + 5 - 1 = k + 5 := by omega
      rw [e] at h
      have e2 : (1 : ℝ) + (2 - 743 / (3564 * 2 ^ k)) / 2 = 2 - 743 / (3564 * 2 ^ (k + 1)) := by
        rw [pow_succ]
        ring
      linarith
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  rw [Nat.add_sub_cancel]
  exact key k

end KDV.LP
