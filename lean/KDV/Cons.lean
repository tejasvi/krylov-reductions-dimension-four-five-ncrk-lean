import KDV.Spec
import MLNC.Spec8

/-!
# Consequences of Theorems 1.1(1) and 1.4(1); boundedness of `α_F(m)` and `M_{F,m}(r)`

* `alpha4_ub`, `MF4_5t`: `α_F(4) ≤ 259/162` and `M_{F,4}(5t) ≤ 8t − 1` from Theorem 1.1(1).
* `alpha5_ub`, `MF5_vals`: `α_F(5) ≤ 6385/3564` and Theorem 1.4(2) from Theorem 1.4(1).
* `alpha_bdd`, `MFm_bdd`: `α_F(m) ≤ 2` and `M_{F,m}(r) ≤ 2r` (from `ncrk(L) ≤ 2r − s_2(r)`).
* `alpha4_lb`: `3/2 ≤ α_F(4)` (from the exactness part of [Tom26c, Theorem 1.4(2)]).
-/

namespace KDV.Cons

open MLNC

theorem alpha4_ub (h : stmt_thm_alpha4) (F : Type) [Field F] : alphaF F 4 ≤ 259 / 162 := by
  apply Real.sSup_le _ (by norm_num)
  rintro x ⟨n, c, b, M, hn, hpos, rfl⟩
  have h1 := (h F n c b M hn).2
  have hpos' : (0 : ℝ) < commRank M := by exact_mod_cast hpos
  rw [div_le_iff₀ hpos']
  have : (162 : ℝ) * ncrkL M ≤ 259 * commRank M := by exact_mod_cast h1
  linarith

theorem MF4_5t (h : stmt_thm_alpha4) (F : Type) [Field F] (t : ℕ) (ht : 1 ≤ t) : MFm F 4 (5 * t) ≤ 8 * t - 1 := by
  apply csSup_le'
  rintro s ⟨n, c, b, M, hn, hr, rfl⟩
  have h1 := (h F n c b M hn).2
  rw [hr] at h1
  omega

theorem alpha5_ub (h : stmt_thm_alpha5) (F : Type) [Field F] : alphaF F 5 ≤ 6385 / 3564 := by
  apply Real.sSup_le _ (by norm_num)
  rintro x ⟨n, c, b, M, hn, hpos, rfl⟩
  have h1 := (h F n c b M hn).2
  have hpos' : (0 : ℝ) < commRank M := by exact_mod_cast hpos
  rw [div_le_iff₀ hpos']
  have : (3564 : ℝ) * ncrkL M ≤ 6385 * commRank M := by exact_mod_cast h1
  linarith

theorem MF5_le (h : stmt_thm_alpha5) (F : Type) [Field F] (r k : ℕ) (hk : 3564 * (k + 1) > 6385 * r) :
    MFm F 5 r ≤ k := by
  apply csSup_le'
  rintro s ⟨n, c, b, M, hn, hr, rfl⟩
  have h1 := (h F n c b M hn).2
  rw [hr] at h1
  omega

/-- Theorem 1.4(2) follows from Theorem 1.4(1). -/
theorem MF5_vals (h : stmt_thm_alpha5) (F : Type) [Field F] :
    MFm F 5 15 ≤ 26 ∧ MFm F 5 20 ≤ 35 ∧ MFm F 5 25 ≤ 44 ∧ MFm F 5 30 ≤ 53 :=
  ⟨MF5_le h F 15 26 (by norm_num), MF5_le h F 20 35 (by norm_num), MF5_le h F 25 44 (by norm_num),
    MF5_le h F 30 53 (by norm_num)⟩

theorem alpha_bdd (hpop : stmt_ncrk_popcount) (F : Type) [Field F] (m : ℕ) :
    ∀ x ∈ {x | ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
      n 0 ≤ m ∧ 0 < commRank M ∧ x = (ncrkL M : ℝ) / commRank M}, x ≤ 2 := by
  rintro x ⟨n, c, b, M, hn, hpos, rfl⟩
  have h1 := hpop F n c b M
  have h2 : ncrkL M ≤ 2 * commRank M := h1.trans (Nat.sub_le _ _)
  have hpos' : (0 : ℝ) < commRank M := by exact_mod_cast hpos
  rw [div_le_iff₀ hpos']
  have : (ncrkL M : ℝ) ≤ 2 * commRank M := by exact_mod_cast h2
  linarith

theorem MFm_bdd (hpop : stmt_ncrk_popcount) (F : Type) [Field F] (m r : ℕ) :
    ∀ s ∈ {s | ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
      n 0 ≤ m ∧ commRank M = r ∧ s = ncrkL M}, s ≤ 2 * r := by
  rintro s ⟨n, c, b, M, hn, hr, rfl⟩
  have h1 := hpop F n c b M
  rw [hr] at h1
  exact h1.trans (Nat.sub_le _ _)

/-- `3/2 ≤ α_F(4)`, from the `M_{F,3}` exactness of [Tom26c, Theorem 1.4(2)] at `r = 2` and boundedness. -/
theorem alpha4_lb (hd3 : stmt_thm_dim3_exact) (hpop : stmt_ncrk_popcount) (F : Type) [Field F] :
    3 / 2 ≤ alphaF F 4 := by
  obtain ⟨n, c, b, M, hn, hr, hv⟩ := hd3 F 2
  have hmem : (3 / 2 : ℝ) ∈ {x | ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
      n 0 ≤ 4 ∧ 0 < commRank M ∧ x = (ncrkL M : ℝ) / commRank M} := by
    refine ⟨n, c, b, M, by omega, by rw [hr]; norm_num, ?_⟩
    have hv' : ncrkL M = 3 := hv.trans (by norm_num)
    rw [hv', hr]
    norm_num
  exact le_csSup ⟨2, by intro x hx; exact alpha_bdd hpop F 4 x hx⟩ hmem

end KDV.Cons
