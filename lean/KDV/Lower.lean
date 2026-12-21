import KDV.Cons
import MLNC.Main

/-!
# Lower bounds for `M_{F,m}(r)` and `α_F(m)`

* `mfm_lb`, `mfm4_lb`: `⌊3r/2⌋ ≤ M_{F,m}(r)` for `m ≥ 3`, from the spaces of dimension `≤ 3` with `crk = r` and
  `ncrk = ⌊3r/2⌋` ([Tom26c, Theorem 1.4(2)], `MLNC.thm_dim3_exact`).
* `alpha_lb`, `alpha5_lb`: `2 − 1/⌈m/2⌉ ≤ α_F(m)` for `m ≥ 5` (`⌈m/2⌉ = (m + 1)/2`), from the exterior matrices
  `X(p, 2p + 1)` with `p = ⌈m/2⌉ − 1`: a space of dimension `2p + 1 ≤ m` with `crk = C(2p, p)` and
  `ncrk = PR = C(2p + 1, p)` (`MLNC.thm_tight_ranks` with `d = 1` and `MLNC.lem_field_invariance`), of ratio
  `(2p + 1)/(p + 1)`.
-/

namespace KDV.Lower

open MLNC

/-- `⌊3r/2⌋ ≤ M_{F,m}(r)` for `m ≥ 3`. -/
theorem mfm_lb (F : Type) [Field F] (m : ℕ) (hm : 3 ≤ m) (r : ℕ) : 3 * r / 2 ≤ MFm F m r := by
  obtain ⟨n, c, b, M, hn, hr, hv⟩ := thm_dim3_exact F r
  have hmem : 3 * r / 2 ∈ {s | ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
      n 0 ≤ m ∧ commRank M = r ∧ s = ncrkL M} := ⟨n, c, b, M, by omega, hr, hv.symm⟩
  exact le_csSup ⟨2 * r, by intro s hs; exact Cons.MFm_bdd ncrk_popcount F m r s hs⟩ hmem

/-- `⌊3r/2⌋ ≤ M_{F,4}(r)`. -/
theorem mfm4_lb (F : Type) [Field F] (r : ℕ) : 3 * r / 2 ≤ MFm F 4 r :=
  mfm_lb F 4 (by norm_num) r

/-- `C(2p + 1, p) (p + 1) = C(2p, p) (2p + 1)`. -/
theorem choose_identity (p : ℕ) : Nat.choose (2 * p + 1) p * (p + 1) = Nat.choose (2 * p) p * (2 * p + 1) := by
  have h := Nat.choose_mul_succ_eq (2 * p) p
  have h2 : 2 * p + 1 - p = p + 1 := by omega
  rw [h2] at h
  exact h.symm

/-- `2 − 1/⌈m/2⌉ ≤ α_F(m)` for `m ≥ 5`. -/
theorem alpha_lb (F : Type) [Field F] (m : ℕ) (hm : 5 ≤ m) :
    2 - 1 / (((m + 1) / 2 : ℕ) : ℝ) ≤ alphaF F m := by
  obtain ⟨p, hq⟩ : ∃ p, (m + 1) / 2 = p + 1 := ⟨(m + 1) / 2 - 1, by omega⟩
  have hp : 1 ≤ p := by omega
  have hdim : 2 * p + 1 ≤ m := by omega
  obtain ⟨-, hCR, hPR⟩ := thm_tight_ranks F p 1 hp le_rfl
  let eR := Fintype.equivFin (Fin 1 → {T : Finset (Fin (2 * p + 1)) // T.card = p + 1})
  let eC := Fintype.equivFin (Fin 1 → {S : Finset (Fin (2 * p + 1)) // S.card = p})
  let M' := Sup.reidx (kronX F p 1) eR eC
  have hCR' : commRank M' = Nat.choose (2 * p) p := by
    rw [Sup.commRank_reidx, hCR, pow_one]
  have hfi : partitionRank M' = ncrkOver F (Set.range (coeffMats M')) ∧
      ncrkOver F (Set.range (coeffMats M')) = ncrkL M' :=
    lem_field_invariance F _ _ _ M'
  have hNC : ncrkL M' = Nat.choose (2 * p + 1) p := by
    rw [← hfi.2, ← hfi.1, Sup.partitionRank_reidx, hPR, pow_one]
  have hC0 : 0 < Nat.choose (2 * p) p := Nat.choose_pos (by omega)
  have hmem : ((ncrkL M' : ℝ) / commRank M') ∈ {x | ∃ (n : Fin 1 → ℕ) (c b : ℕ)
      (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ m ∧ 0 < commRank M ∧ x = (ncrkL M : ℝ) / commRank M} :=
    ⟨fun _ => 2 * p + 1, _, _, M', hdim, by rw [hCR']; exact hC0, rfl⟩
  have hle : ((ncrkL M' : ℝ) / commRank M') ≤ alphaF F m :=
    le_csSup ⟨2, by intro x hx; exact Cons.alpha_bdd ncrk_popcount F m x hx⟩ hmem
  refine le_trans ?_ hle
  rw [hNC, hCR', hq, Nat.cast_add, Nat.cast_one]
  have key : (Nat.choose (2 * p + 1) p : ℝ) * ((p : ℝ) + 1) = (Nat.choose (2 * p) p : ℝ) * (2 * (p : ℝ) + 1) := by
    exact_mod_cast choose_identity p
  have hC0' : (0 : ℝ) < Nat.choose (2 * p) p := by exact_mod_cast hC0
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have h1 : (Nat.choose (2 * p + 1) p : ℝ) / (Nat.choose (2 * p) p : ℝ) = (2 * (p : ℝ) + 1) / ((p : ℝ) + 1) := by
    rw [div_eq_div_iff hC0'.ne' hp1.ne']
    linear_combination key
  have h2 : (2 * (p : ℝ) + 1) / ((p : ℝ) + 1) = 2 - 1 / ((p : ℝ) + 1) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp1.ne']
    ring
  rw [h1, h2]

/-- `5/3 ≤ α_F(5)`. -/
theorem alpha5_lb (F : Type) [Field F] : 5 / 3 ≤ alphaF F 5 := by
  have h := alpha_lb F 5 le_rfl
  have e : (2 : ℝ) - 1 / (((5 + 1) / 2 : ℕ) : ℝ) = 5 / 3 := by norm_num
  rw [e] at h
  exact h

end KDV.Lower
