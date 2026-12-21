import KDV.SpecP3
import KDV.Main
import KDV.Thm11
import KDV.KrylovParams
import KDV.Span3
import KDV.Dim2
import KDV.Dim3

/-!
# [Tom26c, Theorem 1.4] from the Kronecker canonical form (`H_KCF`), via the results of the paper

* (1), (2): over `F̄` (`Rec.ncrkL_bc`, `Rec.commRank_bc`, `Rec.ncrk_span`), `crk` is the maximal rank on the span
  of the coefficient matrices (`sSup_rank_span`), so `H_dim2` (`Dim2.h_dim2_of_kcf`) and `stmt_dim3_ub`
  (`dim3_ub_of`) give `ncrk = crk` in dimension `≤ 2` and `2 ncrk ≤ 3 crk` in dimension `≤ 3`; `α_F(1) = α_F(2) = 1`
  (witness: the `1 × 1` matrix `(x)`) and `α_F(3) = 3/2` (witness: `MLNC.thm_dim3_exact` at `r = 2`).
* (3): `Span3.h_span3_of_kcf`.
* (4): Theorems 1.1(1) and 1.4 of the paper (`Thm11.thm_alpha4_of`, `Alpha5.thm_alpha5_of`):
  `α_F(4) ≤ 259/162 < 5/3`; `α_F(m) ≤ 2 − 743/(3564 · 2^{m−5}) ≤ 2 − 1/(3 · 2^{m−4})` for `m ≥ 5`
  (`Rec.alpha_upper_of`, as `743 · 6 ≥ 3564`); the lower bounds `Cons.alpha4_lb`, `Lower.alpha_lb`;
  `162 ncrk ≤ 259 · 6` gives `ncrk ≤ 9` at `crk = 6`, attained by `MLNC.thm_dim3_exact` at `r = 6`; `X(2, 5)` has
  `crk = 6`, `ncrk = 10` (`MLNC.thm_tight_ranks`).
-/

namespace KDV.P3

open MLNC Matrix Module

/-- Theorem 1.1(1) of the paper from `H_KCF`. -/
theorem p3_alpha4 (hK : H_KCF) : stmt_thm_alpha4 :=
  Thm11.thm_alpha4_of (krylov_params_of (Dim2.h_dim2_of_kcf hK) (Span3.h_span3_of_kcf hK) hK)

/-- Theorem 1.4(1) of the paper from `H_KCF`. -/
theorem p3_alpha5 (hK : H_KCF) : stmt_thm_alpha5 :=
  Alpha5.thm_alpha5_of (p3_alpha4 hK)
    (Thm11.thm_4d_span2_of (krylov_params_of (Dim2.h_dim2_of_kcf hK) (Span3.h_span3_of_kcf hK) hK))

/-- Over an infinite field, `crk(M)` is the maximal rank on the span of the coefficient matrices. -/
theorem sSup_rank_span {K : Type} [Field K] [Infinite K] {n : Fin 1 → ℕ} {c b : ℕ}
    (M : MdMatrix K n (Fin c) (Fin b)) :
    sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) ''
      ((Submodule.span K (Set.range (coeffMats M)) : Submodule K _) : Set (Matrix (Fin c) (Fin b) K))) =
      commRank M := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, 0, Submodule.zero_mem _, Matrix.rank_zero⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact Rec.rank_le_commRank M hB
  · obtain ⟨p, hp⟩ := PrUb.exists_point M (Or.inl inferInstance)
    rw [← hp]
    exact le_csSup ⟨b, by rintro _ ⟨X, -, rfl⟩; simpa using X.rank_le_card_width⟩
      ⟨evalAt M p, (Rec.mem_span_coeffMats M _).mpr ⟨p, rfl⟩, rfl⟩

/-- The `1 × 1` linear matrix `(x)`. -/
noncomputable def one₁ (F : Type) [Field F] : MdMatrix F (fun _ : Fin 1 => 1) (Fin 1) (Fin 1) :=
  Rec.mk fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) F)

theorem commRank_one₁ (F : Type) [Field F] : commRank (one₁ F) = 1 := by
  apply le_antisymm
  · show (generic (one₁ F)).rank ≤ 1
    have := (generic (one₁ F)).rank_le_card_width
    simpa using this
  · have h := Rec.rank_le_commRank (one₁ F) (B := (1 : Matrix (Fin 1) (Fin 1) F))
      (Submodule.subset_span ⟨0, rfl⟩)
    rw [Matrix.rank_one, Fintype.card_fin] at h
    exact h

/-- **[Tom26c, Theorem 1.4(1)]** from `H_KCF`. -/
theorem p3_dim2 (hK : H_KCF) : stmt_p3_dim2 := by
  intro F _
  have key : ∀ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ 2 →
      ncrkL M = commRank M := by
    intro n c b M hn
    rw [← Rec.ncrkL_bc M, ← Rec.commRank_bc (AlgebraicClosure F) M, Rec.ncrkL_eq, ← Rec.ncrk_span,
      ← sSup_rank_span]
    exact Dim2.h_dim2_of_kcf hK (AlgebraicClosure F) c b _
      ((finrank_range_le_card (R := AlgebraicClosure F) _).trans (by rw [Fintype.card_fin]; exact hn))
  have halpha : ∀ m : ℕ, 1 ≤ m → m ≤ 2 → alphaF F m = 1 := by
    intro m hm1 hm2
    apply le_antisymm
    · apply Real.sSup_le _ (by norm_num)
      rintro x ⟨n, c, b, M, hn, hpos, rfl⟩
      rw [key n c b M (by omega)]
      have hpos' : (commRank M : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [div_self hpos']
    · have h := Rec.le_alpha (one₁ F) (show (fun _ : Fin 1 => 1) 0 ≤ m from hm1)
        (by rw [commRank_one₁]; norm_num)
      rw [key _ _ _ (one₁ F) (by norm_num), commRank_one₁] at h
      simpa using h
  exact ⟨fun n c b M hn => ⟨(Rec.ncrkL_eq M).symm, key n c b M hn⟩, halpha 1 le_rfl (by norm_num),
    halpha 2 (by norm_num) le_rfl⟩

/-- **[Tom26c, Theorem 1.4(2)]**, upper bound and `α_F(3) = 3/2`, from `H_KCF`. -/
theorem p3_dim3 (hK : H_KCF) : stmt_p3_dim3 := by
  intro F _
  have key : ∀ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)), n 0 ≤ 3 →
      2 * ncrkL M ≤ 3 * commRank M := by
    intro n c b M hn
    rw [← Rec.ncrkL_bc M, ← Rec.commRank_bc (AlgebraicClosure F) M, Rec.ncrkL_eq, ← Rec.ncrk_span,
      ← sSup_rank_span]
    exact dim3_ub_of (Dim2.h_dim2_of_kcf hK) (AlgebraicClosure F) c b _
      ((finrank_range_le_card (R := AlgebraicClosure F) _).trans (by rw [Fintype.card_fin]; exact hn))
  refine ⟨fun n c b M hn => ⟨(Rec.ncrkL_eq M).symm, by have := key n c b M hn; omega⟩, le_antisymm ?_ ?_⟩
  · apply Real.sSup_le _ (by norm_num)
    rintro x ⟨n, c, b, M, hn, hpos, rfl⟩
    have h1 := key n c b M hn
    have hpos' : (0 : ℝ) < commRank M := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    have : (2 : ℝ) * ncrkL M ≤ 3 * commRank M := by exact_mod_cast h1
    linarith
  · obtain ⟨n, c, b, M, hn, hr, hv⟩ := MLNC.thm_dim3_exact F 2
    have h := Rec.le_alpha M hn (by rw [hr]; norm_num)
    have hv' : ncrkL M = 3 := hv.trans (by norm_num)
    rw [hv', hr] at h
    norm_num at h
    exact h

/-- **[Tom26c, Theorem 1.4(3)]** from `H_KCF`. -/
theorem p3_span3 (hK : H_KCF) : stmt_p3_span3 := Span3.h_span3_of_kcf hK

/-- `2 − 743/(3564 · 2^{m−5}) ≤ 2 − 1/(3 · 2^{m−4})` for `m ≥ 5`. -/
theorem bound_cmp (m : ℕ) (hm : 5 ≤ m) :
    (2 : ℝ) - 743 / (3564 * 2 ^ (m - 5)) ≤ 2 - 1 / (3 * 2 ^ (m - 4)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  have e1 : k + 5 - 5 = k := by omega
  have e2 : k + 5 - 4 = k + 1 := by omega
  rw [e1, e2, pow_succ]
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **[Tom26c, Theorem 1.4(4)]** from `H_KCF`. -/
theorem p3_dim4 (hK : H_KCF) : stmt_p3_dim4 := by
  intro F _
  have h4 := Cons.alpha4_ub (p3_alpha4 hK) F
  refine ⟨h4.trans (by norm_num), fun m hm => ?_, fun n c b M hn hr => ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge m 5 with h5 | h5
    · obtain rfl : m = 4 := by omega
      refine ⟨?_, ?_⟩
      · have e : (2 : ℝ) - 1 / (((4 + 1) / 2 : ℕ) : ℝ) = 3 / 2 := by norm_num
        rw [e]
        exact Cons.alpha4_lb MLNC.thm_dim3_exact MLNC.ncrk_popcount F
      · have e : (2 : ℝ) - 1 / (3 * 2 ^ (4 - 4)) = 5 / 3 := by norm_num
        rw [e]
        exact h4.trans (by norm_num)
    · exact ⟨Lower.alpha_lb F m h5, (Rec.alpha_upper_of (p3_alpha5 hK) F m h5).trans (bound_cmp m h5)⟩
  · have h := (p3_alpha4 hK F n c b M hn).2
    rw [hr] at h
    omega
  · obtain ⟨n, c, b, M, hn, hr, hv⟩ := MLNC.thm_dim3_exact F 6
    exact ⟨n, c, b, M, by omega, hr, hv.trans (by norm_num)⟩
  · obtain ⟨-, hCR, hPR⟩ := thm_tight_ranks F 2 1 (by norm_num) le_rfl
    let eR := Fintype.equivFin (Fin 1 → {T : Finset (Fin (2 * 2 + 1)) // T.card = 2 + 1})
    let eC := Fintype.equivFin (Fin 1 → {S : Finset (Fin (2 * 2 + 1)) // S.card = 2})
    let M' := Sup.reidx (kronX F 2 1) eR eC
    have hCR' : commRank M' = 6 := by
      rw [Sup.commRank_reidx, hCR]
      rfl
    have hfi : partitionRank M' = ncrkOver F (Set.range (coeffMats M')) ∧
        ncrkOver F (Set.range (coeffMats M')) = ncrkL M' :=
      lem_field_invariance F _ _ _ M'
    have hNC : ncrkL M' = 10 := by
      rw [← hfi.2, ← hfi.1, Sup.partitionRank_reidx, hPR]
      rfl
    exact ⟨fun _ => 2 * 2 + 1, _, _, M', by norm_num, hCR', hNC⟩

end KDV.P3
