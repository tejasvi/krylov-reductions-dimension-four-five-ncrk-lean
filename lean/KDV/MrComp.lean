import KDV.SpecMr
import KDV.DirSum
import KDV.Exact3
import MLNC.Main

/-!
# The unconstrained maximum `M(r)`: witnesses, lower bounds and the comparison in Theorem 1.1(2)

* `ncrkL_le_two_mul`: `ncrk(L) ≤ 2 crk(L)` ([MZ26, Lemma 5.6] over `F̄`, `MLNC.mz26_ub`, and field invariance), so
  the set defining `M(r)` is bounded (`mf_bddAbove`) and every witness bounds `M(r)` from below (`le_MF`).
* `witness_table`: `X(2, 5)` (`crk = 6`, `ncrk = 10`, `MLNC.thm_tight_ranks` with `p = 2`, `d = 1`) and the spaces
  of `MLNC.thm_dim3_exact` (`crk = r`, `ncrk = ⌊3r/2⌋`, i.e. `E₁₁`, `Alt₃`, `Alt₃ ⊕ E₁₁`, `Alt₃^{⊕ 2}` for
  `r = 1, 2, 3, 4`), combined by direct sums in independent variables (`DirSum.dsum`, additive in `crk` and `ncrk`):
  `X(2, 5) ⊕ D(1)`, `X(2, 5) ⊕ D(2)`, `X(2, 5) ⊕ D(3)`, `X(2, 5) ⊕ D(4)`, `X(2, 5) ⊕ X(2, 5)`.
* `mf_lower`: `M(6) ≥ 10`, `M(7) ≥ 11`, `M(8) ≥ 13`, `M(9) ≥ 14`, `M(10) ≥ 16`, `M(12) ≥ 20`.
* `mr_comparison_ne9_of (hne9)`: the comparison at `r ∈ {6, 7, 8, 10, 12}` from Theorem 1.1(2) at `r ≠ 9`.
* `mr_comparison_of (hne9) (h9)`: the comparison from Theorem 1.1(2) at `r ≠ 9` (`stmt_thm_alpha4_exact_ne9`) and
  `M_{F,4}(9) = 13`; `mr_comparison_of_exact` from the full Theorem 1.1(2).
-/

namespace KDV
namespace MrComp

open MLNC

/-- **`ncrk(L) ≤ 2 crk(L)`**. -/
theorem ncrkL_le_two_mul {F : Type} [Field F] {n : Fin 1 → ℕ} {c b : ℕ} (M : MdMatrix F n (Fin c) (Fin b)) :
    ncrkL M ≤ 2 * commRank M := by
  have h1 : partitionRank (Rec.bc (AlgebraicClosure F) M) =
      ncrkOver (AlgebraicClosure F) (Set.range (coeffMats (Rec.bc (AlgebraicClosure F) M))) ∧
      ncrkOver (AlgebraicClosure F) (Set.range (coeffMats (Rec.bc (AlgebraicClosure F) M))) =
        ncrkL (Rec.bc (AlgebraicClosure F) M) :=
    lem_field_invariance (AlgebraicClosure F) _ _ _ (Rec.bc (AlgebraicClosure F) M)
  have h2 := MLNC.mz26_ub (AlgebraicClosure F) 1 n (Fin c) (Fin b) (Rec.bc (AlgebraicClosure F) M)
  rw [← Rec.ncrkL_bc M, ← h1.2, ← h1.1, ← Rec.commRank_bc (AlgebraicClosure F) M]
  simpa using h2

/-- The set defining `M(r)` is bounded above by `2r`. -/
theorem mf_bddAbove : stmt_mf_bddAbove := by
  intro F _ r
  refine ⟨2 * r, ?_⟩
  rintro s ⟨n, c, b, M, hr, rfl⟩
  rw [← hr]
  exact ncrkL_le_two_mul M

/-- A witness bounds `M(r)` from below. -/
theorem le_MF (F : Type) [Field F] {r w : ℕ} (h : HasCrkNcrk F r w) : w ≤ MF F r := by
  obtain ⟨n, c, b, M, hr, hw⟩ := h
  exact le_csSup (mf_bddAbove F r) ⟨n, c, b, M, hr, hw.symm⟩

/-- `X(2, 5)`: `crk = 6`, `ncrk = 10`. -/
theorem hasCrkNcrk_X25 (F : Type) [Field F] : HasCrkNcrk F 6 10 := by
  obtain ⟨-, hCR, hPR⟩ := thm_tight_ranks F 2 1 (by norm_num) le_rfl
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
  exact ⟨_, _, _, M', hCR', hNC⟩

/-- The spaces of `MLNC.thm_dim3_exact`: `crk = r`, `ncrk = ⌊3r/2⌋`. -/
theorem hasCrkNcrk_dim3 (F : Type) [Field F] (r : ℕ) : HasCrkNcrk F r (3 * r / 2) := by
  obtain ⟨n, c, b, M, -, hr, hv⟩ := MLNC.thm_dim3_exact F r
  exact ⟨n, c, b, M, hr, hv⟩

/-- Direct sums in independent variables add `crk` and `ncrk`. -/
theorem hasCrkNcrk_add {F : Type} [Field F] {r₁ w₁ r₂ w₂ : ℕ} (h₁ : HasCrkNcrk F r₁ w₁)
    (h₂ : HasCrkNcrk F r₂ w₂) : HasCrkNcrk F (r₁ + r₂) (w₁ + w₂) := by
  obtain ⟨n₁, c₁, b₁, M₁, hr₁, hw₁⟩ := h₁
  obtain ⟨n₂, c₂, b₂, M₂, hr₂, hw₂⟩ := h₂
  exact ⟨_, _, _, DirSum.dsum M₁ M₂, by rw [DirSum.commRank_dsum, hr₁, hr₂], by rw [DirSum.ncrkL_dsum, hw₁, hw₂]⟩

/-- **The witness table**. -/
theorem witness_table : stmt_witness_table := by
  intro F _
  have X := hasCrkNcrk_X25 F
  have h7 := hasCrkNcrk_add X (hasCrkNcrk_dim3 F 1)
  have h8 := hasCrkNcrk_add X (hasCrkNcrk_dim3 F 2)
  have h9 := hasCrkNcrk_add X (hasCrkNcrk_dim3 F 3)
  have h10 := hasCrkNcrk_add X (hasCrkNcrk_dim3 F 4)
  have h12 := hasCrkNcrk_add X X
  norm_num at h7 h8 h9 h10 h12
  exact ⟨X, h7, h8, h9, h10, h12⟩

/-- **Lower bounds on `M(r)`**. -/
theorem mf_lower : stmt_mf_lower := by
  intro F _
  obtain ⟨h6, h7, h8, h9, h10, h12⟩ := witness_table F
  exact ⟨le_MF F h6, le_MF F h7, le_MF F h8, le_MF F h9, le_MF F h10, le_MF F h12⟩

/-- **The comparison** from Theorem 1.1(2) away from `r = 9` and `M_{F,4}(9) = 13`. -/
theorem mr_comparison_of (hne9 : stmt_thm_alpha4_exact_ne9) (h9 : ∀ (F : Type) [Field F], MFm F 4 9 = 13) :
    stmt_mr_comparison := by
  intro F _
  obtain ⟨l6, l7, l8, l9, l10, l12⟩ := mf_lower F
  refine ⟨fun r hr => ?_, ?_⟩
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hne9 F 6 (by norm_num)]
      omega
    · rw [hne9 F 7 (by norm_num)]
      omega
    · rw [hne9 F 8 (by norm_num)]
      omega
    · rw [h9 F]
      omega
    · rw [hne9 F 10 (by norm_num)]
      omega
    · rw [hne9 F 12 (by norm_num)]
      omega
  · rw [hne9 F 12 (by norm_num)]
    omega

/-- **The comparison away from `r = 9`** from Theorem 1.1(2) at `r ≠ 9`. -/
theorem mr_comparison_ne9_of (hne9 : stmt_thm_alpha4_exact_ne9) : stmt_mr_comparison_ne9 := by
  intro F _
  obtain ⟨l6, l7, l8, -, l10, l12⟩ := mf_lower F
  refine ⟨fun r hr => ?_, ?_⟩
  · rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [hne9 F 6 (by norm_num)]
      omega
    · rw [hne9 F 7 (by norm_num)]
      omega
    · rw [hne9 F 8 (by norm_num)]
      omega
    · rw [hne9 F 10 (by norm_num)]
      omega
    · rw [hne9 F 12 (by norm_num)]
      omega
  · rw [hne9 F 12 (by norm_num)]
    omega

/-- **The comparison** from Theorem 1.1(2) (`stmt_thm_alpha4_exact`). -/
theorem mr_comparison_of_exact (hex : stmt_thm_alpha4_exact) : stmt_mr_comparison :=
  mr_comparison_of (Exact3.exact_ne9_of_exact hex) fun F _ => hex F 9 (by norm_num)

end MrComp
end KDV
