import KDV.SpecSyz
import KDV.Thm11
import KDV.Lower

/-!
# Theorem 1.2 and Theorem 1.1(2) at `r = 12` from the extended Krylov parameters

* `syz_int`: the integer chain of the proof of Theorem 1.2 of the paper. Write
  `r = 5t + 2e`, `N ≥ 3t + e`, with `(e, t)` in one of the three families. E1 gives `N = 3t + e` and `r_Q = r_R`;
  E2 with `k_Q ≤ r_{1Q}` and E4 force `s_Q − r_{1Q} = m_{1Q} + z_{0Q} = r_{Q_Q} = N − r_Q`, `m_{1Q}⁽¹⁾ = m_{1Q}`,
  `r_{1Q} = m_{1Q} = N − r_Q`, `z_{0Q} = 0`, then `k_Q = r_{1Q}`; E3 and the second-stage inequalities force the
  same on the second stage. If `r_Q = N` then `(mstar-col)` on both sides and the summed `[Tom26d, Lemma 2.1]`
  inequalities give `114 N ≤ 62 r`, impossible; otherwise `r_{1Q} = r_{1R}' ≥ 1` and E5 gives
  `N ≤ r − s_Q − s_R'`, i.e. `4 r_Q ≥ 5N − r`, while the same inequalities give `52 r_Q ≤ 62 (r − N)` and
  `r_Q ≤ N − 1`: no integer `r_Q` exists in any of the three families.
* `syz_core`: for a normalized `L` (`diag(I_ρ, 0) ∈ L`, all ranks `≤ ρ`, `dim L ≤ 4`) with `ρ = 5t + 2e`,
  `ncrk(L) ≤ ρ + 3t + e − 1` (otherwise `ρ < 2N` and `stmt_krylov_params_ext` feeds `syz_int`).
* `syz_ncrk_le_norm`, `syz_mfm4_le_of`: as in `Thm11.ncrk_le4`, pass to `F̄`, where `crk` is the maximal rank on
  the span of the coefficient matrices (`syz_crk_span`), and normalize a member of maximal rank.
* `thm_syzygy_of : stmt_thm_syzygy` and `thm_alpha4_exact_12_of : stmt_thm_alpha4_exact_12`
  (`M_{F,4}(12) ≤ 18` is Theorem 1.2(1) at `t = 2`; `18 ≤ M_{F,4}(12)` is `Lower.mfm4_lb`).
-/

namespace KDV
namespace Syz

open MLNC MLNC.Popcount Matrix Module KDV.EightFifths

/-! ### The integer chain -/

theorem syz_h1 {N r rQ rR : ℤ} (t e : ℕ) (e1a : 5 * N ≤ 3 * r + 3 * (rQ - rR))
    (e1b : 5 * N ≤ 3 * r + 3 * (rR - rQ)) (hr : r = 5 * (t : ℤ) + 2 * (e : ℤ)) (hN : 3 * (t : ℤ) + e ≤ N)
    (he : e = 1 ∨ e = 2) : N = 3 * (t : ℤ) + e ∧ rQ = rR := by
  rcases he with rfl | rfl <;> exact ⟨by omega, by omega⟩

theorem syz_h2a {N r rQ rR kQ sQ r1Q rQQ m1Q m1oneQ z0Q : ℤ} (t e : ℕ) (hNe : N = 3 * (t : ℤ) + e)
    (hr : r = 5 * (t : ℤ) + 2 * (e : ℤ)) (hQR : rQ = rR) (e2 : 2 * N ≤ 3 * (r - rR + kQ - sQ))
    (i1 : N - rQ - rQQ ≤ 0) (i3 : rQQ + r1Q - sQ ≤ 0) (i4 : kQ - r1Q ≤ 0) (hsQ : sQ = r1Q + m1Q + z0Q)
    (hmQ : m1oneQ ≤ m1Q) (hqq : rQQ ≤ m1oneQ + z0Q) (he : e = 1 ∨ e = 2) :
    m1oneQ = m1Q ∧ m1Q + z0Q = N - rQ := by
  have hs1 : sQ - r1Q ≤ N - rQ := by rcases he with rfl | rfl <;> omega
  exact ⟨by omega, by omega⟩

theorem syz_h2b {N r rQ rR kQ sQ r1Q m1Q z0Q : ℤ} (t e : ℕ) (hNe : N = 3 * (t : ℤ) + e)
    (hr : r = 5 * (t : ℤ) + 2 * (e : ℤ)) (hQR : rQ = rR) (e2 : 2 * N ≤ 3 * (r - rR + kQ - sQ))
    (i2 : N - rQ - r1Q ≤ 0) (i4 : kQ - r1Q ≤ 0) (hsQ : sQ = r1Q + m1Q + z0Q) (hz0Q : 0 ≤ z0Q)
    (hm : m1Q + z0Q = N - rQ) (hr1 : r1Q = m1Q) (hm0 : 0 ≤ m1Q) (he : e = 1 ∨ e = 2) :
    z0Q = 0 ∧ r1Q = N - rQ ∧ kQ = r1Q ∧ sQ = 2 * (N - rQ) ∧ 0 ≤ r1Q := by
  have hz : z0Q = 0 := by omega
  have h1 : r1Q = N - rQ := by omega
  have hk : kQ = r1Q := by rcases he with rfl | rfl <;> omega
  exact ⟨hz, h1, hk, by omega, by omega⟩

theorem syz_h3a {N r rQ rR kQ kR sR r1R rRR rRp m1R m1oneR z0R : ℤ} (t e : ℕ) (hNe : N = 3 * (t : ℤ) + e)
    (hr : r = 5 * (t : ℤ) + 2 * (e : ℤ)) (hQR : rQ = rR) (hkQ : kQ = N - rQ)
    (e3 : 2 * N ≤ 3 * (r - rQ + kR - sR)) (i8 : rRp + kQ - rR ≤ 0) (i9 : N - kQ - rRp - rRR ≤ 0)
    (i11 : rRR + r1R - sR ≤ 0) (i12 : kR - r1R ≤ 0) (hsR : sR = r1R + m1R + z0R) (hmR : m1oneR ≤ m1R)
    (hrr : rRR ≤ m1oneR + z0R) (he : e = 1 ∨ e = 2) :
    m1oneR = m1R ∧ m1R + z0R = N - rQ ∧ kR = r1R ∧ rRp = rR - kQ := by
  have hs2 : sR - kR ≤ N - rQ := by rcases he with rfl | rfl <;> omega
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem syz_h3b {N rQ rR kQ sR r1R rRp m1R z0R : ℤ} (hkQ : kQ = N - rQ) (hQR : rQ = rR)
    (hrRp : rRp = rR - kQ) (i10 : N - kQ - rRp - r1R ≤ 0) (hsR : sR = r1R + m1R + z0R) (hz0R : 0 ≤ z0R)
    (hm : m1R + z0R = N - rQ) (hr1 : r1R = m1R) : z0R = 0 ∧ r1R = N - rQ ∧ sR = 2 * (N - rQ) :=
  ⟨by omega, by omega, by omega⟩

theorem syz_h4 {N r rQ dQ dR : ℤ} (t e : ℕ) (hNe : N = 3 * (t : ℤ) + e) (hr : r = 5 * (t : ℤ) + 2 * (e : ℤ))
    (i5' : 7 * N + dQ + 2 * rQ ≤ 6 * r) (i13' : 7 * N + dR + 2 * rQ ≤ 6 * r)
    (i67 : 6 * N + 36 * rQ - 4 * dQ - 4 * dR ≤ 14 * r) (hle : rQ ≤ N)
    (hfin : rQ ≤ N - 1 → 5 * N - r ≤ 4 * rQ)
    (hcase : (e = 1 ∧ 1 ≤ t) ∨ (e = 2 ∧ ∃ u : ℕ, t = 2 * u ∧ 2 ≤ u) ∨ (e = 2 ∧ ∃ u : ℕ, t = 2 * u + 1 ∧ 4 ≤ u)) :
    False := by
  by_cases hlt : rQ ≤ N - 1
  · have h5 := hfin hlt
    clear hfin
    rcases hcase with ⟨rfl, ht⟩ | ⟨rfl, u, rfl, hu⟩ | ⟨rfl, u, rfl, hu⟩ <;> omega
  · clear hfin
    rcases hcase with ⟨rfl, ht⟩ | ⟨rfl, u, rfl, hu⟩ | ⟨rfl, u, rfl, hu⟩ <;> omega

theorem syz_int {N r rQ rR dQ dR dcR rQQ rRR sQ sR r1Q r1R kQ kR rRp z0Q z0R m1Q m1oneQ m1R m1oneR : ℤ}
    (t e : ℕ) (hI : KrylovIneqs N r rQ rR dQ dR dcR rQQ rRR sQ sR r1Q r1R kQ kR rRp z0Q z0R)
    (e1a : 5 * N ≤ 3 * r + 3 * (rQ - rR)) (e1b : 5 * N ≤ 3 * r + 3 * (rR - rQ))
    (e2 : 2 * N ≤ 3 * (r - rR + kQ - sQ)) (e3 : 2 * N ≤ 3 * (r - rQ + kR - sR))
    (hz0Q : 0 ≤ z0Q) (hz0R : 0 ≤ z0R) (hmoQ : 0 ≤ m1oneQ) (_hmoR : 0 ≤ m1oneR)
    (hsQ : sQ = r1Q + m1Q + z0Q) (hmQ : m1oneQ ≤ m1Q) (himpQ : m1oneQ = m1Q → r1Q = m1Q)
    (hqq : rQQ ≤ m1oneQ + z0Q)
    (hsR : sR = r1R + m1R + z0R) (hmR : m1oneR ≤ m1R) (himpR : m1oneR = m1R → r1R = m1R)
    (hrr : rRR ≤ m1oneR + z0R)
    (e5 : z0Q = 0 → m1oneQ = m1Q → kQ = r1Q → 1 ≤ r1Q → z0R = 0 → m1oneR = m1R → kR = r1R → 1 ≤ r1R →
      N ≤ r - sQ - sR)
    (hr : r = 5 * (t : ℤ) + 2 * (e : ℤ)) (hN : 3 * (t : ℤ) + e ≤ N)
    (hcase : (e = 1 ∧ 1 ≤ t) ∨ (e = 2 ∧ ∃ u : ℕ, t = 2 * u ∧ 2 ≤ u) ∨ (e = 2 ∧ ∃ u : ℕ, t = 2 * u + 1 ∧ 4 ≤ u)) :
    False := by
  unfold KrylovIneqs at hI
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, -, -, -, -, -, -, -, -⟩ := hI
  have he : e = 1 ∨ e = 2 := by
    rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
  obtain ⟨hNe, hQR⟩ := syz_h1 t e e1a e1b hr hN he
  obtain ⟨hmQe, hmQ'⟩ := syz_h2a t e hNe hr hQR e2 i1 i3 i4 hsQ hmQ hqq he
  have hr1Q := himpQ hmQe
  obtain ⟨hz0Q', hr1Qv, hkQ, hsQv, hr1Q0⟩ :=
    syz_h2b t e hNe hr hQR e2 i2 i4 hsQ hz0Q hmQ' hr1Q (by rw [← hmQe]; exact hmoQ) he
  obtain ⟨hmRe, hmR', hkR, hrRp⟩ :=
    syz_h3a t e hNe hr hQR (hkQ.trans hr1Qv) e3 i8 i9 i11 i12 hsR hmR hrr he
  have hr1R := himpR hmRe
  obtain ⟨hz0R', hr1Rv, hsRv⟩ := syz_h3b (hkQ.trans hr1Qv) hQR hrRp i10 hsR hz0R hmR' hr1R
  have hfin : rQ ≤ N - 1 → 5 * N - r ≤ 4 * rQ := fun hlt => by
    have h5 := e5 hz0Q' hmQe hkQ (by rw [hr1Qv]; linarith) hz0R' hmRe hkR (by rw [hr1Rv]; linarith)
    linarith
  have i5' : 7 * N + dQ + 2 * rQ ≤ 6 * r := by linarith
  have i13' : 7 * N + dR + 2 * rQ ≤ 6 * r := by linarith
  have i67 : 6 * N + 36 * rQ - 4 * dQ - 4 * dR ≤ 14 * r := by linarith
  have hle : rQ ≤ N := by linarith
  exact syz_h4 t e hNe hr i5' i13' i67 hle hfin hcase

section

variable {K : Type} [Field K]

/-- **Theorem 1.2** for a normalized space: `ncrk(L) ≤ ρ + 3t + e − 1` at `ρ = 5t + 2e`. -/
theorem syz_core [IsAlgClosed K] (hpar : stmt_krylov_params_ext) {ρ c b : ℕ}
    (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ ρ) (t e : ℕ) (hρ : ρ = 5 * t + 2 * e)
    (hcase : (e = 1 ∧ 1 ≤ t) ∨ (e = 2 ∧ ∃ u : ℕ, t = 2 * u ∧ 2 ≤ u) ∨ (e = 2 ∧ ∃ u : ℕ, t = 2 * u + 1 ∧ 4 ≤ u)) :
    ncrkB L + 1 ≤ ρ + 3 * t + e := by
  by_contra hcon
  unfold ncrkB at hcon
  have ht : 1 ≤ t := by
    rcases hcase with ⟨-, h⟩ | ⟨-, u, rfl, hu⟩ | ⟨-, u, rfl, hu⟩ <;> omega
  have hN' : 3 * (t : ℤ) + e ≤ (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - ρ := by
    clear hcase
    omega
  have hr' : (ρ : ℤ) = 5 * (t : ℤ) + 2 * (e : ℤ) := by
    rw [hρ]
    push_cast
    ring
  have hlt : (ρ : ℤ) < 2 * ((ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - ρ) := by
    clear hcase
    omega
  obtain ⟨rQ, rR, dQ, dR, dcR, rQQ, rRR, sQ, sR, r1Q, r1R, kQ, kR, rRp, z0Q, z0R, m1Q, m1oneQ, m1R, m1oneR,
    hI, -, e1a, e1b, e2, e3, h0Q, h0R, hoQ, hoR, hsQ, hmQ, himpQ, hqq, hsR, hmR, himpR, hrr, e5⟩ :=
    hpar K ρ c b L hdim hA hrk hlt
  exact syz_int t e hI e1a e1b e2 e3 h0Q h0R hoQ hoR hsQ hmQ himpQ hqq hsR hmR himpR hrr e5 hr' hN' hcase

/-- Over an infinite field, `crk(M)` is the maximal rank on the span of the coefficient matrices. -/
theorem syz_crk_span [Infinite K] {n : Fin 1 → ℕ} {c b : ℕ} (M : MdMatrix K n (Fin c) (Fin b)) :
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

/-- A bound on all normalized spaces with parameter `r = crk(L)` bounds `ncrk(L)`. -/
theorem syz_ncrk_le_norm [IsAlgClosed K] {c b r B : ℕ} (L : Submodule K (Matrix (Fin c) (Fin b) K))
    (hdim : finrank K L ≤ 4) (hr : sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) = r)
    (hcore : ∀ (c' : ℕ) (L₂ : Submodule K (Matrix (Fin r ⊕ Fin c') (Fin r ⊕ Fin c') K)),
      finrank K L₂ ≤ 4 → Matrix.fromBlocks 1 0 0 0 ∈ L₂ → (∀ M ∈ L₂, M.rank ≤ r) → ncrkB L₂ ≤ B) :
    ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K)) ≤ B := by
  have hbdd : BddAbove ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) :=
    ⟨b, by rintro _ ⟨X, -, rfl⟩; simpa using X.rank_le_card_width⟩
  obtain ⟨A, hA, hAr⟩ := Nat.sSup_mem
    (s := (fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) ⟨0, 0, L.zero_mem, Matrix.rank_zero⟩ hbdd
  have hAr' : A.rank = sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) := hAr
  have hL : ∀ M ∈ L, M.rank ≤ A.rank := fun M hM => by
    rw [hAr']
    exact le_csSup hbdd ⟨M, hM, rfl⟩
  obtain ⟨ρ, c', P, Q, Pl, Qr, hρ, hPl, hQr, hPAQ⟩ := normal_form A
  have hρr : ρ = r := by rw [hρ, hAr', hr]
  rw [← hρr] at hcore
  let Φ : Matrix (Fin c) (Fin b) K →ₗ[K] Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K :=
    { toFun := fun M => P * M * Q
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a M => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let L₂ := L.map Φ
  have hA₂ : Matrix.fromBlocks 1 0 0 0 ∈ L₂ := Submodule.mem_map.mpr ⟨A, hA, hPAQ⟩
  have hrank₂ : ∀ M ∈ L₂, M.rank ≤ ρ := by
    intro M' hM'
    obtain ⟨M, hM, rfl⟩ := Submodule.mem_map.mp hM'
    have h1 : (P * M * Q).rank ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    have h3 := hL M hM
    show (P * M * Q).rank ≤ ρ
    omega
  have hdim₂ : finrank K L₂ ≤ 4 := (Submodule.finrank_map_le Φ L).trans hdim
  have hcore₂ := hcore c' L₂ hdim₂ hA₂ hrank₂
  have hS₂ := hasComp_ncrk ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _))
  have hL₁ : HasComp (L : Set (Matrix (Fin c) (Fin b) K)) (ncrkB L₂) := by
    refine HasComp.of_mul (P.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id)
      (Q.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
      (Pl.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
      (Qr.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id) ?_ ?_ ?_ hS₂
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hPl]
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hQr]
    · intro M hM
      refine ⟨P * M * Q, Submodule.mem_map.mpr ⟨M, hM, rfl⟩, ?_⟩
      show Matrix.reindex finSumFinEquiv finSumFinEquiv (P * M * Q) = _
      rw [Matrix.reindex_apply, submatrix_mul_mul]
  exact (ncrk_le_of_hasComp _ hL₁).trans hcore₂

end

/-- A bound on all normalized spaces over algebraically closed fields with parameter `r` bounds `M_{F,4}(r)`. -/
theorem syz_mfm4_le_of (F : Type) [Field F] (r B : ℕ)
    (hcore : ∀ (K : Type) [Field K] [IsAlgClosed K] (c' : ℕ)
      (L₂ : Submodule K (Matrix (Fin r ⊕ Fin c') (Fin r ⊕ Fin c') K)), finrank K L₂ ≤ 4 →
        Matrix.fromBlocks 1 0 0 0 ∈ L₂ → (∀ M ∈ L₂, M.rank ≤ r) → ncrkB L₂ ≤ B) :
    MFm F 4 r ≤ B := by
  apply csSup_le'
  rintro s ⟨n, c, b, M, hn, hcr, rfl⟩
  rw [← Rec.ncrkL_bc M, Rec.ncrkL_eq, ← Rec.ncrk_span]
  refine syz_ncrk_le_norm _ ((finrank_range_le_card (R := AlgebraicClosure F) _).trans
    (by rw [Fintype.card_fin]; exact hn)) ?_ (hcore (AlgebraicClosure F))
  rw [syz_crk_span, Rec.commRank_bc, hcr]

/-! ### Theorem 1.2 and Theorem 1.1(2) at `r = 12` -/

/-- **Theorem 1.2** from the extended Krylov parameters. -/
theorem thm_syzygy_of (hpar : stmt_krylov_params_ext) : stmt_thm_syzygy := by
  intro F _
  refine ⟨fun t ht => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · refine syz_mfm4_le_of F (5 * t + 2) (8 * t + 2) fun K _ _ c' L₂ hd hA hr => ?_
    have h := syz_core hpar L₂ hd hA hr t 1 (by ring) (Or.inl ⟨rfl, ht⟩)
    omega
  · refine syz_mfm4_le_of F (10 * u + 4) (16 * u + 5) fun K _ _ c' L₂ hd hA hr => ?_
    have h := syz_core hpar L₂ hd hA hr (2 * u) 2 (by ring) (Or.inr (Or.inl ⟨rfl, u, rfl, hu⟩))
    omega
  · refine syz_mfm4_le_of F (10 * u + 9) (16 * u + 13) fun K _ _ c' L₂ hd hA hr => ?_
    have h := syz_core hpar L₂ hd hA hr (2 * u + 1) 2 (by ring) (Or.inr (Or.inr ⟨rfl, u, rfl, hu⟩))
    omega

/-- **Theorem 1.1(2) at `r = 12`**: `M_{F,4}(12) = 18`. -/
theorem thm_alpha4_exact_12_of (hpar : stmt_krylov_params_ext) : stmt_thm_alpha4_exact_12 := by
  intro F _
  apply le_antisymm
  · have h := ((thm_syzygy_of hpar) F).1 2 (by norm_num)
    norm_num at h
    exact h
  · have h := Lower.mfm4_lb F 12
    norm_num at h
    exact h

end Syz
end KDV
