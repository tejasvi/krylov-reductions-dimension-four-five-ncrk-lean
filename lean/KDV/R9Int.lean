import KDV.ParamsExt

/-!
# The integer forcing at `r = 9`, `N = 5`

* `r9_int`: at `r = 9` and `ncrk(L) ≥ 14` (`N ≥ 5`), the Krylov inequalities (`KrylovIneqs`), E1, E2, E3 and the block
  counts E4 of both stages force `N = 5` and the unique profile
  `r_Q = r_R = 4`, `r_R' = 3`, `s_Q = s_R' = 2`, `r_{1Q} = r_{1R}' = k_Q = k_R' = 1`, `z_{0Q} = z_{0R}' = 0`,
  `m_1 = m_1⁽¹⁾ = 1` and `r_{Q_Q} = r_{R_R}' = 1` on both stages.
  - E1 gives `N = 5` and `r_Q = r_R`.
  - E2 with `k_Q ≤ r_{1Q}`, `N ≤ r_Q + r_{Q_Q}`, `r_{Q_Q} + r_{1Q} ≤ s_Q` and E4 force
    `r_{Q_Q} = s_Q − r_{1Q} = N − r_Q`, `m_1⁽¹⁾ = m_1`, `r_{1Q} = m_1 = k_Q = N − r_Q`, `z_{0Q} = 0`.
  - E3 and the second-stage inequalities force the same for the second stage, with `r_R' = r_R − k_Q`.
  - `k_R' + s_Q ≤ r_Q` gives `3(N − r_Q) ≤ r_Q`, i.e. `r_Q ≥ 4`; `r_{1Q} ≥ 0` gives `r_Q ≤ 5`; at `r_Q = 5` the
    inequalities (v), (vi), (vii), (xiii) give `d_Q + d_R ≥ 21` and `d_Q, d_R ≤ 9`.
  Each step is a small `omega` problem (`r9_h1` … `r9_h5`).
* `R9Forced L`, `r9_forced`: the same at the level of the stages. With the explicit stage interface, `H_dim2` and
  `H_span3`, a normalized `L` (`dim L ≤ 4`, `diag(I_r, 0) ∈ L`, all ranks `≤ r`) with `r = 9` and `ncrk(L) ≥ 14`
  carries compressions `(U, V)` of `Q(L)` and `(U₂, V₂)` of the second stage, both with explicit terminal data at
  `k = 1`, and `ncrk(L) = 14`, `crk Q(L) = crk R(L) = 4`, `codim U = 2`, `dim V = 3`, `k_Q = 1`, `crk R₂bot = 3`,
  `codim U₂ = 1`, `dim V₂ = 3`, `k_R' = 1`. The stages are run as in `ParamsExt.krylov_params_ext_of`.
-/

namespace KDV
namespace R9

open Matrix Module MLNC KDV.Residual KDV.EightFifths KDV.Alpha5 KDV.ResBounds KDV.Stage1 KDV.Params KDV.Syz
  KDV.ParamsExt

/-! ### The integer chain -/

theorem r9_h0 (n r : ℕ) (hr : r = 9) (hN : r + 5 ≤ n) : (r : ℤ) = 9 ∧ 5 ≤ (n : ℤ) - r :=
  ⟨by omega, by omega⟩

theorem r9_h1 {N r rQ rR : ℤ} (e1a : 5 * N ≤ 3 * r + 3 * (rQ - rR)) (e1b : 5 * N ≤ 3 * r + 3 * (rR - rQ))
    (hr : r = 9) (hN : 5 ≤ N) : N = 5 ∧ rQ = rR :=
  ⟨by omega, by omega⟩

theorem r9_h2a {N r rQ rR kQ sQ r1Q rQQ m1Q m1oneQ z0Q : ℤ} (hNe : N = 5) (hr : r = 9) (hQR : rQ = rR)
    (e2 : 2 * N ≤ 3 * (r - rR + kQ - sQ)) (i1 : N - rQ - rQQ ≤ 0) (i3 : rQQ + r1Q - sQ ≤ 0) (i4 : kQ - r1Q ≤ 0)
    (hsQ : sQ = r1Q + m1Q + z0Q) (hmQ : m1oneQ ≤ m1Q) (hqq : rQQ ≤ m1oneQ + z0Q) :
    m1oneQ = m1Q ∧ m1Q + z0Q = N - rQ ∧ rQQ = N - rQ := by
  have hs1 : sQ - r1Q ≤ N - rQ := by omega
  exact ⟨by omega, by omega, by omega⟩

theorem r9_h2b {N r rQ rR kQ sQ r1Q m1Q z0Q : ℤ} (hNe : N = 5) (hr : r = 9) (hQR : rQ = rR)
    (e2 : 2 * N ≤ 3 * (r - rR + kQ - sQ)) (i2 : N - rQ - r1Q ≤ 0) (i4 : kQ - r1Q ≤ 0)
    (hsQ : sQ = r1Q + m1Q + z0Q) (hz0Q : 0 ≤ z0Q) (hm : m1Q + z0Q = N - rQ) (hr1 : r1Q = m1Q) :
    z0Q = 0 ∧ r1Q = N - rQ ∧ kQ = r1Q ∧ sQ = 2 * (N - rQ) := by
  have hz : z0Q = 0 := by omega
  have h1 : r1Q = N - rQ := by omega
  have hk : kQ = r1Q := by omega
  exact ⟨hz, h1, hk, by omega⟩

theorem r9_h3a {N r rQ rR kQ kR sR r1R rRR rRp m1R m1oneR z0R : ℤ} (hNe : N = 5) (hr : r = 9) (hQR : rQ = rR)
    (hkQ : kQ = N - rQ) (e3 : 2 * N ≤ 3 * (r - rQ + kR - sR)) (i8 : rRp + kQ - rR ≤ 0)
    (i9 : N - kQ - rRp - rRR ≤ 0) (i11 : rRR + r1R - sR ≤ 0) (i12 : kR - r1R ≤ 0) (hsR : sR = r1R + m1R + z0R)
    (hmR : m1oneR ≤ m1R) (hrr : rRR ≤ m1oneR + z0R) :
    m1oneR = m1R ∧ m1R + z0R = N - rQ ∧ kR = r1R ∧ rRp = rR - kQ ∧ rRR = N - rQ := by
  have hs2 : sR - kR ≤ N - rQ := by omega
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem r9_h3b {N rQ rR kQ sR r1R rRp m1R z0R : ℤ} (hkQ : kQ = N - rQ) (hQR : rQ = rR)
    (hrRp : rRp = rR - kQ) (i10 : N - kQ - rRp - r1R ≤ 0) (hsR : sR = r1R + m1R + z0R) (hz0R : 0 ≤ z0R)
    (hm : m1R + z0R = N - rQ) (hr1 : r1R = m1R) : z0R = 0 ∧ r1R = N - rQ ∧ sR = 2 * (N - rQ) :=
  ⟨by omega, by omega, by omega⟩

theorem r9_h4 {N r rQ dQ dR : ℤ} (hNe : N = 5) (hr : r = 9) (i5' : 7 * N + dQ + 2 * rQ ≤ 6 * r)
    (i13' : 7 * N + dR + 2 * rQ ≤ 6 * r) (i67 : 6 * N + 36 * rQ - 4 * dQ - 4 * dR ≤ 14 * r)
    (i20' : 3 * (N - rQ) ≤ rQ) (hle : rQ ≤ N) : rQ = 4 := by
  omega

theorem r9_h5 {n r rQ rR rQQ rRR s s' r1 r1' kt kt₂ rRp z0 z0' m1 m1one m1' m1one' : ℕ}
    (hNe : (n : ℤ) - r = 5) (hr : (r : ℤ) = 9) (hQR : (rQ : ℤ) = rR) (hrQ : (rQ : ℤ) = 4)
    (hmQe : (m1one : ℤ) = m1) (hqq : (rQQ : ℤ) = (n - r) - rQ) (hr1Q : r1 = m1) (hz0 : (z0 : ℤ) = 0)
    (hr1v : (r1 : ℤ) = (n - r) - rQ) (hkQ : (kt : ℤ) = r1) (hsv : (s : ℤ) = 2 * ((n - r) - rQ))
    (hmRe : (m1one' : ℤ) = m1') (hkR : (kt₂ : ℤ) = r1') (hrRp : (rRp : ℤ) = rR - kt) (hrr : (rRR : ℤ) = (n - r) - rQ)
    (hr1R : r1' = m1') (hz0' : (z0' : ℤ) = 0) (hr1v' : (r1' : ℤ) = (n - r) - rQ)
    (hsv' : (s' : ℤ) = 2 * ((n - r) - rQ)) :
    n = 14 ∧ rQ = 4 ∧ rR = 4 ∧ rRp = 3 ∧ s = 2 ∧ s' = 2 ∧ r1 = 1 ∧ r1' = 1 ∧ kt = 1 ∧ kt₂ = 1 ∧ z0 = 0 ∧
      z0' = 0 ∧ m1 = 1 ∧ m1one = 1 ∧ m1' = 1 ∧ m1one' = 1 ∧ rQQ = 1 ∧ rRR = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The integer forcing at `r = 9`**: `N = 5` and the unique profile. -/
theorem r9_int {n r rQ rR dQ dR dcR rQQ rRR s s' r1 r1' kt kt₂ rRp z0 z0' m1 m1one m1' m1one' : ℕ}
    (hI : KrylovIneqs ((n : ℤ) - r) r rQ rR dQ dR dcR rQQ rRR s s' r1 r1' kt kt₂ rRp z0 z0')
    (e1a : 5 * ((n : ℤ) - r) ≤ 3 * r + 3 * ((rQ : ℤ) - rR))
    (e1b : 5 * ((n : ℤ) - r) ≤ 3 * r + 3 * ((rR : ℤ) - rQ))
    (e2 : 2 * ((n : ℤ) - r) ≤ 3 * ((r : ℤ) - rR + kt - s))
    (e3 : 2 * ((n : ℤ) - r) ≤ 3 * ((r : ℤ) - rQ + kt₂ - s'))
    (hh1 : s = r1 + m1 + z0) (hh2 : m1one ≤ m1) (hh3 : m1one = m1 → r1 = m1) (hh4 : rQQ ≤ m1one + z0)
    (hh1' : s' = r1' + m1' + z0') (hh2' : m1one' ≤ m1') (hh3' : m1one' = m1' → r1' = m1')
    (hh4' : rRR ≤ m1one' + z0') (hr : r = 9) (hN : r + 5 ≤ n) :
    n = 14 ∧ rQ = 4 ∧ rR = 4 ∧ rRp = 3 ∧ s = 2 ∧ s' = 2 ∧ r1 = 1 ∧ r1' = 1 ∧ kt = 1 ∧ kt₂ = 1 ∧ z0 = 0 ∧
      z0' = 0 ∧ m1 = 1 ∧ m1one = 1 ∧ m1' = 1 ∧ m1one' = 1 ∧ rQQ = 1 ∧ rRR = 1 := by
  unfold KrylovIneqs at hI
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, -, -, -, -, -, -, i20, -⟩ := hI
  obtain ⟨hr', hN5⟩ := r9_h0 n r hr hN
  obtain ⟨hNe, hQR⟩ := r9_h1 e1a e1b hr' hN5
  have hsQ : (s : ℤ) = r1 + m1 + z0 := by exact_mod_cast hh1
  have hmQ : (m1one : ℤ) ≤ m1 := by exact_mod_cast hh2
  have hqq : (rQQ : ℤ) ≤ m1one + z0 := by exact_mod_cast hh4
  have hsR : (s' : ℤ) = r1' + m1' + z0' := by exact_mod_cast hh1'
  have hmR : (m1one' : ℤ) ≤ m1' := by exact_mod_cast hh2'
  have hrr : (rRR : ℤ) ≤ m1one' + z0' := by exact_mod_cast hh4'
  obtain ⟨hmQe, hmQ', hqqv⟩ := r9_h2a hNe hr' hQR e2 i1 i3 i4 hsQ hmQ hqq
  have hr1Q : r1 = m1 := hh3 (by exact_mod_cast hmQe)
  obtain ⟨hz0Q', hr1Qv, hkQ, hsQv⟩ :=
    r9_h2b hNe hr' hQR e2 i2 i4 hsQ (Int.natCast_nonneg z0) hmQ' (by exact_mod_cast hr1Q)
  obtain ⟨hmRe, hmR', hkR, hrRp, hrrv⟩ :=
    r9_h3a hNe hr' hQR (hkQ.trans hr1Qv) e3 i8 i9 i11 i12 hsR hmR hrr
  have hr1R : r1' = m1' := hh3' (by exact_mod_cast hmRe)
  obtain ⟨hz0R', hr1Rv, hsRv⟩ :=
    r9_h3b (hkQ.trans hr1Qv) hQR hrRp i10 hsR (Int.natCast_nonneg z0') hmR' (by exact_mod_cast hr1R)
  have i5' : 7 * ((n : ℤ) - r) + dQ + 2 * rQ ≤ 6 * r := by linarith
  have i13' : 7 * ((n : ℤ) - r) + dR + 2 * rQ ≤ 6 * r := by linarith
  have i67 : 6 * ((n : ℤ) - r) + 36 * rQ - 4 * dQ - 4 * dR ≤ 14 * r := by linarith
  have i20' : 3 * (((n : ℤ) - r) - rQ) ≤ rQ := by linarith
  have hle : (rQ : ℤ) ≤ (n : ℤ) - r := by linarith [Int.natCast_nonneg r1]
  have hrQ := r9_h4 hNe hr' i5' i13' i67 i20' hle
  exact r9_h5 hNe hr' hQR hrQ hmQe hqqv hr1Q hz0Q' hr1Qv hkQ hsQv hmRe hkR hrRp hrrv hr1R hz0R' hr1Rv hsRv

/-! ### The forced stage data -/

section

variable {K : Type} [Field K]

/-- **The forced data at `r = 9`**: the two compressions with explicit terminal data at `k = 1` and the forced
dimensions. -/
def R9Forced {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) : Prop :=
  ∃ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin r → K)) (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V))
    (U₂ : Submodule K (Fin DC.p' → K)) (V₂ : Submodule K (Fin D₁.p' → K)),
    (∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) ∧ StageExplicit (L.map (pr1 K r c b)) 1 U V ∧
    (∀ w ∈ L.map (pr2 D₁ DC), ∀ u ∈ U₂, w.1 *ᵥ u ∈ V₂) ∧ StageExplicit (L.map (pr2 D₁ DC)) 1 U₂ V₂ ∧
    ncrkB L = r + 5 ∧ crk (Qsp L) = 4 ∧ crk (Rsp L) = 4 ∧ finrank K U + 2 = b ∧ finrank K V = 3 ∧
    finrank K (Csp L V) = 1 ∧ crk (L.map (R₂botLin D₁ DC)) = 3 ∧ finrank K U₂ + 1 = DC.p' ∧
    finrank K V₂ = 3 ∧ finrank K (S2 L D₁ V₂) = 1

/-- The dimension count of a compression of `Q(L)`. -/
theorem r9_dims1 {n r nQ fV fU b s r1 rQ : ℕ} (hr : r = 9) (hn : n = 14) (hNQ : n ≤ r + nQ)
    (hcomp : nQ ≤ fV + (b - fU)) (hfU : fU ≤ b) (hVd : fV ≤ s + r1) (hs : s = 2) (hr1 : r1 = 1)
    (hUd : b - fU + s ≤ rQ) (hrQ : rQ = 4) : fU + 2 = b ∧ fV = 3 := by
  omega

/-- The dimension count of a compression of the second stage. -/
theorem r9_dims2 {n r kt nR fV fU p s' r1' rRp : ℕ} (hN2 : (n : ℤ) - r ≤ kt + nR) (hn : n = 14) (hr : r = 9)
    (hkt : kt = 1) (hcomp : nR ≤ fV + (p - fU)) (hfU : fU ≤ p) (hVd : fV ≤ s' + r1') (hs' : s' = 2)
    (hr1' : r1' = 1) (hUd : p - fU + s' ≤ rRp) (hrRp : rRp = 3) : fU + 1 = p ∧ fV = 3 := by
  omega

/-- **The forced stage data at `r = 9`**. -/
theorem r9_forced (hstx : stmt_stage_explicit) (h2 : H_dim2) (h3 : H_span3) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hr9 : r = 9) (hN : r + 5 ≤ ncrkB L) :
    R9Forced L := by
  have hst := stage_of_explicit hstx
  have h3d := dim3_ub_of h2
  have hN1 : r + 1 ≤ ncrkB L := by omega
  have hr := one_le_r L hrk hN1
  -- the first stage
  obtain ⟨s, r1, z0, rQQ, m1, m1one, U, V, hQ, hVd, hUd, -, hb1, hb2, hb3, hc, he1, he2, he3, hg1, hh1, hh2, hh3,
    hh4, hex1⟩ := stage1x hstx L hdim hA hrk hN1
  obtain ⟨D₁⟩ := exists_coords (K := K) U V
  obtain ⟨DC⟩ := exists_adaptedC (K := K) (Csp L V)
  -- the second stage
  obtain ⟨s', r1', z0', rRR, m1', m1one', U₂, V₂, hQ₂, hV₂d, hU₂d, -, hb1₂, hb2₂, hb3₂, hc₂, hd₂, he1₂, he3₂, hg2,
    hUV₂, hh1', hh2', hh3', hh4', hex2⟩ := stage2x hstx L hdim hA hrk hN1 D₁ DC
  obtain ⟨D₂⟩ := exists_coords (K := K) U₂ V₂
  have hS2q : finrank K (S2 L D₁ V₂) ≤ D₁.q := by
    have h := Submodule.finrank_le (S2 L D₁ V₂)
    rwa [Module.finrank_fin_fun] at h
  obtain ⟨hT1, hT2⟩ := tilde_ineqs h3 L hdim hA hrk hr hQ D₁ DC D₂ hQ₂ hVd hc (hg1 D₁) hV₂d hc₂ (hg2 D₂)
  obtain ⟨hB1, hB2⟩ := bounds_ineqs h3 L hdim hA hrk hr hQ D₁ DC D₂ hQ₂ hV₂d hc₂ (hg2 D₂)
  -- E1–E3 and the Krylov inequalities
  have hE1a := five_N hst h3d L hdim hA hrk hN1
  have hE1b := five_N' hst h3d L hdim hA hrk hN1
  have hE2 := ineq_E2 h3d L hdim hA hrk hN1 hQ hc
  have hE3 := ineq_E3 h3d L hdim hA hrk hr hQ D₁ DC D₂ hQ₂ hc₂
  have hI := assemble hb1 hb2 hb3 he1 (ineq_v h3 L hdim hA hrk hN1 hQ hVd hc)
    (Ineq.ineq_vi h2 h3 L hdim hA hrk hN1) (Ineq.ineq_vii h2 h3 L hdim hA hrk hN1) (ineq_viii L D₁ DC he2)
    (ineq_N2 L hA hrk D₁ DC) hb1₂ hb2₂ hb3₂ he1₂ hB1 he3 he3₂ hT1 hT2 (ineq_si h3 L hdim hA hrk hN1 D₁ DC he2)
    (sii_ineq h3 hdim hA hrk hN1 D₁ DC D₂ hQ₂ hU₂d hd₂) hUd D₁.hq hS2q hB2
  -- the integer forcing
  obtain ⟨hn, hrQ, hrR, hrRp, hs, hs', hr1, hr1', hkt, hkt₂, hz0, hz0', hm1, hm1one, hm1', hm1one', -, -⟩ :=
    r9_int hI hE1a hE1b hE2 hE3 hh1 hh2 hh3 hh4 hh1' hh2' hh3' hh4' hr9 hN
  -- the dimensions of the compressions
  have hNQ : ncrkB L ≤ r + ncrkS (Qsp L) :=
    (lem_higher_id_2 K r c b L hA hrk).2.trans (Nat.add_le_add_left (min_le_left _ _) _)
  have hcomp : ncrkS (Qsp L) ≤ finrank K V + (b - finrank K U) := by
    refine Popcount.ncrk_le_of_hasComp _ ⟨U, V, fun X hX u hu => ?_, by rw [Fintype.card_fin]⟩
    obtain ⟨B, hB, rfl⟩ := hX
    exact hQ B hB u hu
  have hfU : finrank K U ≤ b := by
    have h := Submodule.finrank_le U
    rwa [Module.finrank_fin_fun] at h
  have hd1 := r9_dims1 hr9 hn hNQ hcomp hfU hVd hs hr1 hUd hrQ
  have hnc : ncrkS (L.map (R₂botLin D₁ DC)) ≤ finrank K V₂ + (DC.p' - finrank K U₂) := by
    have h := Span1.ncrk_le_transpose ((L.map (R₂botLin D₁ DC) : Submodule K _) :
      Set (Matrix (Fin DC.p') (Fin D₁.p') K))
    refine h.trans (Popcount.ncrk_le_of_hasComp _ ⟨U₂, V₂, fun X hX u hu => ?_, by rw [Fintype.card_fin]⟩)
    obtain ⟨Y, ⟨B, hB, rfl⟩, rfl⟩ := hX
    exact hQ₂ B hB u hu
  have hfU₂ : finrank K U₂ ≤ DC.p' := by
    have h := Submodule.finrank_le U₂
    rwa [Module.finrank_fin_fun] at h
  have hN2 := ineq_N2 L hA hrk D₁ DC
  have hd2 := r9_dims2 hN2 hn hr9 hkt hnc hfU₂ hV₂d hs' hr1' hU₂d hrRp
  -- the explicit data
  have ex1 := hex1 hz0 (hm1one.trans hm1.symm) (le_of_eq hr1.symm) (hkt.trans hr1.symm)
  have ex2 := hex2 hz0' (hm1one'.trans hm1'.symm) (le_of_eq hr1'.symm) (hkt₂.trans hr1'.symm)
  rw [hr1] at ex1
  rw [hr1'] at ex2
  exact ⟨U, V, D₁, DC, U₂, V₂, hQ, ex1, hUV₂, ex2, by rw [hn, hr9], hrQ, hrR, hd1.1, hd1.2, hkt, hrRp, hd2.1, hd2.2,
    hkt₂⟩

end

end R9
end KDV
