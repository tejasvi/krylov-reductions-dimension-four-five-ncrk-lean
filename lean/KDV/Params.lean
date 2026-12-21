import KDV.ParamsApp

/-!
# The parameters of the Krylov reduction (`stmt_krylov_params`)

For a normalized space `L` (`dim L ≤ 4`, all ranks `≤ r`, `diag(I_r, 0) ∈ L`) over an algebraically closed field with
`r < 2N`, `N = ncrk(L) − r`, the two Krylov stages (`stage1`, `stage2`, from the stage interface `stmt_stage`) give
the parameters, and the inequalities of `KrylovIneqs` come from:

* (i)–(iv), (xiv): the first stage; (v): `Stage1.ineq_v`; (vi), (vii): `Ineq.ineq_vi`, `Ineq.ineq_vii`;
  (viii): `Stage1.ineq_viii`; (s-i): `Stage1.ineq_si`;
* (ix)–(xii), (xv): the second stage with `N − k_Q ≤ ncrk R₂bot` (`Stage1.ineq_N2`); (s-xiii): `k_R' ≤ q₁ ≤ r_Q − s_Q`;
* (xiii), (s-xiv): `bounds_ineqs`; (xvi), (xvii): `tilde_ineqs`; (s-ii): `sii_ineq`;
* `d_col(L) ≤ r + d_col R(L)`: `Stage1.ineq_col`.
-/

namespace KDV.Params

open Matrix Module MLNC KDV.Residual KDV.EightFifths KDV.Alpha5 KDV.ResBounds KDV.Stage1

/-- The arithmetic of the assembly: the facts from the two stages and Lemma 2.3 give `KrylovIneqs`. -/
theorem assemble {n r rQ rR dQ dR dcR rQQ rRR s s' r1 r1' kt kt₂ rRp z0 z0' n2 b fU q₁ : ℕ}
    (hb1 : n ≤ r + rQ + rQQ) (hb2 : n ≤ r + rQ + r1) (hb3 : rQQ + r1 ≤ s) (he1 : kt ≤ r1)
    (i5 : 3 * ((n : ℤ) - r) + dQ + 6 * rR + 5 * s - r1 - 5 * kt ≤ 6 * r)
    (i6 : 3 * ((n : ℤ) - r) + dR + 6 * rR + 12 * rQ - 5 * dQ ≤ 7 * r)
    (i7 : 3 * ((n : ℤ) - r) + dQ + 6 * rQ + 12 * rR - 5 * dR ≤ 7 * r)
    (i8 : rRp + kt ≤ rR) (hN2 : (n : ℤ) - r ≤ kt + n2) (hb1₂ : n2 ≤ rRp + rRR) (hb2₂ : n2 ≤ rRp + r1')
    (hb3₂ : rRR + r1' ≤ s') (he1₂ : kt₂ ≤ r1')
    (hB1 : 3 * ((n : ℤ) - r) + dR + 6 * rQ + 5 * s' - r1' - 5 * kt₂ ≤ 6 * r)
    (he3 : n + z0 + kt ≤ r + rQ + s) (he3₂ : n2 + z0' + kt₂ ≤ rRp + s')
    (hT1 : 3 * ((n : ℤ) - r) + 3 * s + 4 * s' + kt + 3 * kt₂ - 3 * r1 - 5 * r1' - z0' ≤ 3 * r)
    (hT2 : 3 * ((n : ℤ) - r) + 4 * s + 3 * s' + 3 * kt + kt₂ - 5 * r1 - 3 * r1' - z0 ≤ 3 * r)
    (i18 : (dcR : ℤ) + 3 * ((n : ℤ) - r) + 2 * kt ≤ 6 * rR)
    (hS : (dcR : ℤ) - 4 * kt - 4 * rRp - 2 * s' + 3 * ((n : ℤ) - r) ≤ 0)
    (hUd : b - fU + s ≤ rQ) (hq₁ : fU + q₁ = b) (hS2q : kt₂ ≤ q₁)
    (hB2 : 3 * ((n : ℤ) - r) + kt + 6 * rQ + 7 * s' - 2 * r1' - 3 * kt₂ - z0' ≤ 6 * r) :
    KrylovIneqs ((n : ℤ) - r) r rQ rR dQ dR dcR rQQ rRR s s' r1 r1' kt kt₂ rRp z0 z0' := by
  unfold KrylovIneqs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The Krylov parameters** from the stage interface, `[Tom26c, Theorem 1.4(1)]` and `[Tom26c, Theorem 1.4(3)]`. -/
theorem krylov_params_of_stage (hst : stmt_stage) (h2 : H_dim2) (h3 : H_span3) : stmt_krylov_params := by
  intro K _ _ r c b L hdim hA hrk N hlt
  have hN : r + 1 ≤ ncrkB L := by
    have hNdef : N = (ncrkB L : ℤ) - r := rfl
    omega
  have hr := one_le_r L hrk hN
  -- the first stage
  obtain ⟨s, r1, z0, rQQ, U, V, hQ, hVd, hUd, -, hb1, hb2, hb3, hc, he1, he2, he3, hg1⟩ :=
    stage1 hst L hdim hA hrk hN
  obtain ⟨D₁⟩ := exists_coords (K := K) U V
  obtain ⟨DC⟩ := exists_adaptedC (K := K) (Csp L V)
  -- the second stage
  obtain ⟨s', r1', z0', rRR, U₂, V₂, hQ₂, hV₂d, hU₂d, -, hb1₂, hb2₂, hb3₂, hc₂, hd₂, he1₂, he3₂, hg2⟩ :=
    stage2 hst L hdim hA hrk hN D₁ DC
  obtain ⟨D₂⟩ := exists_coords (K := K) U₂ V₂
  have hS2q : finrank K (S2 L D₁ V₂) ≤ D₁.q := by
    have h := Submodule.finrank_le (S2 L D₁ V₂)
    rwa [Module.finrank_fin_fun] at h
  obtain ⟨hT1, hT2⟩ := tilde_ineqs h3 L hdim hA hrk hr hQ D₁ DC D₂ hQ₂ hVd hc (hg1 D₁) hV₂d hc₂ (hg2 D₂)
  obtain ⟨hB1, hB2⟩ := bounds_ineqs h3 L hdim hA hrk hr hQ D₁ DC D₂ hQ₂ hV₂d hc₂ (hg2 D₂)
  refine ⟨crk (Qsp L), crk (Rsp L), dcol (Qsp L), drow (Rsp L), dcol (Rsp L), rQQ, rRR, s, s', r1, r1',
    finrank K (Csp L V), finrank K (S2 L D₁ V₂), crk (L.map (R₂botLin D₁ DC)), z0, z0', ?_, ineq_col L hA hrk⟩
  exact assemble hb1 hb2 hb3 he1 (ineq_v h3 L hdim hA hrk hN hQ hVd hc) (Ineq.ineq_vi h2 h3 L hdim hA hrk hN)
    (Ineq.ineq_vii h2 h3 L hdim hA hrk hN) (ineq_viii L D₁ DC he2) (ineq_N2 L hA hrk D₁ DC) hb1₂ hb2₂ hb3₂
    he1₂ hB1 he3 he3₂ hT1 hT2 (ineq_si h3 L hdim hA hrk hN D₁ DC he2)
    (sii_ineq h3 hdim hA hrk hN D₁ DC D₂ hQ₂ hU₂d hd₂) hUd D₁.hq hS2q hB2

end KDV.Params
