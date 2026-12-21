# Formalization inventory

Paper: Tejasvi Singh Tomar, *Krylov Reductions, an Upper Bound Below 8/5 for 4-Dimensional Matrix Spaces, Bilinear
Syzygies, and Dimension-Five Non-Commutative Rank Bounds* (2026), Zenodo 10.5281/zenodo.25482901, aiXiv 2612.08208.

All theorems below depend only on `propext`, `Classical.choice` and `Quot.sound` (`lean/audit/AxiomsKDV.lean`), and
none takes a hypothesis: there is no named premise. Each theorem is checked against its statement in
`lean/audit/AxiomsKDV.lean`.

## 0. The Kronecker reduction of the singular part of a matrix pencil

| Result | Lean statement | Lean theorem |
|---|---|---|
| Over every infinite field, a pencil `x M₁ + y M₂` is strictly equivalent to `diag(A, ⊕ᵢ L_{εᵢ}, 0)` with `x₀ A₁ + y₀ A₂` of full column rank for some `x₀, y₀` and `εᵢ ≥ 1` [Gan59, Ch. XII] | `H_KCF'` (`SpecK.lean`) | `KDV.kcf_inf` |
| The same over algebraically closed fields: the form used by the paper | `H_KCF` (`Spec4.lean`) | `KDV.kcf` |

The statement is false over finite fields (for example the diagonal pencil of the `q + 1` linear forms over `F_q`).
The proof follows the reduction of the singular part in [Gan59, Ch. XII] via block-Toeplitz matrices whose
kernels are the polynomial kernel vectors of each degree (`toep`, `SpecK.lean`): a kernel vector of minimal degree
`ε ≥ 1` splits off `L_ε` (`stmt_kcf_min`, `stmt_kcf_split`); a pencil without polynomial kernel vectors has full column
rank at some point (`stmt_kcf_gen`, the only step that uses that the field is infinite).

## 1. Main results

| Paper | Lean statement | Lean theorem |
|---|---|---|
| Theorem 1.1(1): `ncrk_F(L) = ncrk(L) ≤ (259/162) r` for `dim_F(L) ≤ 4`, every field | `stmt_thm_alpha4` | `KDV.thm_alpha4` |
| Theorem 1.1(1), consequences: `3/2 ≤ α_F(4) ≤ 259/162`, `M_{F,4}(5t) ≤ 8t − 1` (`t ≥ 1`) | `stmt_thm_alpha4_cons` | `KDV.thm_alpha4_cons` |
| Theorem 1.1(2) at `r ≤ 6`, `r = 8`, `r = 10`: `M_{F,4}(r) = ⌊3r/2⌋` | `stmt_thm_alpha4_exact_part` (`Spec7.lean`) | `KDV.thm_alpha4_exact_part` |
| Theorem 1.1(2) at every listed `r` except `r = 9`, i.e. `r ≤ 8`, `r = 10`, `r = 12` | `stmt_thm_alpha4_exact_ne9` (`Spec9.lean`) | `KDV.thm_alpha4_exact_ne9` |
| Theorem 1.1(2) at `r = 12`: `M_{F,4}(12) = 18` | `Syz.stmt_thm_alpha4_exact_12` (`SpecSyz.lean`) | `KDV.thm_alpha4_exact_12` |
| Theorem 1.1(2) in full: `M_{F,4}(r) = ⌊3r/2⌋` for `r ≤ 10` and `r = 12` (including `r = 9`, by the case analysis of the proof) | `stmt_thm_alpha4_exact` | `KDV.thm_alpha4_exact` |
| Theorem 1.1(2), the comparison: `M_{F,4}(r) < M(r)` for `r ∈ {6, 7, 8, 9, 10, 12}` and `M_{F,4}(12) ≤ M(12) − 2`, with `M(r) = max_{crk(L) = r} ncrk(L)` over `F` (no bound on `dim L`) | `stmt_mr_comparison` (`SpecMr.lean`) | `KDV.mr_comparison` |
| `M(r)` is a maximum (the set of values is bounded) | `stmt_mf_bddAbove` (`SpecMr.lean`) | `KDV.mf_bddAbove` |
| Witnesses over every field with `(crk, ncrk) = (6, 10), (7, 11), (8, 13), (9, 14), (10, 16), (12, 20)` (direct sums of `X(2, 5)` with itself and with `3`-dimensional spaces attaining `⌊3r/2⌋`) | `stmt_witness_table` (`SpecMr.lean`) | `KDV.witness_table` |
| `M(6) ≥ 10`, `M(7) ≥ 11`, `M(8) ≥ 13`, `M(9) ≥ 14`, `M(10) ≥ 16`, `M(12) ≥ 20` | `stmt_mf_lower` (`SpecMr.lean`) | `KDV.mf_lower` |
| Theorem 1.2 (the three progressions) | `stmt_thm_syzygy` | `KDV.thm_syzygy` |
| Theorem 1.3(1): `dim Q(L) ≤ 2` or `dim R(L) ≤ 2` implies `ncrk(L) ≤ (3/2) r` | `stmt_thm_4d_span1` | `KDV.thm_4d_span1` |
| Theorem 1.3(2): `99 d_col(L) + 1782 N ≤ 1237 r`, `99 d_row(L) + 1782 N ≤ 1237 r` | `stmt_thm_4d_span2` | `KDV.thm_4d_span2` |
| Theorem 1.3(2), remark: `d_col(L), d_row(L) ≤ (170/99) r` at `N = (97/162) r` | `stmt_thm_4d_span2_remark` (`Spec8.lean`) | `KDV.thm_4d_span2_remark` |
| Theorem 1.4(1): `ncrk_F(L) = ncrk(L) ≤ (6385/3564) r` for `dim_F(L) ≤ 5`, every field | `stmt_thm_alpha5` | `KDV.thm_alpha5` |
| Theorem 1.4(1), consequences, and Theorem 1.4(2) | `stmt_thm_alpha5_cons` | `KDV.thm_alpha5_cons` |

The rank `r = 9` is proved along the paper's argument, except that its Subcase I is excluded by the integer inequalities
of Lemma 2.3(4): the integer parameters of the two-stage reduction are forced (`R9Int.lean`), both Krylov stages are
then in the case `k = r₁ = 1` of Proposition 3.1 with no zero columns, and the case analysis on `r_top` and `v₅` gives
in each of five branches one of four compressions of size `13` after invertible row and column operations
(`SpecR9.lean`: `stmt_r9_frame`, `stmt_r9_branch`, `stmt_r9_comp`, combined in `stmt_r9_struct`). The Lean proof treats
the clearing steps as general invertible row and column operations. `M(r)` is taken over the field `F`; it is at most
the maximum over all fields and formats, so the comparison implies the one over all fields.

## 2. Residual compression and the two-stage Krylov reduction

| Paper | Lean statement | Lean theorem |
|---|---|---|
| Lemma 2.1 (residual compression, every `m`) | `stmt_lem_residual` (`Spec2.lean`) | `KDV.lem_residual` |
| Lemma 2.2(2): a compression `(p, q)` of `Q'` with `p + 2q ≤ 2 r_Q − r_{Q_Q}` (standalone `Q'`, `dim ≤ 3`) | `stmt_krylov_comp` (`Spec4.lean`) | `KDV.krylov_comp` |
| Lemma 2.2(3), last assertion: `ncrk(L) ≤ (8/5) r` for `dim_F(L) ≤ 4`, every field | `stmt_eight_fifths` (`Spec4.lean`) | `KDV.eight_fifths` |
| Lemma 2.2(1), the block normal form of `Q` (for every spanning triple with linearly independent `Q`-parts and `rank Q(B₀) = crk Q(L) ≥ 1`) | `NF.stmt_lem22_normal_form` (`SpecNF.lean`) | `KDV.lem22_normal_form` |
| Lemma 2.2(3), the row form of `R` (zero lower-left block, `R_{2,bot} Q₂₁ = 0`, `k_t = crk(R₁) = d_col(R₁) = ncrk(R₁) ≤ r₁*`) | `NF.stmt_lem22_row_form` (`SpecNF.lean`) | `KDV.lem22_row_form` |
| Lemma 2.2(1) and (3) for every spanning triple (also `dim Q(L) ≤ 2`) | `NF.stmt_lem22_normal_form_gen`, `NF.stmt_lem22_row_form_gen` (`SpecNFGen.lean`) | `KDV.lem22_normal_form_gen`, `KDV.lem22_row_form_gen` |
| Lemma 2.3, the block normal form of the second stage (`W₂ R_{2,bot} U⁻¹` block triangular with `R_{2b,bot,2}ᵀ` in the form of Lemma 2.2(1), `q′* + s′_R = r′_R`) and part (1) (`Q_{2b,1} W′ = (Q_{2b,1L} \| 0)`, `k′_R = crk = d_row = ncrk(Q_{2b,1}) ≤ min(r′_{1R}, q*_Q)`, `R_{2a,bot,1} Q_{2a,1R} = 0`), for independent `R_{2,bot}(B′_i)` | `NF.stmt_lem23_normal_form` (`SpecNF23.lean`) | `KDV.lem23_normal_form` |
| Lemma 2.3, the same for every spanning triple (also `dim R_{2,bot} ≤ 2`) | `NF.stmt_lem23_normal_form_gen` (`SpecNF23Gen.lean`) | `KDV.lem23_normal_form_gen` |
| Lemma 2.3, `r′_R ≥ 1` when `N > r/2` | `NF.stmt_lem23_rR_pos` (`SpecNF23.lean`) | `KDV.lem23_rR_pos` |
| Lemmas 2.2(1)–(3), 2.3(2)–(3) for one stage: the terminal parameters `s, r₁, z₀, r_{Q_Q}`, the compression, `crk(Q₁₂) = s`, `k_t = d_col(R₁) = crk(R₁) ≤ r₁`, the `z₀`-elimination bound and the row-span bound | `stmt_stage` (`Spec6.lean`) | `KDV.krylov_stage` |
| Lemmas 2.2(3) and 2.3(1)–(5) for the two-stage reduction: integer parameters satisfying inequalities (i)–(xvii) of the proof of Theorem 1.1(1) and (i), (ii), (xiii), (xiv) of the proof of Theorem 1.3(2), and `d_col(L) ≤ r + d_col(R)` | `stmt_krylov_params` (`Spec5.lean`) | `KDV.krylov_params` |

Lemmas 2.2 and 2.3 are formalized in the form in which the proofs of Theorems 1.1(1) and 1.3(2) use them (the parameters
and their inequalities). In addition, the block normal forms displayed in Lemmas 2.2 and 2.3 are formalized in the
generality of the paper: Lemma 2.2(1) and (3) (`KDV.lem22_normal_form`, `KDV.lem22_row_form` under `dim Q(L) = 3`, and
`KDV.lem22_normal_form_gen`, `KDV.lem22_row_form_gen` for every spanning triple, which covers the lemma's statement for
standalone spaces of dimension `≤ 3`), the second-stage form of Lemma 2.3 with the matrix form of its part (1)
(`KDV.lem23_normal_form`, and `KDV.lem23_normal_form_gen` including `dim R_{2,bot} ≤ 2`), and its assertion `r′_R ≥ 1`
(`KDV.lem23_rR_pos`); the paper's other standing hypotheses are not needed. Not formalized are the matrix-level
assertions of Lemma 2.3(2)–(5) about the auxiliary spaces `N_BIG` and `Ñ` and the bounds on `d_row(R_{1,top})` and
`d_col(Q_{2b,1L})` (their integer consequences are part of `KrylovIneqs` and `stmt_krylov_params_ext`). The bound
`r_{Q_Q} ≤ m₁^{(1)*} + z₀*` of Lemma 2.2(2) and the bound `2N ≤ 3(r − r_Q + k'_R − s'_R)` of Lemma 2.3(4) are part of
`stmt_krylov_params_ext` (§3), used for Theorem 1.2; the intermediate bounds `2N ≤ 3 r_R − k_t` and
`N ≤ k_t + r − p_Q^*` of Lemma 2.2(3), which the proofs of the theorems do not use, are not stated separately, and
neither are the matrix-level assertions of Lemma 2.2(3) about the residual matrix `ℳ = (P₂₁ Q₂₁; R₁ 0)` (its `crk` and
`d_col` bounds; their integer consequences are part of `KrylovIneqs`).

The weighted sums of the proofs of Theorems 1.1(1), 1.3(2) and 1.4(1), with the paper's exact weights, are checked in
`lean/KDV/LP.lean`.

## 3. Bilinear syzygies and small ranks

| Paper | Lean statement | Lean theorem |
|---|---|---|
| Proposition 3.1 (bilinear syzygy lemma) in the case used by the proof of Theorem 1.2 (both Krylov stages consist of blocks `L₁` only, no zero columns, `k = r₁ ≥ 1` on both stages): `N ≤ r − s_Q − s'_R` | `Syz.stmt_prop31` (`SpecSyz.lean`) | `KDV.prop31` |
| Lemmas 2.2 and 2.3 with the additional parameters used by the proof of Theorem 1.2 (block counts, `r_{Q_Q} ≤ m₁⁽¹⁾ + z₀`, the bounds `2N ≤ 3(r − r_R + k_Q − s_Q)`, `2N ≤ 3(r − r_Q + k'_R − s'_R)`, `5N ≤ 3r ± 3(r_Q − r_R)`) | `Syz.stmt_krylov_params_ext` (`SpecSyz.lean`) | `KDV.krylov_params_ext` |
| Proposition 3.1 in the generality of the paper (both stages of blocks `L_{ε_i}` and zero columns, `k = r₁` on both stages, `r < 2N`): `N ≤ r − s_Q − s'_R` | `SyzGen.stmt_prop31_gen` (`SpecSyzGen.lean`) | `KDV.prop31_gen` |
| Lemmas 2.2 and 2.3 with the additional parameters, in the same generality | `SyzGen.stmt_krylov_params_ext_gen` (`SpecSyzGen.lean`) | `KDV.krylov_params_ext_gen` |

The statements `stmt_prop31` and `stmt_prop31_gen` are phrased for a matrix space `L` with the two compressions of
the two-stage reduction and the explicit stage data (`StageExplicit`, `StageExplicitGen`); they use definitions from the
proof modules (the residual coordinates `Residual.Coords`, `Stage1.Csp`, `Stage1.AdaptedC` and the pair spaces
`Params.pr1`, `Params.pr2` of the two stages). `stmt_prop31_gen` assumes `r < 2N`, the standing hypothesis of the
paper's Lemma 2.3, under which Proposition 3.1 is applied. The decomposition `P = D W₁ + A₁ R°` is proved as a step
(`SyzGen.stmt_decomp_gen`) but is not among the listed theorems, and the equality `ncrk(Ñ) = k_Q + k'_R` of the
paper's statement is not stated separately.

## 4. [Tom26c, Theorem 1.4]

| [Tom26c] | Lean statement | Lean theorem |
|---|---|---|
| Theorem 1.4(1): `ncrk = crk` in dimension `≤ 2` over every field; `α_F(1) = α_F(2) = 1` | `stmt_p3_dim2` (`SpecP3.lean`) | `KDV.p3_dim2` |
| — over an algebraically closed field (the form used by the paper) | `H_dim2` (`Spec3.lean`) | `KDV.dim2` |
| Theorem 1.4(2): `ncrk ≤ ⌊3 crk/2⌋` in dimension `≤ 3` over every field, exact for every `r`; `α_F(3) = 3/2` | `stmt_p3_dim3_full` (`SpecP3S.lean`) | `KDV.p3_dim3_full` |
| — upper bound over an algebraically closed field | `stmt_dim3_ub` (`Spec3.lean`) | `KDV.dim3_ub` |
| Theorem 1.4(3): `d_col, d_row ≤ 3(2 crk − ncrk)` in dimension `≤ 3`, over an algebraically closed field | `stmt_p3_span3` (`SpecP3.lean`), part of `stmt_p3_span3_full` | `KDV.p3_span3_full` (first component) |
| — the same statement (the form used by the paper) | `H_span3` (`Spec3.lean`) | `KDV.span3` |
| Theorem 1.4(3), sharpness clause (equality in every characteristic for `crk ∈ {1, 2, 3}`, with `ncrk > crk` for `crk ≥ 2`; column and row versions), and the bundle | `stmt_p3_span3_sharp`, `stmt_p3_span3_sharp_row`, `stmt_p3_span3_full` (`SpecP3S.lean`) | `KDV.p3_span3_full` |
| Theorem 1.4(4): `α_F(4) ≤ 5/3`; `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 1/(3·2^{m−4})` (`m ≥ 4`); `ncrk ≤ 9` at `crk = 6`, `dim ≤ 4` (exact); `X(2, 5)` | `stmt_p3_dim4` (`SpecP3.lean`) | `KDV.p3_dim4` |
| Lemma 2.1 (field invariance), Lemma 3.1, Theorem 1.4(2) exactness, Theorem 1.1(2) rank values, and the bound `ncrk ≤ 2r − s_2(r)` (recalled in [Tom26c] from its predecessor) | included MLNC record (`lean/MLNC/`) | — |

## 5. [Tom26d, Theorem 1.1]

| [Tom26d] | Lean statement | Lean theorem |
|---|---|---|
| Theorem 1.1(1): `ncrk_F(L) = ncrk(L) ≤ (160/97) r` for `dim_F(L) ≤ 4`, every field; `3/2 ≤ α_F(4) ≤ 160/97`; `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 34/(97·2^{m−4})` (`m ≥ 4`) | `stmt_p4_thm11_1` (`SpecP4.lean`) | `KDV.p4_thm11_1` |
| Theorem 1.1(2): `M_{F,4}(r) = ⌊3r/2⌋` for `r ≤ 8`; `M_{F,4}(11) ≤ 17`; `M_{F,4}(12) ≤ 19` | `stmt_p4_thm11_2` (`SpecP4.lean`) | `KDV.p4_thm11_2` |
| Theorem 1.1(2), the parenthetical comparison with the unconstrained lower bound `M(12) ≥ 20` | `stmt_mf_lower` (`SpecMr.lean`) | `KDV.mf_lower` |

Both follow from Theorems 1.1(1), 1.1(2) and 1.4 of the paper (`259/162 < 160/97`; `743/(3564 · 2^{m−5}) ≥
34/(97 · 2^{m−4})`; `⌊259 · 11/162⌋ = 17`; `M_{F,4}(12) = 18`).

## References
- [Gan59] F. R. Gantmacher, *The Theory of Matrices*, Vol. II, Chelsea, 1959.
- [Tom26d] T. S. Tomar, *Improving the 5/3 Bound for 4-Dimensional Matrix Spaces, Rank-4 Rigidity, and Sharper
  Finite-Field Multilinear Partition-Rank Bounds*, 2026, Zenodo 10.5281/zenodo.25468760.
- [Tom26c] T. S. Tomar, *Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and Tightness
  of the Multilinear Partition-Rank Constant 2^d*, 2026, Zenodo 10.5281/zenodo.25458155.
