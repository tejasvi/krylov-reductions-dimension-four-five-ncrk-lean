# Formalization inventory

Paper: Tejasvi Singh Tomar, *Krylov Reductions, an Upper Bound Below 8/5 for 4-Dimensional Matrix Spaces, Bilinear
Syzygies, and Dimension-Five Non-Commutative Rank Bounds* (2026), Zenodo 10.5281/zenodo.25482901, aiXiv 2612.08208.

All theorems below depend only on `propext`, `Classical.choice` and `Quot.sound` (`lean/audit/AxiomsKDV.lean`).
"Premises" lists the named premises taken as hypotheses; the only one is `H_KCF` (`lean/KDV/Spec4.lean`), the
consequence of the Kronecker canonical form of a matrix pencil [Gan59, Ch. XII] used in the paper.

## 1. Main results

| Paper | Lean statement | Lean theorem | Premises |
|---|---|---|---|
| Theorem 1.1(1): `ncrk_F(L) = ncrk(L) ≤ (259/162) r` for `dim_F(L) ≤ 4`, every field | `stmt_thm_alpha4` | `KDV.thm_alpha4` | `H_KCF` |
| Theorem 1.1(1), consequences: `3/2 ≤ α_F(4) ≤ 259/162`, `M_{F,4}(5t) ≤ 8t − 1` (`t ≥ 1`) | `stmt_thm_alpha4_cons` | `KDV.thm_alpha4_cons` | `H_KCF` |
| Theorem 1.1(2) at `r ≤ 6`, `r = 8`, `r = 10`: `M_{F,4}(r) = ⌊3r/2⌋` | `stmt_thm_alpha4_exact_part` | `KDV.thm_alpha4_exact_part` | `H_KCF` |
| Theorem 1.1(2) at `r ∈ {7, 9, 12}`; the comparison with `M(r)` | (`stmt_thm_alpha4_exact`, stated) | — | not formalized |
| Theorem 1.2 (the three progressions) | (`stmt_thm_syzygy`, stated) | — | not formalized |
| Theorem 1.3(1): `dim Q(L) ≤ 2` or `dim R(L) ≤ 2` implies `ncrk(L) ≤ (3/2) r` | `stmt_thm_4d_span1` | `KDV.thm_4d_span1` | `H_KCF` |
| Theorem 1.3(2): `99 d_col(L) + 1782 N ≤ 1237 r`, `99 d_row(L) + 1782 N ≤ 1237 r` | `stmt_thm_4d_span2` | `KDV.thm_4d_span2` | `H_KCF` |
| Theorem 1.3(2), numerical remark `d_col(L) ≤ (170/99) r` at `N = (97/162) r` | — | — | not formalized |
| Theorem 1.4(1): `ncrk_F(L) = ncrk(L) ≤ (6385/3564) r` for `dim_F(L) ≤ 5`, every field | `stmt_thm_alpha5` | `KDV.thm_alpha5` | `H_KCF` |
| Theorem 1.4(1), consequences, and Theorem 1.4(2) | `stmt_thm_alpha5_cons` | `KDV.thm_alpha5_cons` | `H_KCF` |

The statement `stmt_thm_alpha4_exact_part` is in `lean/KDV/Spec7.lean`; the others are in `lean/KDV/Spec.lean`.
The final remark of Theorem 1.1(1) (`3/2 ≤ α_F(4)`) uses the exactness part of [Tom26c, Theorem 1.4(2)], which is in
the included MLNC record.

## 2. Residual compression and the two-stage Krylov reduction

| Paper | Lean statement | Lean theorem | Premises |
|---|---|---|---|
| Lemma 2.1 (residual compression, every `m`) | `stmt_lem_residual` (`Spec2.lean`) | `KDV.lem_residual` | none |
| Lemma 2.2(2): a compression `(p, q)` of `Q'` with `p + 2q ≤ 2 r_Q − r_{Q_Q}` (standalone `Q'`, `dim ≤ 3`) | `stmt_krylov_comp` (`Spec4.lean`) | `KDV.krylov_comp` | `H_KCF` |
| Lemma 2.2(3), last assertion: `ncrk(L) ≤ (8/5) r` for `dim_F(L) ≤ 4`, every field | `stmt_eight_fifths` (`Spec4.lean`) | `KDV.eight_fifths` | `H_KCF` |
| Lemmas 2.2(1)–(3), 2.3(2)–(3) for one stage: the terminal parameters `s, r₁, z₀, r_{Q_Q}`, the compression, `crk(Q₁₂) = s`, `k_t = d_col(R₁) = crk(R₁) ≤ r₁`, the `z₀`-elimination bound and the row-span bound | `stmt_stage` (`Spec6.lean`) | `KDV.krylov_stage` | `H_KCF` |
| Lemmas 2.2(3) and 2.3(1)–(5) for the two-stage reduction: integer parameters satisfying inequalities (i)–(xvii) of the proof of Theorem 1.1(1) and (i), (ii), (xiii), (xiv) of the proof of Theorem 1.3(2), and `d_col(L) ≤ r + d_col(R)` | `stmt_krylov_params` (`Spec5.lean`) | `KDV.krylov_params` | `H_KCF` |

Lemmas 2.2 and 2.3 are formalized in the form in which the proofs of Theorems 1.1(1) and 1.3(2) use them (the
parameters and their inequalities), not as the block-matrix normal forms displayed in their statements. The bound
`r_{Q_Q} ≤ m₁^{(1)*} + z₀*` of Lemma 2.2(2), the intermediate bounds `2N ≤ 3 r_R − k_t`, `N ≤ k_t + r − p_Q^*` of
Lemma 2.2(3) and `2N ≤ 3(r − r_Q + k'_R − s'_R)` of Lemma 2.3(4), which the proofs of the theorems do not use, are not
stated separately.

The weighted sums of the proofs of Theorems 1.1(1), 1.3(2) and 1.4(1), with the paper's exact weights, are checked in
`lean/KDV/LP.lean`.

## 3. Bilinear syzygies and small ranks

| Paper | Status |
|---|---|
| Proposition 3.1 (bilinear syzygy lemma) | not formalized |
| Theorem 1.2 and Theorem 1.1(2) at `r ∈ {7, 9, 12}` | not formalized |

## 4. Results of [Tom26c] used by the paper

| [Tom26c] | Lean | Premises |
|---|---|---|
| Theorem 1.4(1): `ncrk = crk` in dimension `≤ 2` (over an algebraically closed field) | `H_dim2` (`Spec3.lean`), `KDV.dim2_of_kcf` | `H_KCF` |
| Theorem 1.4(2), upper bound `ncrk ≤ ⌊3 crk/2⌋` in dimension `≤ 3` | `stmt_dim3_ub` (`Spec3.lean`), `KDV.dim3_ub` | `H_KCF` |
| Theorem 1.4(3): `d_col, d_row ≤ 3(2 crk − ncrk)` in dimension `≤ 3` | `H_span3` (`Spec3.lean`), `KDV.span3_of_kcf` | `H_KCF` |
| Lemma 2.1 (field invariance), Lemma 3.1, Theorem 1.4(2) exactness, Theorem 1.1(2) rank values, and the bound `ncrk ≤ 2r − s_2(r)` (recalled in [Tom26c] from its predecessor) | included MLNC record (`lean/MLNC/`) | none |

## References
- [Gan59] F. R. Gantmacher, *The Theory of Matrices*, Vol. II, Chelsea, 1959.
- [Tom26c] T. S. Tomar, *Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and Tightness
  of the Multilinear Partition-Rank Constant 2^d*, 2026, Zenodo 10.5281/zenodo.25458155.
