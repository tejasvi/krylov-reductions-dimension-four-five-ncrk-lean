# Lean 4 formalization of "Krylov Reductions, an Upper Bound Below 8/5 for 4-Dimensional Matrix Spaces, Bilinear Syzygies, and Dimension-Five Non-Commutative Rank Bounds"

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of results of the paper above (Tejasvi Singh Tomar, 2026; Zenodo
10.5281/zenodo.25482901; aiXiv 2612.08208): sixty-three Lean theorems covering Theorems 1.1, 1.2, 1.3 and 1.4 of the
paper (Theorem 1.1 in full, including the comparison with `M(r)` in part (2)), Lemmas 2.1, 2.2 and 2.3 and Proposition
3.1 with all their assertions (see `FORMALIZATION.md`, §6), the reduction of the singular part of a matrix pencil (the
consequence of the Kronecker canonical form that the paper uses), Theorem 1.4 of [Tom26c] in full, and Theorem 1.1 of
[Tom26d] in full. Every proof uses **no extra axiom**, no `sorry`, no `axiom`, and no `native_decide` — depending only
on `propext`, `Classical.choice`, and `Quot.sound` — and **no theorem rests on a named premise**.

**Changes from version 6:** Proposition 3.1 is now also stated in the coordinates of the normal forms of Lemmas 2.2 and
2.3, with the paper's blocks `Q_{2b,1L}` and `R_{1,top}`, for every normal form (`KDV.prop31_nf`), so that every
assertion of Lemmas 2.2, 2.3 and Proposition 3.1 is stated in those coordinates; `FORMALIZATION.md`, §6 no longer lists
an assertion stated in a different form.

**Changes from version 5:** every assertion of Lemmas 2.1–2.3 and Proposition 3.1 is now stated (one part in a different
form). Added are: for Lemma 2.1, the four properties of the residual submatrix `(P₂₁ Q₂₁; R₁ 0)` itself, for every
compression of `Q(L)`, and its two `α`-bounds (`KDV.lem21_residual_explicit`, `KDV.lem21_alpha_Q`, `KDV.lem21_alpha_R`);
the Krylov-space step of Lemma 2.2(2) (`KDV.krylov_kernel`), and its chain `dim ker(M*) = s* − r₁* ≥ dim 𝒦 ≥ r_{Q_Q}`
for the terminal pencil of every normal form of Lemmas 2.2 and 2.3, for both stages, with `𝒦` computed in the
normal-form coordinates (`KDV.lem22_krylov_nf`, `KDV.lem23_krylov_nf`); the matrix-level assertions of Lemma 2.2(3) for
the residual matrix `ℳ = (P₂₁ Q₂₁; R₁ 0)` of the first stage (its `crk` and `d_col` bounds, and `2N ≤ 3 r_R − k_t`, `N ≤
k_t + r − p_Q*`; `KDV.lem22_residual`) and of Lemma 2.3(3)–(5) (the bounds on `d_row(R_{1,top})` and `d_col(Q_{2b,1L})`,
`KDV.lem23_span`; the auxiliary spaces `𝒩_BIG` and `𝒩̃`, `KDV.lem23_matrix`); the numerical assertions of Lemmas 2.2 and
2.3 for every normal form, previously stated only as the existence of integer parameters (`KDV.lem22_rQQ`,
`KDV.lem22_residual_ext`, `KDV.lem23_rRp`, `KDV.lem23_z0`, `KDV.lem23_dcolR`, `KDV.lem23_cons`); and, for Proposition
3.1, the equality `ncrk(Ñ) = r_{1Q} + r′_{1R}` (`KDV.prop31_ncrk_eq`), the bound `ncrk(𝒩_BIG) ≤ a + r_{1Q} + r′_{1R}`
(`KDV.prop31_nbig_le`), and the decomposition, for the explicit-coordinate matrices (`KDV.prop31_decomp`) and for `L`
itself (`KDV.prop31_decomp_L`).

**Changes from version 4:** added are the block normal form displayed in Lemma 2.3, with its part (1) and its assertion
`r′_R ≥ 1` (`KDV.lem23_normal_form`, `KDV.lem23_rR_pos`), and the normal forms of Lemmas 2.2 and 2.3 for every spanning
triple, that is, also when `dim Q(L) ≤ 2` or `dim R_{2,bot} ≤ 2` (`KDV.lem22_normal_form_gen`, `KDV.lem22_row_form_gen`,
`KDV.lem23_normal_form_gen`).

**Changes from version 3:** Theorem 1.1(2) is now formalized in full: the rank `r = 9` (`M_{F,4}(9) = 13`, by the case
analysis of the proof) and the comparison with the unconstrained maximum `M(r)` (`KDV.mr_comparison`, with explicit
witnesses over every field, `KDV.witness_table`). Added are also Proposition 3.1 in the generality of the paper
(`KDV.prop31_gen`), with the additional parameters of Lemmas 2.2 and 2.3 in the same generality
(`KDV.krylov_params_ext_gen`), the block normal forms of Lemma 2.2(1) and (3) (`KDV.lem22_normal_form`,
`KDV.lem22_row_form`), and the comparison `M(12) ≥ 20` of [Tom26d, Theorem 1.1(2)] (`KDV.mf_lower`).

**Changes from version 2:** added are Theorem 1.2, Theorem 1.1(2) at `r = 7` and `r = 12`, Proposition 3.1 in the case
used by the proof of Theorem 1.2, the sharpness clause of [Tom26c, Theorem 1.4(3)], and [Tom26d, Theorem 1.1].

**Changes from version 1:** the named premise `H_KCF` of version 1 is now proved (`KDV.kcf`, from the reduction
over every infinite field `KDV.kcf_inf`), so no theorem takes a hypothesis; added are the remark after Theorem 1.3(2)
and [Tom26c, Theorem 1.4] (parts (1), (2), (4) over every field, part (3) over an algebraically closed field).

The formalized results are:
- **The Kronecker reduction of the singular part of a matrix pencil** [Gan59, Ch. XII] over every infinite field
  (`KDV.kcf_inf : H_KCF'`): after invertible row and column operations, a pencil `x M₁ + y M₂` is block diagonal,
  with a part that has full column rank at some point, a direct sum of right-singular blocks `L_ε` (`ε ≥ 1`), and a
  zero block; in particular the statement `H_KCF` of this form over algebraically closed fields that the paper uses
  (`KDV.kcf`). (The statement is false over finite fields.)
- **Theorem 1.1(1):** `ncrk_F(L) = ncrk(L) ≤ (259/162) crk(L)` for every linear matrix space `L` with
  `dim_F(L) ≤ 4` over every field `F`; and its consequences `3/2 ≤ α_F(4) ≤ 259/162` and `M_{F,4}(5t) ≤ 8t − 1`
  for `t ≥ 1`;
- **Theorem 1.1(2)** in full: `M_{F,4}(r) = ⌊3r/2⌋` for `r ∈ {0, 1, …, 10, 12}` over every field
  (`KDV.thm_alpha4_exact`; `M_{F,4}(9) = 13` by the case analysis of the proof, `M_{F,4}(12) = 18`), and the comparison
  with the unconstrained maximum `M(r) = max_{crk(L) = r} ncrk(L)` (no bound on `dim L`; taken over the field `F`, which
  implies the comparison over all fields): `M_{F,4}(r) < M(r)` for `r ∈ {6, 7, 8, 9, 10, 12}` and
  `M_{F,4}(12) ≤ M(12) − 2` (`KDV.mr_comparison`). It uses explicit witnesses over every field with
  `(crk, ncrk) = (6, 10), (7, 11), (8, 13), (9, 14), (10, 16), (12, 20)` (`KDV.witness_table`: direct sums of `X(2, 5)`
  with itself and with the `3`-dimensional spaces of [Tom26c, Theorem 1.4(2)] attaining `⌊3r/2⌋`, using additivity of
  `crk` and `ncrk`), the lower bounds on `M(r)` (`KDV.mf_lower`), and that `M(r)` is a maximum (`KDV.mf_bddAbove`);
- **Theorem 1.2:** `M_{F,4}(5t + 2) ≤ 8t + 2` (`t ≥ 1`), `M_{F,4}(10u + 4) ≤ 16u + 5` (`u ≥ 2`) and
  `M_{F,4}(10u + 9) ≤ 16u + 13` (`u ≥ 4`), over every field;
- **Proposition 3.1** (the bilinear syzygy lemma), in the generality of the paper: when both Krylov stages consist of
  right-singular blocks `L_{ε_i}` and zero columns, `k_Q = r_{1Q}`, `k′_R = r′_{1R}` and `r < 2N`, then
  `N ≤ r − s_Q − s′_R` (`KDV.prop31_gen`), with its proof (Claims A and B over `F̄[t, x, y]`, the kernel step, the
  decomposition `P = D W₁ + A₁ R°`, `KDV.prop31_decomp`); the special case used by the proof of Theorem 1.2 is
  `KDV.prop31`;
- **Theorem 1.3(1):** over an algebraically closed field, if `dim Q(L) ≤ 2` or `dim R(L) ≤ 2`, then
  `ncrk(L) ≤ (3/2) r`;
- **Theorem 1.3(2):** `99 d_col(L) + 1782 N ≤ 1237 r` and `99 d_row(L) + 1782 N ≤ 1237 r` whenever
  `N = ncrk(L) − r > r/2`, `dim(L) ≤ 4`, over an algebraically closed field; and the remark after it:
  `d_col(L), d_row(L) ≤ (170/99) r` at `N = (97/162) r`;
- **Theorem 1.4:** `ncrk_F(L) = ncrk(L) ≤ (6385/3564) crk(L)` for `dim_F(L) ≤ 5` over every field;
  `5/3 ≤ α_F(5) ≤ 6385/3564`; `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 743/(3564 · 2^{m−5})` for every `m ≥ 5`; and
  `M_{F,5}(15) ≤ 26`, `M_{F,5}(20) ≤ 35`, `M_{F,5}(25) ≤ 44`, `M_{F,5}(30) ≤ 53`;
- **Lemma 2.1** (residual compression, every dimension `m`): the four properties of the residual submatrix
  `ℳ = (P₂₁ Q₂₁; R₁ 0)` for every admissible basis change putting `Q` into compressed form
  (`KDV.lem21_residual_explicit`), and the bounds `N ≤ α_{F̄}(m − 1)(r − r_R − 2r_Q + p_Q + 2q_Q)` and
  `N ≤ α_{F̄}(m − 1)(r − r_Q − 2r_R + q_R + 2p_R)` for every compression of `Q(L)`, respectively `R(L)`
  (`KDV.lem21_alpha_Q`, `KDV.lem21_alpha_R`);
- **Lemma 2.2(2)**, the Krylov-space step (a terminal stacked pencil `M*` of right-singular blocks and zero columns
  with `dim ker(M*) = s* − r₁* ≥ dim 𝒦 ≥ r_{Q_Q}`, `KDV.krylov_kernel`; and the same chain for the terminal pencil of
  every normal form of both stages, `KDV.lem22_krylov_nf`, `KDV.lem23_krylov_nf`), the compression inequality
  `p + 2q ≤ 2 r_Q − r_{Q_Q}` of the terminal Krylov stage, and
  **Lemma 2.2(3)**'s single-stage bound `ncrk(L) ≤ (8/5) crk(L)` for `dim_F(L) ≤ 4` over every field;
- **Lemmas 2.2 and 2.3** in the form in which the proofs of Theorems 1.1(1) and 1.3(2) use them: the terminal
  parameters of one Krylov stage (`stmt_stage`) and the integer parameters of the two-stage reduction satisfying the
  `17` inequalities of the proof of Theorem 1.1(1) and the additional inequalities of the proof of Theorem 1.3(2)
  (`stmt_krylov_params`); all weighted sums of these proofs are checked with the paper's exact weights;
- **Lemma 2.2(1) and (3)**, the block normal forms: for every spanning triple of `L` whose `Q`-parts are linearly
  independent (`dim Q(L) = 3`) with `rank Q(B₀) = crk Q(L) ≥ 1`, invertible row and column operations bring `Q` to the
  displayed form with `Q₁₂ = (t I + P* | Q*_Q; (⊕L_ε | 0) | 0)`, `crk(Q₁₂) = s*`, `crk(Q*_Q) = r_{Q_Q}`,
  `(⊕L_ε | 0) Q*_Q = 0` and `q* = r_Q − s*` (`KDV.lem22_normal_form`), and `R` to the row form with zero lower-left
  block, `R_{2,bot} Q₂₁ = 0` and `k_t = crk(R₁) = d_col(R₁) = ncrk(R₁) ≤ r₁*` (`KDV.lem22_row_form`); the paper's other
  standing hypotheses are not needed; the same holds for every spanning triple, without the independence hypothesis
  (`KDV.lem22_normal_form_gen`, `KDV.lem22_row_form_gen`);
- **Lemma 2.3**, the block normal form: in the coordinates of a normal form of Lemma 2.2(1) and the row form of Lemma
  2.2(3), invertible operations bring the second stage to the displayed form
  `W₂ R_{2,bot} U⁻¹ = (R_{2a,bot,1} R_{2b,bot,1}; 0 R_{2b,bot,2})` with `R_{2b,bot,2}ᵀ` in the form of Lemma 2.2(1) and
  `q′* + s′_R = r′_R`, together with part (1): `Q_{2b,1} W′ = (Q_{2b,1L} | 0)`,
  `k′_R = crk(Q_{2b,1}) = d_row(Q_{2b,1}) = ncrk(Q_{2b,1}) ≤ min(r′_{1R}, q*_Q)` and `R_{2a,bot,1} Q_{2a,1R} = 0`
  (`KDV.lem23_normal_form`; for every spanning triple, `KDV.lem23_normal_form_gen`); and `r′_R ≥ 1` when `N > r/2`
  (`KDV.lem23_rR_pos`);
- **Lemma 2.2(3) and Lemma 2.3(3)–(5), the matrix-level assertions:** for the residual matrix `ℳ = (P₂₁ Q₂₁; R₁ 0)` of
  the first stage, `crk(ℳ) ≤ r − r_R + k_t − s*` and `d_col(ℳ) ≥ d_Q − p_Q* + k_t`, and `2N ≤ 3 r_R − k_t`,
  `N ≤ k_t + r − p_Q*` (`KDV.lem22_residual`); `d_row(R_{1,top}) ≥ 3k_Q + s_Q − 2r_{1Q} − z_{0Q}` and
  `d_col(Q_{2b,1L}) ≥ 3k′_R + s′_R − 2r′_{1R} − z′_{0R}` (`KDV.lem23_span`); and for the auxiliary spaces `𝒩_BIG` and
  `𝒩̃`, dimension `≤ 3`, `ncrk(𝒩_BIG) ≥ N`, `ncrk(𝒩̃) ≥ N − a`, and their `crk`, `d_row` and `d_col` bounds
  (`KDV.lem23_matrix`); all in the coordinates of the normal forms of Lemmas 2.2 and 2.3, for every normal form;
- **Lemmas 2.2 and 2.3, the numerical assertions** for every normal form: the block counts `r_{Q_Q} ≤ m₁^{(1)*} + z₀*`
  of both stages (`KDV.lem22_rQQ`); for the residual matrix, `dim ℳ ≤ 3`, `ncrk(ℳ) ≥ N`,
  `2N ≤ 3(r − r_R + k_t − s*) ≤ 3(r − r_R − (s* − r₁*))`, `3N + d_Q + 6r_R + 5s* − r₁* − 5k_t ≤ 6r` and
  `5N ≤ 3r + 3(r_Q − r_R)` (`KDV.lem22_residual_ext`); `r′_R ≤ r_R − k_Q` (`KDV.lem23_rRp`); the two `z₀`-elimination
  bounds (`KDV.lem23_z0`); `d_col(R) ≤ 4k_Q + 4r′_R + 2s′_R − 3N` (`KDV.lem23_dcolR`); and the five consequences of
  Lemma 2.3(4)–(5) (`KDV.lem23_cons`);
- **Proposition 3.1, the remaining assertions**, in the explicit coordinates of the two stages: `ncrk(Ñ) = r_{1Q} +
  r′_{1R}` (`KDV.prop31_ncrk_eq`), `ncrk(𝒩_BIG) ≤ a + r_{1Q} + r′_{1R}` (`KDV.prop31_nbig_le`), and the decomposition
  `P_{2b,1}(B) = Q_{2b,1}(B) W₁ + A₁ R₁(B)` for every `B ∈ L` with constant `W₁`, `A₁` (`KDV.prop31_decomp_L`);
- **Proposition 3.1 in the coordinates of the normal forms** of Lemmas 2.2 and 2.3, for every normal form with `k_Q =
  r_{1Q}` and `k′_R = r′_{1R}`: the decomposition `P_{2b,1} = Q_{2b,1L} W₁ + A₁ R_{1,top}` with constant `W₁`, `A₁`,
  `ncrk(Ñ) = k_Q + k′_R`, and `N ≤ ncrk(𝒩_BIG) ≤ a + r_{1Q} + r′_{1R} = r − s_Q − s′_R` (`KDV.prop31_nf`);
- **[Tom26c, Theorem 1.4]**, all four parts: (1) `ncrk = crk` in dimension `≤ 2` and `α_F(1) = α_F(2) = 1`;
  (2) `ncrk ≤ ⌊3r/2⌋` in dimension `≤ 3`, exact for every `r`, and `α_F(3) = 3/2`; (3) the `3`-dimensional
  column-span inequality `d_col(Q), d_row(Q) ≤ 3(2 crk(Q) − ncrk(Q))` over an algebraically closed field, and its
  sharpness in every characteristic (equality with `ncrk > crk` for `crk ∈ {2, 3}`, by the paper's witnesses);
  (4) `α_F(4) ≤ 5/3`, `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 1/(3 · 2^{m−4})` for `m ≥ 4`, and `ncrk(L) ≤ 9` when
  `dim(L) ≤ 4` and `crk(L) = 6` (exact), with `X(2, 5)` attaining `10` in dimension `5`.
- **[Tom26d, Theorem 1.1]**, both parts, as consequences of Theorems 1.1 and 1.4 of the paper:
  `ncrk(L) ≤ (160/97) crk(L)` in dimension `≤ 4` over every field, `3/2 ≤ α_F(4) ≤ 160/97`,
  `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 34/(97 · 2^{m−4})` for `m ≥ 4`; `M_{F,4}(r) = ⌊3r/2⌋` for `r ≤ 8`, `M_{F,4}(11) ≤ 17` and
  `M_{F,4}(12) ≤ 19`, with the comparison `M(12) ≥ 20` (`KDV.mf_lower`).

Theorems 1.1–1.4, Lemmas 2.1–2.3 and Proposition 3.1 are formalized with all their assertions; those of Lemmas 2.2, 2.3
and Proposition 3.1 are stated in the coordinates of the normal forms, for every normal form, and Proposition 3.1 is
also stated in the explicit terminal coordinates used by the proof of Theorem 1.2. Details are in
**`FORMALIZATION.md`**, §6.

The `lean/MLNC/` modules are the Lean record of [Tom26c] (MLNC Lean record, version 2, Zenodo
10.5281/zenodo.25475235), included unchanged (byte-identical) under its Apache-2.0 license; they supply Lemma 3.1 of
[Tom26c], its field invariance lemma, the exactness part of its Theorem 1.4(2), the rank values of its Theorem 1.1(2)
(used for the lower bound `2 − 1/⌈m/2⌉`) and the bound `ncrk(L) ≤ 2r − s_2(r)` (used for boundedness of `α_F(m)` and
`M_{F,m}(r)`).

## Layout
- `lean/KDV/Spec.lean`, `Spec2.lean`, `Spec3.lean`, `Spec4.lean`, `Spec7.lean`, `Spec8.lean`, `SpecK.lean`,
  `SpecP3.lean`, `Spec9.lean`: definitions and the statements `stmt_*`, `H_KCF`, `H_KCF'`, `H_dim2`, `H_span3` of
  the formalized results (no proofs). `Spec5.lean`, `Spec6.lean`: the statements of the two proof interfaces
  (`stmt_krylov_params`, `stmt_stage`); `SpecK.lean` also states the three steps of the Kronecker reduction.
- `lean/KDV/LP.lean`: the integer certificates (weighted sums) of Theorems 1.1(1), 1.3(2) and 1.4(1).
- `lean/KDV/KCFToep.lean`, `KCFMin.lean` (kernel vectors of minimal degree), `KCFSplitA.lean`, `KCFSplitB.lean`,
  `KCFSplit.lean` (splitting off `L_ε`), `KCFGen.lean` (the generic step), `KCF.lean` (the induction), `KCFMain.lean`:
  the Kronecker reduction of the singular part, `H_KCF'` and `H_KCF`.
- `lean/KDV/ResidualLA.lean`, `Residual.lean`, `ResidualCol.lean`: Lemma 2.1. `Dim2.lean`: [Tom26c, Theorem 1.4(1)]
  from `H_KCF`. `Dim3.lean`: [Tom26c, Theorem 1.4(2)], upper bound. `Span1.lean`: Theorem 1.3(1).
- `lean/KDV/KrylovGen.lean`, `KrylovStep.lean`, `KrylovLoop.lean`, `KrylovTerm.lean`, `Krylov.lean`: the Krylov loop,
  Lemma 2.2(2). `KrylovX.lean`, `KrylovX2.lean`, `KrylovX3.lean`: its explicit terminal configuration.
  `EightFifths.lean`: Lemma 2.2(3), the bound `8/5`.
- `lean/KDV/LBlock.lean` (the blocks `L_ε`), `TCoef.lean`, `StageFGen.lean`, `CrkS.lean`, `KrylovNF.lean`,
  `StageNorm.lean`, `StageBlk.lean`, `StageQ.lean`, `StageF.lean`, `StageR.lean`, `Stage.lean`: one Krylov stage
  (`stmt_stage`), Lemmas 2.2(1)–(3) and 2.3(1)–(3) in the form used.
- `lean/KDV/Ineq.lean`, `Stage1.lean`, `ResBounds.lean`, `ResTilde.lean`, `ParamsAux.lean`, `ParamsStage.lean`,
  `ParamsApp.lean`, `Params.lean`, `KrylovParams.lean`: the two-stage reduction and its inequalities
  (`stmt_krylov_params`), including Lemma 2.3(4)–(5).
- `lean/KDV/Thm11.lean`: Theorems 1.1(1) and 1.3(2) from the inequalities. `Alpha5.lean`: Theorem 1.4(1).
  `Cons.lean`, `Lower.lean`, `Main.lean`: the consequences. `Rec.lean`: base change to the algebraic closure (used
  for every statement over an arbitrary field) and the recursion in `m` for the consequences of Theorem 1.4.
  `Exact.lean`: Theorem 1.1(2) at the listed ranks. `Remark13.lean`: the remark after Theorem 1.3(2).
- `lean/KDV/Span3Aux.lean`, `Span3.lean`: [Tom26c, Theorem 1.4(3)] from `H_KCF`. `P3Thm14.lean`: [Tom26c,
  Theorem 1.4] over every field. `SpecP3S.lean`, `P3Wit.lean`, `P3Sharp.lean`: Theorem 1.4(2) in full and the
  sharpness of Theorem 1.4(3).
- `lean/KDV/SpecSyz.lean`: the statements used for Proposition 3.1 and Theorem 1.2 (`stmt_prop31`,
  `stmt_krylov_params_ext`, the explicit stage data `stmt_stage_explicit`, and the steps of the proof of Proposition
  3.1). `ClaimAT.lean`, `ClaimA.lean`: Claim A; `ClaimB.lean`: Claim B; `SyzKernel.lean`: the kernel step and the
  row vectors; `SyzDecomp.lean`: the decomposition; `Prop31Gen.lean`, `Prop31Comp.lean`, `Prop31L.lean`: Proposition
  3.1 on `L`. `StageXA.lean`, `StageXB.lean`, `StageX.lean`, `StageE4.lean`, `StageE4B.lean`: the explicit stage
  data and the block counts. `ParamsExt.lean`: the extended parameters. `Syz.lean`: Theorem 1.2 and
  `M_{F,4}(12) = 18`. `Spec9.lean`, `Exact3.lean`: Theorem 1.1(2) at every listed rank except `r = 9`.
- `lean/KDV/SpecSyzGen.lean`: the statements of Proposition 3.1 in general (`stmt_prop31_gen`) and of its steps.
  `ClaimATG.lean`, `ClaimAG.lean`, `ClaimBG.lean`, `SyzKernelGen.lean`, `SyzKernelGenFull.lean`, `SyzDecompGen.lean`,
  `Prop31GenA.lean`, `Prop31GenL.lean`, `StageXGen.lean`, `ParamsExtGen.lean`, `SyzGenWire.lean`: Proposition 3.1 in
  general.
- `lean/KDV/SpecR9.lean`: the statements of the steps of Theorem 1.1(2) at `r = 9` (`stmt_r9_frame`, `stmt_r9_branch`,
  `stmt_r9_comp`, `stmt_r9_struct`). `R9Int.lean`: the integer parameters at `r = 9`. `StageXE.lean`: the explicit
  stage. `R9Frame1.lean`, `R9Frame2.lean`, `R9Frame3.lean`, `R9Frame4.lean`, `R9Frame5.lean`, `R9Frame6.lean`: the
  frame. `R9AlgA.lean`, `R9AlgB.lean`, `R9AlgC.lean`, `R9AlgD.lean`: the case analysis (branch certificates).
  `R9CompA.lean`, `R9CompB.lean`, `R9CompC.lean`, `R9CompD.lean`: the four compressions of size `13`. `R9Struct.lean`,
  `R9Main.lean`: the assembly.
- `lean/KDV/SpecMr.lean`: `M(r)` and the statements of the comparison. `DirSum.lean`: direct sums in independent
  variables (additivity of `crk` and `ncrk`). `MrComp.lean`, `MrCompWire.lean`: the witnesses and the comparison.
- `lean/KDV/SpecNF.lean`: the statements of the block normal forms of Lemma 2.2(1) and (3). `NF22A.lean`, `NF22B.lean`,
  `NF22C.lean`, `NF22D.lean`, `NF22E.lean`, `NF22F.lean`: their proofs.
- `lean/KDV/SpecNFGen.lean`: Lemma 2.2(1) and (3) for every spanning triple. `NF22G1.lean`, `NF22G2.lean`,
  `NF22G3.lean`, `NF22G4.lean`: their proofs. `lean/KDV/SpecNF23.lean`, `SpecNF23Gen.lean`: the statements of Lemma 2.3
  (the block normal form, `r′_R ≥ 1`, and the version for every spanning triple). `NF23A.lean`, `NF23B.lean`,
  `NF23C.lean`, `NF23D.lean`, `NF23G.lean`: their proofs.
- `lean/KDV/SpecL23M.lean`, `SpecL23S.lean`: the statements of the matrix-level assertions of Lemmas 2.2(3) and
  2.3(3)–(5). `L23MA.lean`, `L23MB.lean`, `L23MC.lean`, `L23MRes.lean`, `L23MD.lean`, `L23ME.lean`, `L23MF.lean`,
  `L23MMain.lean`, `L23BA.lean`, `L23BS.lean`, `L23BH.lean`, `L23BWrap.lean`: their proofs.
- `lean/KDV/SpecL21.lean`: the statements of Lemma 2.1 for the residual submatrix and of its two `α`-bounds.
  `L21A.lean`, `L21B.lean`, `L21C.lean`: their proofs. `SpecKry.lean`: the statement of the Krylov-space step of Lemma
  2.2(2). `KryKA.lean`, `KryKB.lean`: its proof. `SpecKryNF.lean`: the Krylov-space chain for every normal form of both
  stages. `KryNFA.lean`, `KryNFB.lean`: its proof. `SpecL23C.lean`: the statements of the numerical assertions of Lemmas
  2.2 and 2.3 for every normal form. `L23CA.lean`, `L23CB.lean`, `L23CC.lean`, `L23CD.lean`, `L23CE.lean`,
  `L23C6A.lean`, `L23C6B.lean`, `L23C6C.lean`, `L23C6D.lean`, `L23C6E.lean`: their proofs.
- `lean/KDV/SpecP31E.lean`, `SpecP31N.lean`, `SpecP31D.lean`: the statements of the equality `ncrk(Ñ) = r_{1Q} +
  r′_{1R}`, the bound on `ncrk(𝒩_BIG)` and the decomposition for `L` in Proposition 3.1. `P31EA.lean`, `P31EB.lean`,
  `P31NA.lean`, `P31DA.lean`: their proofs. `SpecP31NF.lean`: the statement of Proposition 3.1 in the coordinates of the
  normal forms. `P31NFA.lean`, `P31NFB.lean`, `P31NFC.lean`, `P31NFD.lean`: its proof.
- `lean/KDV/SpecP4.lean`, `P4Thm11.lean`: [Tom26d, Theorem 1.1].
- `lean/KDV/MainV.lean` (imported by root `lean/KDV.lean`): assembles fifty-eight of the sixty-three theorems; the other
  five are `KDV.kcf_inf` and `KDV.kcf` (in `KCFMain.lean`), Lemma 2.1 (`KDV.lem_residual`, in `Residual.lean`), and
  `KDV.lem22_krylov_nf`, `KDV.lem23_krylov_nf` (in `KryNFA.lean`, `KryNFB.lean`, imported by `MainV.lean`).
- `lean/audit/AxiomsKDV.lean`: `#print axioms` for all sixty-three theorems, and checks that each theorem has exactly
  the type of its statement, with no hypothesis.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsKDV.lean` (prints the axioms of each theorem).
- How this release was checked: every module was compiled from source with `lean` in dependency order
  (same toolchain, options, and pinned Mathlib), and `audit/AxiomsKDV.lean` was run; `lake` itself was not
  run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.

## Generative AI
Generative AI tools were used to write code, run analyses and draft text; the author directed the work and takes
full responsibility for its content.


## References
- [Gan59] F. R. Gantmacher, *The Theory of Matrices*, Vol. II, Chelsea, 1959.
- [Tom26d] T. S. Tomar, *Improving the 5/3 Bound for 4-Dimensional Matrix Spaces, Rank-4 Rigidity, and Sharper
  Finite-Field Multilinear Partition-Rank Bounds*, 2026, Zenodo 10.5281/zenodo.25468760.
- [Tom26c] T. S. Tomar, *Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and Tightness
  of the Multilinear Partition-Rank Constant 2^d*, 2026, Zenodo 10.5281/zenodo.25458155.
