# Lean 4 formalization of "Krylov Reductions, an Upper Bound Below 8/5 for 4-Dimensional Matrix Spaces, Bilinear Syzygies, and Dimension-Five Non-Commutative Rank Bounds"

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of results of the paper above (Tejasvi Singh Tomar, 2026; Zenodo
10.5281/zenodo.25482901; aiXiv 2612.08208): twenty-nine Lean theorems covering Theorems 1.1(1), 1.2, 1.3 and 1.4 of
the paper, Theorem 1.1(2) at every listed rank except `r = 9`, Lemma 2.1, Lemmas 2.2 and 2.3 in the form in which the
proofs use them, Proposition 3.1 in the case used by the proof of Theorem 1.2, the reduction of the singular part of
a matrix pencil (the consequence of the Kronecker canonical form that the paper uses), Theorem 1.4 of [Tom26c] in
full, and Theorem 1.1 of [Tom26d] (without its comparison with the unconstrained bound `M(12) ≥ 20`). Every proof
uses **no extra axiom**, no `sorry`, no `axiom`, and no `native_decide` — depending only on `propext`,
`Classical.choice`, and `Quot.sound` — and **no theorem rests on a named premise**.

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
- **Theorem 1.1(2)** at `r ∈ {0, 1, …, 8, 10, 12}`: `M_{F,4}(r) = ⌊3r/2⌋` over every field (all listed ranks
  except `r = 9`; `M_{F,4}(12) = 18`);
- **Theorem 1.2:** `M_{F,4}(5t + 2) ≤ 8t + 2` (`t ≥ 1`), `M_{F,4}(10u + 4) ≤ 16u + 5` (`u ≥ 2`) and
  `M_{F,4}(10u + 9) ≤ 16u + 13` (`u ≥ 4`), over every field;
- **Proposition 3.1** (the bilinear syzygy lemma) in the case used by the proof of Theorem 1.2: when both Krylov
  stages consist of blocks `L₁` only, without zero columns, and `k_Q = r_{1Q} ≥ 1`, `k'_R = r'_{1R} ≥ 1`, then
  `N ≤ r − s_Q − s'_R` (`KDV.prop31`); its proof (Claims A and B over `F̄[t, x, y]`, the decomposition
  `P = D W₁ + A₁ R°`) is formalized in this case;
- **Theorem 1.3(1):** over an algebraically closed field, if `dim Q(L) ≤ 2` or `dim R(L) ≤ 2`, then
  `ncrk(L) ≤ (3/2) r`;
- **Theorem 1.3(2):** `99 d_col(L) + 1782 N ≤ 1237 r` and `99 d_row(L) + 1782 N ≤ 1237 r` whenever
  `N = ncrk(L) − r > r/2`, `dim(L) ≤ 4`, over an algebraically closed field; and the remark after it:
  `d_col(L), d_row(L) ≤ (170/99) r` at `N = (97/162) r`;
- **Theorem 1.4:** `ncrk_F(L) = ncrk(L) ≤ (6385/3564) crk(L)` for `dim_F(L) ≤ 5` over every field;
  `5/3 ≤ α_F(5) ≤ 6385/3564`; `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 743/(3564 · 2^{m−5})` for every `m ≥ 5`; and
  `M_{F,5}(15) ≤ 26`, `M_{F,5}(20) ≤ 35`, `M_{F,5}(25) ≤ 44`, `M_{F,5}(30) ≤ 53`;
- **Lemma 2.1** (residual compression, every dimension `m`);
- **Lemma 2.2(2)**, the compression inequality `p + 2q ≤ 2 r_Q − r_{Q_Q}` of the terminal Krylov stage, and
  **Lemma 2.2(3)**'s single-stage bound `ncrk(L) ≤ (8/5) crk(L)` for `dim_F(L) ≤ 4` over every field;
- **Lemmas 2.2 and 2.3** in the form in which the proofs of Theorems 1.1(1) and 1.3(2) use them: the terminal
  parameters of one Krylov stage (`stmt_stage`) and the integer parameters of the two-stage reduction satisfying the
  `17` inequalities of the proof of Theorem 1.1(1) and the additional inequalities of the proof of Theorem 1.3(2)
  (`stmt_krylov_params`); all weighted sums of these proofs are checked with the paper's exact weights;
- **[Tom26c, Theorem 1.4]**, all four parts: (1) `ncrk = crk` in dimension `≤ 2` and `α_F(1) = α_F(2) = 1`;
  (2) `ncrk ≤ ⌊3r/2⌋` in dimension `≤ 3`, exact for every `r`, and `α_F(3) = 3/2`; (3) the `3`-dimensional
  column-span inequality `d_col(Q), d_row(Q) ≤ 3(2 crk(Q) − ncrk(Q))` over an algebraically closed field, and its
  sharpness in every characteristic (equality with `ncrk > crk` for `crk ∈ {2, 3}`, by the paper's witnesses);
  (4) `α_F(4) ≤ 5/3`, `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 1/(3 · 2^{m−4})` for `m ≥ 4`, and `ncrk(L) ≤ 9` when
  `dim(L) ≤ 4` and `crk(L) = 6` (exact), with `X(2, 5)` attaining `10` in dimension `5`.
- **[Tom26d, Theorem 1.1]**, both parts, as consequences of Theorems 1.1 and 1.4 of the paper: `ncrk(L) ≤ (160/97)
  crk(L)` in dimension `≤ 4` over every field, `3/2 ≤ α_F(4) ≤ 160/97`, `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 34/(97 · 2^{m−4})`
  for `m ≥ 4`; `M_{F,4}(r) = ⌊3r/2⌋` for `r ≤ 8`, `M_{F,4}(11) ≤ 17` and `M_{F,4}(12) ≤ 19` (the comparison
  with `M(12) ≥ 20` is not stated).

Not formalized are Theorem 1.1(2) at `r = 9`, the comparison with `M(r)` in Theorem 1.1(2) (and the comparison with
`M(12) ≥ 20` in [Tom26d, Theorem 1.1(2)]), Proposition 3.1 outside the case used by the proof of Theorem 1.2, and the
block normal forms displayed in Lemmas 2.2(1) and 2.3. The full inventory is **`FORMALIZATION.md`**.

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
  `SpecP4.lean`, `P4Thm11.lean`: [Tom26d, Theorem 1.1].
- `lean/KDV/MainV.lean` (imported by root `lean/KDV.lean`): assembles twenty-six of the twenty-nine theorems;
  the other three are `KDV.kcf_inf` and `KDV.kcf` (in `KCFMain.lean`) and Lemma 2.1 (`KDV.lem_residual`, in
  `Residual.lean`).
- `lean/audit/AxiomsKDV.lean`: `#print axioms` for all twenty-nine theorems, and checks that each theorem has exactly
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
