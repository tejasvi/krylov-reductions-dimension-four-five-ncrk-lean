# Lean 4 formalization of "Krylov Reductions, an Upper Bound Below 8/5 for 4-Dimensional Matrix Spaces, Bilinear Syzygies, and Dimension-Five Non-Commutative Rank Bounds"

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of results of the paper above (Tejasvi Singh Tomar, 2026; Zenodo
10.5281/zenodo.25482901; aiXiv 2612.08208): fifteen Lean theorems covering Theorems 1.1(1), 1.3 and 1.4 (except the
numerical remark after Theorem 1.3(2)), Theorem 1.1(2) at the ranks listed below, Lemma 2.1, Lemmas 2.2 and 2.3 in the
form in which the proofs use them, and the results of [Tom26c] that the paper uses. Every proof uses **no extra
axiom**, no `sorry`, no `axiom`, and no `native_decide` — depending only on `propext`, `Classical.choice`, and
`Quot.sound`.

The results are formalized relative to one named premise, stated as a Lean proposition and passed as a hypothesis:
- `H_KCF` (`lean/KDV/Spec4.lean`): the consequence of the Kronecker canonical form of a matrix pencil over an
  algebraically closed field [Gan59, Ch. XII] that the paper uses: after invertible row and column operations, a
  pencil `x M₁ + y M₂` is block diagonal, with a part that has full column rank at some point, a direct sum of
  right-singular blocks `L_ε` (`ε ≥ 1`), and a zero block.

The tools of the paper from [Tom26c] are derived here from `H_KCF`: Theorem 1.4(1) (`ncrk = crk` in dimension
`≤ 2`), Theorem 1.4(3) (the `3`-dimensional column-span inequality `d_col(Q), d_row(Q) ≤ 3(2 crk(Q) − ncrk(Q))`),
and, from Theorem 1.4(1), the upper bound `⌊3r/2⌋` of Theorem 1.4(2) in dimension `≤ 3`.

The formalized results are:
- **Theorem 1.1(1):** `ncrk_F(L) = ncrk(L) ≤ (259/162) crk(L)` for every linear matrix space `L` with
  `dim_F(L) ≤ 4` over every field `F`; and its consequences `3/2 ≤ α_F(4) ≤ 259/162` and `M_{F,4}(5t) ≤ 8t − 1`
  for `t ≥ 1`;
- **Theorem 1.1(2)** at `r ∈ {0, 1, …, 6, 8, 10}`: `M_{F,4}(r) = ⌊3r/2⌋` over every field;
- **Theorem 1.3(1):** over an algebraically closed field, if `dim Q(L) ≤ 2` or `dim R(L) ≤ 2`, then
  `ncrk(L) ≤ (3/2) r`;
- **Theorem 1.3(2):** `99 d_col(L) + 1782 N ≤ 1237 r` and `99 d_row(L) + 1782 N ≤ 1237 r` whenever
  `N = ncrk(L) − r > r/2`, `dim(L) ≤ 4`, over an algebraically closed field;
- **Theorem 1.4:** `ncrk_F(L) = ncrk(L) ≤ (6385/3564) crk(L)` for `dim_F(L) ≤ 5` over every field;
  `5/3 ≤ α_F(5) ≤ 6385/3564`; `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 743/(3564 · 2^{m−5})` for every `m ≥ 5`; and
  `M_{F,5}(15) ≤ 26`, `M_{F,5}(20) ≤ 35`, `M_{F,5}(25) ≤ 44`, `M_{F,5}(30) ≤ 53`;
- **Lemma 2.1** (residual compression, every dimension `m`), with no premise;
- **Lemma 2.2(2)**, the compression inequality `p + 2q ≤ 2 r_Q − r_{Q_Q}` of the terminal Krylov stage, and
  **Lemma 2.2(3)**'s single-stage bound `ncrk(L) ≤ (8/5) crk(L)` for `dim_F(L) ≤ 4` over every field;
- **Lemmas 2.2 and 2.3** in the form in which the proofs of Theorems 1.1(1) and 1.3(2) use them: the terminal
  parameters of one Krylov stage (`stmt_stage`) and the integer parameters of the two-stage reduction satisfying the
  `17` inequalities of the proof of Theorem 1.1(1) and the additional inequalities of the proof of Theorem 1.3(2)
  (`stmt_krylov_params`); all weighted sums of these proofs are checked with the paper's exact weights.

Not formalized are Theorem 1.2, Proposition 3.1 (on which Theorem 1.2 rests), Theorem 1.1(2) at `r ∈ {7, 9, 12}`,
the comparison with `M(r)` in Theorem 1.1(2), the numerical remark `d_col(L) ≤ (170/99) r` at `N = (97/162) r` after
Theorem 1.3(2), and the block normal forms displayed in Lemmas 2.2(1) and 2.3. The full inventory is
**`FORMALIZATION.md`**.

The `lean/MLNC/` modules are the Lean record of [Tom26c] (MLNC Lean record, version 2, Zenodo
10.5281/zenodo.25475235), included unchanged (byte-identical) under its Apache-2.0 license; they supply Lemma 3.1 of
[Tom26c], its field invariance lemma, the exactness part of its Theorem 1.4(2), the rank values of its Theorem 1.1(2)
(used for the lower bound `2 − 1/⌈m/2⌉`) and the bound `ncrk(L) ≤ 2r − s_2(r)` (used for boundedness of `α_F(m)` and
`M_{F,m}(r)`).

## Layout
- `lean/KDV/Spec.lean`, `Spec2.lean`, `Spec3.lean`, `Spec4.lean`, `Spec7.lean`: definitions, the statements
  `stmt_*` of the formalized results, the named premise and the statements of [Tom26c] used (no proofs).
  `Spec5.lean`, `Spec6.lean`: the statements of the two proof interfaces (`stmt_krylov_params`, `stmt_stage`).
- `lean/KDV/LP.lean`: the integer certificates (weighted sums) of Theorems 1.1(1), 1.3(2) and 1.4(1).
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
  `Exact.lean`: Theorem 1.1(2) at the listed ranks.
- `lean/KDV/Span3Aux.lean`, `Span3.lean`: [Tom26c, Theorem 1.4(3)] from `H_KCF`.
- `lean/KDV/MainV.lean` (imported by root `lean/KDV.lean`): assembles fourteen of the fifteen theorems; the
  fifteenth, Lemma 2.1 (`KDV.lem_residual`), is in `Residual.lean`.
- `lean/audit/AxiomsKDV.lean`: `#print axioms` for all fifteen theorems, and checks that each theorem has the type
  of its statement with `H_KCF` as the only hypothesis.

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
- [Tom26c] T. S. Tomar, *Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and Tightness
  of the Multilinear Partition-Rank Constant 2^d*, 2026, Zenodo 10.5281/zenodo.25458155.
