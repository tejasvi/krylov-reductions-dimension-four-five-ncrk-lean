import KDV.Main
import KDV.Thm11
import KDV.KrylovParams
import KDV.Exact
import KDV.Dim2
import KDV.Span3
import KDV.Spec7
import KDV.Remark13
import KDV.P3Sharp
import KDV.ParamsExt
import KDV.Syz
import KDV.Prop31L
import KDV.StageX
import KDV.StageE4B
import KDV.ClaimA
import KDV.ClaimB
import KDV.SyzDecomp
import KDV.SyzKernel
import KDV.Exact3
import KDV.P4Thm11
import KDV.SyzGenWire
import KDV.SyzDecompGen
import KDV.SyzKernelGenFull
import KDV.ClaimAG
import KDV.KCFMain
import KDV.R9Main
import KDV.R9AlgD
import KDV.R9Frame6
import KDV.R9CompD
import KDV.MrCompWire
import KDV.NF22D
import KDV.NF22F
import KDV.NF23C
import KDV.NF23D
import KDV.NF23G
import KDV.NF22G3
import KDV.NF22G4

/-!
# The formalized results of the paper

There is no premise. The consequence `H_KCF` of the Kronecker canonical form of a matrix pencil that the paper uses
is proved (`KDV.kcf`, from the reduction of the singular part over every infinite field, `KDV.kcf_inf`), and with
it the tools of the paper from [Tom26c]: Theorem 1.4(1) (`dim2`) and Theorem 1.4(3) (`span3`).
-/

namespace KDV

/-- [Tom26c, Theorem 1.4(1)] over an algebraically closed field: a matrix space of dimension `≤ 2` has
`ncrk = crk`. -/
theorem dim2 : H_dim2 := Dim2.h_dim2_of_kcf kcf

/-- [Tom26c, Theorem 1.4(3)], the `3`-dimensional column-span inequality. -/
theorem span3 : H_span3 := Span3.h_span3_of_kcf kcf

/-- [Tom26c, Theorem 1.4(2)], upper bound `ncrk ≤ ⌊3 crk/2⌋` in dimension `≤ 3`, over an algebraically closed
field. -/
theorem dim3_ub : stmt_dim3_ub := dim3_ub_of dim2

/-- **Lemma 2.2(2)**: the compression inequality of the first Krylov stage. -/
theorem krylov_comp : stmt_krylov_comp := krylov_comp_of kcf

/-- **Lemma 2.2(3)**, the single-stage bound: `ncrk(L) ≤ (8/5) crk(L)` for `dim_F(L) ≤ 4`, every field. -/
theorem eight_fifths : stmt_eight_fifths := EightFifths.eight_fifths_of' dim2 (krylov_comp_of kcf)

/-- **Lemmas 2.2 and 2.3**: the terminal parameters of one Krylov stage. -/
theorem krylov_stage : stmt_stage := stage_of dim2 kcf

/-- **Lemmas 2.2 and 2.3**: the parameters of the two-stage Krylov reduction and their inequalities. -/
theorem krylov_params : stmt_krylov_params := krylov_params_of dim2 span3 kcf

/-- **Theorem 1.1(1)**: `ncrk_F(L) = ncrk(L) ≤ (259/162) crk(L)` for `dim_F(L) ≤ 4`, every field. -/
theorem thm_alpha4 : stmt_thm_alpha4 := Thm11.thm_alpha4_of krylov_params

/-- **Theorem 1.1(1)**, consequences. -/
theorem thm_alpha4_cons : stmt_thm_alpha4_cons := thm_alpha4_cons_of thm_alpha4

/-- **Theorem 1.1(2)** at `r ≤ 6`, `r = 8` and `r = 10`. -/
theorem thm_alpha4_exact_part : stmt_thm_alpha4_exact_part :=
  fun F _ r hr => Exact.thm_alpha4_exact_part thm_alpha4 F r hr

/-- **Theorem 1.3(1)**. -/
theorem thm_4d_span1 : stmt_thm_4d_span1 := Span1.thm_4d_span1_of_dim2 dim2

/-- **Theorem 1.3(2)**. -/
theorem thm_4d_span2 : stmt_thm_4d_span2 := Thm11.thm_4d_span2_of krylov_params

/-- The numerical remark after **Theorem 1.3(2)**: at `N = (97/162) r`, `d_col(L), d_row(L) ≤ (170/99) r`. -/
theorem thm_4d_span2_remark : stmt_thm_4d_span2_remark := Remark13.thm_4d_span2_remark_of thm_4d_span2

/-- **Theorem 1.4(1)**: `ncrk_F(L) = ncrk(L) ≤ (6385/3564) crk(L)` for `dim_F(L) ≤ 5`, every field. -/
theorem thm_alpha5 : stmt_thm_alpha5 := Alpha5.thm_alpha5_of thm_alpha4 thm_4d_span2

/-- **Theorem 1.4**, consequences (including the values of Theorem 1.4(2)). -/
theorem thm_alpha5_cons : stmt_thm_alpha5_cons := thm_alpha5_cons_of thm_alpha5

/-- [Tom26c, Theorem 1.4(1)] over every field. -/
theorem p3_dim2 : stmt_p3_dim2 := P3.p3_dim2 kcf

/-- [Tom26c, Theorem 1.4(2)] over every field: the upper bound and its exactness. -/
theorem p3_dim3_full : stmt_p3_dim3_full := P3.p3_dim3_full kcf

/-- [Tom26c, Theorem 1.4(3)]: the `3`-dimensional column-span inequality and its sharpness (column and row
versions). -/
theorem p3_span3_full : stmt_p3_span3_full := P3.p3_span3_full kcf

/-- [Tom26c, Theorem 1.4(4)]. -/
theorem p3_dim4 : stmt_p3_dim4 := P3.p3_dim4 kcf

/-- **Proposition 3.1** (in the case used by Theorem 1.2: both Krylov stages consist of `L₁` blocks only, without
zero columns, and `k_t = r₁ ≥ 1`): `N ≤ r − s_Q − s'_R`. -/
theorem prop31 : Syz.stmt_prop31 := prop31_of (Syz.decomp_of ClaimA.claimA (Syz.kernel_of ClaimA.claimA ClaimB.claimB))

/-- Lemmas 2.2 and 2.3 with the extra parameters used by the proof of Theorem 1.2. -/
theorem krylov_params_ext : Syz.stmt_krylov_params_ext :=
  ParamsExt.krylov_params_ext_of (stage_explicit_of dim2 kcf rqq_bound) prop31 dim2 span3

/-- **Theorem 1.2**. -/
theorem thm_syzygy : stmt_thm_syzygy := Syz.thm_syzygy_of krylov_params_ext

/-- **Theorem 1.1(2)** at `r = 12`: `M_{F,4}(12) = 18`. -/
theorem thm_alpha4_exact_12 : Syz.stmt_thm_alpha4_exact_12 := Syz.thm_alpha4_exact_12_of krylov_params_ext

/-- **Theorem 1.1(2)** at every `r ∈ {0, …, 10} ∪ {12}` except `r = 9`. -/
theorem thm_alpha4_exact_ne9 : stmt_thm_alpha4_exact_ne9 :=
  Exact3.thm_alpha4_exact_ne9_of thm_alpha4 thm_syzygy thm_alpha4_exact_12


/-- [Tom26d, Theorem 1.1(1)]: `ncrk ≤ (160/97) crk` in dimension `≤ 4` over every field, `3/2 ≤ α_F(4) ≤ 160/97`,
and `2 − 1/⌈m/2⌉ ≤ α_F(m) ≤ 2 − 34/(97 · 2^{m−4})` for `m ≥ 4`; from Theorems 1.1(1) and 1.4 of the paper. -/
theorem p4_thm11_1 : stmt_p4_thm11_1 := P4Thm11.p4_thm11_1_of thm_alpha4 thm_alpha5_cons

/-- [Tom26d, Theorem 1.1(2)]: `M_{F,4}(r) = ⌊3r/2⌋` for `r ≤ 8`, `M_{F,4}(11) ≤ 17` and `M_{F,4}(12) ≤ 19`. -/
theorem p4_thm11_2 : stmt_p4_thm11_2 := P4Thm11.p4_thm11_2_of thm_alpha4 thm_alpha4_exact_ne9

/-- **Proposition 3.1** (the bilinear syzygy lemma) in the generality of the paper: both Krylov stages consist of
right-singular blocks `L_{ε_i}` and zero columns, with `k_Q = r_{1Q}` and `k'_R = r'_{1R}`; then
`N ≤ r − s_Q − s'_R`. -/
theorem prop31_gen : SyzGen.stmt_prop31_gen :=
  SyzGen.prop31_gen_of (SyzGen.decomp_gen_of ClaimAG.claimA_gen SyzGen.kernel_gen) dim2

/-- Lemmas 2.2 and 2.3 with the extra parameters, in the generality of Proposition 3.1. -/
theorem krylov_params_ext_gen : SyzGen.stmt_krylov_params_ext_gen :=
  SyzGen.krylov_params_ext_gen_of_decomp (SyzGen.decomp_gen_of ClaimAG.claimA_gen SyzGen.kernel_gen) dim2 kcf span3

/-- **Theorem 1.1(2)** in full: `M_{F,4}(r) = ⌊3r/2⌋` for `r ∈ {0, …, 10} ∪ {12}`, over every field. The rank `r = 9`
is the case analysis of the proof (frame, branch certificates and four compressions of size `13`). -/
theorem thm_alpha4_exact : stmt_thm_alpha4_exact :=
  R9.thm_alpha4_exact_of_parts R9Alg.r9_branch R9.r9_frame R9Comp.r9_comp

/-- `M(r)` (no bound on the dimension) is a maximum: the set of values is bounded. -/
theorem mf_bddAbove : stmt_mf_bddAbove := MrComp.mf_bddAbove

/-- Witnesses over every field: matrix spaces with `(crk, ncrk) = (6, 10), (7, 11), (8, 13), (9, 14), (10, 16),
(12, 20)`. -/
theorem witness_table : stmt_witness_table := MrComp.witness_table

/-- Lower bounds `M(6) ≥ 10`, `M(7) ≥ 11`, `M(8) ≥ 13`, `M(9) ≥ 14`, `M(10) ≥ 16`, `M(12) ≥ 20`. -/
theorem mf_lower : stmt_mf_lower := MrComp.mf_lower

/-- **Theorem 1.1(2)**, the comparison: `M_{F,4}(r) < M(r)` for `r ∈ {6, 7, 8, 9, 10, 12}` and
`M_{F,4}(12) ≤ M(12) − 2`. -/
theorem mr_comparison : stmt_mr_comparison := MrComp.mr_comparison_of_exact thm_alpha4_exact

/-- **Lemma 2.2(1)**, the block normal form of `Q`. -/
theorem lem22_normal_form : NF.stmt_lem22_normal_form := NF22.lem22_normal_form

/-- **Lemma 2.2(3)**, the row form of `R`. -/
theorem lem22_row_form : NF.stmt_lem22_row_form := NF22.lem22_row_form

/-- **Lemma 2.3**, the block normal form of the second stage, with part (1). -/
theorem lem23_normal_form : NF.stmt_lem23_normal_form := NF.lem23_normal_form

/-- **Lemma 2.3**, `r′_R ≥ 1` when `N > r/2`. -/
theorem lem23_rR_pos : NF.stmt_lem23_rR_pos := NF.lem23_rR_pos

/-- **Lemma 2.2(1)** for every spanning triple (`dim Q(L) ≤ 3`). -/
theorem lem22_normal_form_gen : NF.stmt_lem22_normal_form_gen := NF22.lem22_normal_form_gen

/-- **Lemma 2.2(3)** for every spanning triple. -/
theorem lem22_row_form_gen : NF.stmt_lem22_row_form_gen := NF22.lem22_row_form_gen

/-- **Lemma 2.3**, the block normal form and part (1), for every spanning triple (`dim R_{2,bot} ≤ 3`). -/
theorem lem23_normal_form_gen : NF.stmt_lem23_normal_form_gen := NF.lem23_normal_form_gen

end KDV
