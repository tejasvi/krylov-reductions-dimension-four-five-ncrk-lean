import KDV.Main
import KDV.Thm11
import KDV.KrylovParams
import KDV.Exact
import KDV.Dim2
import KDV.Span3
import KDV.Spec7
import KDV.Remark13
import KDV.P3Thm14
import KDV.SpecP3D
import KDV.KCFMain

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
theorem p3_dim3_full : stmt_p3_dim3_full := ⟨P3.p3_dim3 kcf, MLNC.thm_dim3_exact⟩

/-- [Tom26c, Theorem 1.4(3)]: the `3`-dimensional column-span inequality (its sharpness is not stated). -/
theorem p3_span3 : stmt_p3_span3 := P3.p3_span3 kcf

/-- [Tom26c, Theorem 1.4(4)]. -/
theorem p3_dim4 : stmt_p3_dim4 := P3.p3_dim4 kcf

end KDV
