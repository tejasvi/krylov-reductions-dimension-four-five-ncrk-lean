import KDV.Main
import KDV.Thm11
import KDV.KrylovParams
import KDV.Exact
import KDV.Dim2
import KDV.Span3
import KDV.Spec7

/-!
# The formalized results of the paper

The only premise is `H_KCF`, the consequence of the Kronecker canonical form of a matrix pencil stated in
`KDV.Spec4`. The two tools of the paper from [Tom26c], Theorem 1.4(1) (`H_dim2`) and Theorem 1.4(3) (`H_span3`), are
derived from it (`dim2_of_kcf`, `span3_of_kcf`).
-/

namespace KDV

/-- [Tom26c, Theorem 1.4(1)]: a matrix space of dimension `≤ 2` over an algebraically closed field has
`ncrk = crk`; derived from the Kronecker canonical form. -/
theorem dim2_of_kcf (hK : H_KCF) : H_dim2 := Dim2.h_dim2_of_kcf hK

/-- [Tom26c, Theorem 1.4(3)], the `3`-dimensional column-span inequality; derived from the Kronecker canonical
form. -/
theorem span3_of_kcf (hK : H_KCF) : H_span3 := Span3.h_span3_of_kcf hK

/-- [Tom26c, Theorem 1.4(2)], upper bound `ncrk ≤ ⌊3 crk/2⌋` in dimension `≤ 3`. -/
theorem dim3_ub (hK : H_KCF) : stmt_dim3_ub := dim3_ub_of (dim2_of_kcf hK)

/-- **Lemma 2.2(2)**: the compression inequality of the first Krylov stage. -/
theorem krylov_comp (hK : H_KCF) : stmt_krylov_comp := krylov_comp_of hK

/-- **Lemma 2.2(3)**, the single-stage bound: `ncrk(L) ≤ (8/5) crk(L)` for `dim_F(L) ≤ 4`, every field. -/
theorem eight_fifths (hK : H_KCF) : stmt_eight_fifths :=
  EightFifths.eight_fifths_of' (dim2_of_kcf hK) (krylov_comp_of hK)

/-- **Lemmas 2.2 and 2.3**: the terminal parameters of one Krylov stage. -/
theorem krylov_stage (hK : H_KCF) : stmt_stage := stage_of (dim2_of_kcf hK) hK

/-- **Lemmas 2.2 and 2.3**: the parameters of the two-stage Krylov reduction and their inequalities. -/
theorem krylov_params (hK : H_KCF) : stmt_krylov_params :=
  krylov_params_of (dim2_of_kcf hK) (span3_of_kcf hK) hK

/-- **Theorem 1.1(1)**: `ncrk_F(L) = ncrk(L) ≤ (259/162) crk(L)` for `dim_F(L) ≤ 4`, every field. -/
theorem thm_alpha4 (hK : H_KCF) : stmt_thm_alpha4 :=
  Thm11.thm_alpha4_of (krylov_params hK)

/-- **Theorem 1.1(1)**, consequences. -/
theorem thm_alpha4_cons (hK : H_KCF) : stmt_thm_alpha4_cons :=
  thm_alpha4_cons_of (thm_alpha4 hK)

/-- **Theorem 1.1(2)** at `r ≤ 6`, `r = 8` and `r = 10`. -/
theorem thm_alpha4_exact_part (hK : H_KCF) : stmt_thm_alpha4_exact_part :=
  fun F _ r hr => Exact.thm_alpha4_exact_part (thm_alpha4 hK) F r hr

/-- **Theorem 1.3(1)**. -/
theorem thm_4d_span1 (hK : H_KCF) : stmt_thm_4d_span1 := Span1.thm_4d_span1_of_dim2 (dim2_of_kcf hK)

/-- **Theorem 1.3(2)**. -/
theorem thm_4d_span2 (hK : H_KCF) : stmt_thm_4d_span2 :=
  Thm11.thm_4d_span2_of (krylov_params hK)

/-- **Theorem 1.4(1)**: `ncrk_F(L) = ncrk(L) ≤ (6385/3564) crk(L)` for `dim_F(L) ≤ 5`, every field. -/
theorem thm_alpha5 (hK : H_KCF) : stmt_thm_alpha5 :=
  Alpha5.thm_alpha5_of (thm_alpha4 hK) (thm_4d_span2 hK)

/-- **Theorem 1.4**, consequences (including the values of Theorem 1.4(2)). -/
theorem thm_alpha5_cons (hK : H_KCF) : stmt_thm_alpha5_cons :=
  thm_alpha5_cons_of (thm_alpha5 hK)

end KDV
