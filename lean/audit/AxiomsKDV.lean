import KDV

/-!
# Axioms and statement checks for the formalized results of the paper
-/

#print axioms KDV.lem_residual
#print axioms KDV.kcf_inf
#print axioms KDV.kcf
#print axioms KDV.dim2
#print axioms KDV.span3
#print axioms KDV.dim3_ub
#print axioms KDV.krylov_comp
#print axioms KDV.eight_fifths
#print axioms KDV.krylov_stage
#print axioms KDV.krylov_params
#print axioms KDV.thm_alpha4
#print axioms KDV.thm_alpha4_cons
#print axioms KDV.thm_alpha4_exact_part
#print axioms KDV.thm_4d_span1
#print axioms KDV.thm_4d_span2
#print axioms KDV.thm_4d_span2_remark
#print axioms KDV.thm_alpha5
#print axioms KDV.thm_alpha5_cons
#print axioms KDV.p3_dim2
#print axioms KDV.p3_dim3_full
#print axioms KDV.p3_span3_full
#print axioms KDV.p3_dim4
#print axioms KDV.prop31
#print axioms KDV.krylov_params_ext
#print axioms KDV.thm_syzygy
#print axioms KDV.thm_alpha4_exact_12
#print axioms KDV.thm_alpha4_exact_ne9
#print axioms KDV.p4_thm11_1
#print axioms KDV.p4_thm11_2
#print axioms KDV.prop31_gen
#print axioms KDV.krylov_params_ext_gen
#print axioms KDV.thm_alpha4_exact
#print axioms KDV.mf_bddAbove
#print axioms KDV.witness_table
#print axioms KDV.mf_lower
#print axioms KDV.mr_comparison
#print axioms KDV.lem22_normal_form
#print axioms KDV.lem22_row_form
#print axioms KDV.lem23_normal_form
#print axioms KDV.lem23_rR_pos
#print axioms KDV.lem22_normal_form_gen
#print axioms KDV.lem22_row_form_gen
#print axioms KDV.lem23_normal_form_gen

example : KDV.stmt_lem_residual := KDV.lem_residual
example : KDV.H_KCF' := KDV.kcf_inf
example : KDV.H_KCF := KDV.kcf
example : KDV.H_dim2 := KDV.dim2
example : KDV.H_span3 := KDV.span3
example : KDV.stmt_dim3_ub := KDV.dim3_ub
example : KDV.stmt_krylov_comp := KDV.krylov_comp
example : KDV.stmt_eight_fifths := KDV.eight_fifths
example : KDV.stmt_stage := KDV.krylov_stage
example : KDV.stmt_krylov_params := KDV.krylov_params
example : KDV.stmt_thm_alpha4 := KDV.thm_alpha4
example : KDV.stmt_thm_alpha4_cons := KDV.thm_alpha4_cons
example : KDV.stmt_thm_alpha4_exact_part := KDV.thm_alpha4_exact_part
example : KDV.stmt_thm_4d_span1 := KDV.thm_4d_span1
example : KDV.stmt_thm_4d_span2 := KDV.thm_4d_span2
example : KDV.stmt_thm_4d_span2_remark := KDV.thm_4d_span2_remark
example : KDV.stmt_thm_alpha5 := KDV.thm_alpha5
example : KDV.stmt_thm_alpha5_cons := KDV.thm_alpha5_cons
example : KDV.stmt_p3_dim2 := KDV.p3_dim2
example : KDV.stmt_p3_dim3_full := KDV.p3_dim3_full
example : KDV.stmt_p3_span3_full := KDV.p3_span3_full
example : KDV.stmt_p3_dim4 := KDV.p3_dim4
example : KDV.Syz.stmt_prop31 := KDV.prop31
example : KDV.Syz.stmt_krylov_params_ext := KDV.krylov_params_ext
example : KDV.stmt_thm_syzygy := KDV.thm_syzygy
example : KDV.Syz.stmt_thm_alpha4_exact_12 := KDV.thm_alpha4_exact_12
example : KDV.stmt_thm_alpha4_exact_ne9 := KDV.thm_alpha4_exact_ne9
example : KDV.stmt_p4_thm11_1 := KDV.p4_thm11_1
example : KDV.stmt_p4_thm11_2 := KDV.p4_thm11_2
example : KDV.SyzGen.stmt_prop31_gen := KDV.prop31_gen
example : KDV.SyzGen.stmt_krylov_params_ext_gen := KDV.krylov_params_ext_gen
example : KDV.stmt_thm_alpha4_exact := KDV.thm_alpha4_exact
example : KDV.stmt_mf_bddAbove := KDV.mf_bddAbove
example : KDV.stmt_witness_table := KDV.witness_table
example : KDV.stmt_mf_lower := KDV.mf_lower
example : KDV.stmt_mr_comparison := KDV.mr_comparison
example : KDV.NF.stmt_lem22_normal_form := KDV.lem22_normal_form
example : KDV.NF.stmt_lem22_row_form := KDV.lem22_row_form
example : KDV.NF.stmt_lem23_normal_form := KDV.lem23_normal_form
example : KDV.NF.stmt_lem23_rR_pos := KDV.lem23_rR_pos
example : KDV.NF.stmt_lem22_normal_form_gen := KDV.lem22_normal_form_gen
example : KDV.NF.stmt_lem22_row_form_gen := KDV.lem22_row_form_gen
example : KDV.NF.stmt_lem23_normal_form_gen := KDV.lem23_normal_form_gen
