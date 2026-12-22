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
#print axioms KDV.lem22_residual
#print axioms KDV.lem23_matrix
#print axioms KDV.lem23_span
#print axioms KDV.prop31_decomp
#print axioms KDV.krylov_kernel
#print axioms KDV.prop31_ncrk_eq
#print axioms KDV.prop31_nbig_le
#print axioms KDV.lem21_residual_explicit
#print axioms KDV.lem21_alpha_Q
#print axioms KDV.lem21_alpha_R
#print axioms KDV.lem22_rQQ
#print axioms KDV.lem22_residual_ext
#print axioms KDV.lem23_rRp
#print axioms KDV.lem23_dcolR
#print axioms KDV.lem23_cons
#print axioms KDV.lem23_z0
#print axioms KDV.prop31_decomp_L
#print axioms KDV.lem22_krylov_nf
#print axioms KDV.lem23_krylov_nf
#print axioms KDV.prop31_nf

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
example : KDV.NF.stmt_lem22_residual := KDV.lem22_residual
example : KDV.NF.stmt_lem23_matrix := KDV.lem23_matrix
example : KDV.NF.stmt_lem23_span := KDV.lem23_span
example : KDV.SyzGen.stmt_decomp_gen := KDV.prop31_decomp
example : KDV.KryK.stmt_krylov_kernel := KDV.krylov_kernel
example : KDV.SyzGen.stmt_prop31_ncrk_eq := KDV.prop31_ncrk_eq
example : KDV.SyzGen.stmt_prop31_nbig_le := KDV.prop31_nbig_le
example : KDV.stmt_lem21_residual_explicit := KDV.lem21_residual_explicit
example : KDV.stmt_lem21_alpha_Q := KDV.lem21_alpha_Q
example : KDV.stmt_lem21_alpha_R := KDV.lem21_alpha_R
example : KDV.NF.stmt_lem22_rQQ := KDV.lem22_rQQ
example : KDV.NF.stmt_lem22_residual_ext := KDV.lem22_residual_ext
example : KDV.NF.stmt_lem23_rRp := KDV.lem23_rRp
example : KDV.NF.stmt_lem23_dcolR := KDV.lem23_dcolR
example : KDV.NF.stmt_lem23_cons := KDV.lem23_cons
example : KDV.NF.stmt_lem23_z0 := KDV.lem23_z0
example : KDV.SyzGen.stmt_prop31_decomp_L := KDV.prop31_decomp_L
example : KDV.NF.stmt_lem22_krylov_nf := KDV.lem22_krylov_nf
example : KDV.NF.stmt_lem23_krylov_nf := KDV.lem23_krylov_nf
example : KDV.NF.stmt_prop31_nf := KDV.prop31_nf
