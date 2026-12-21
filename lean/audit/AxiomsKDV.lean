import KDV

/-!
# Axioms and statement checks for the formalized results of the paper
-/

#print axioms KDV.lem_residual
#print axioms KDV.dim2_of_kcf
#print axioms KDV.span3_of_kcf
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
#print axioms KDV.thm_alpha5
#print axioms KDV.thm_alpha5_cons

example : KDV.stmt_lem_residual := KDV.lem_residual
example (hK : KDV.H_KCF) : KDV.H_dim2 := KDV.dim2_of_kcf hK
example (hK : KDV.H_KCF) : KDV.H_span3 := KDV.span3_of_kcf hK
example (hK : KDV.H_KCF) : KDV.stmt_dim3_ub := KDV.dim3_ub hK
example (hK : KDV.H_KCF) : KDV.stmt_krylov_comp := KDV.krylov_comp hK
example (hK : KDV.H_KCF) : KDV.stmt_eight_fifths := KDV.eight_fifths hK
example (hK : KDV.H_KCF) : KDV.stmt_stage := KDV.krylov_stage hK
example (hK : KDV.H_KCF) : KDV.stmt_krylov_params := KDV.krylov_params hK
example (hK : KDV.H_KCF) : KDV.stmt_thm_alpha4 := KDV.thm_alpha4 hK
example (hK : KDV.H_KCF) : KDV.stmt_thm_alpha4_cons := KDV.thm_alpha4_cons hK
example (hK : KDV.H_KCF) : KDV.stmt_thm_alpha4_exact_part := KDV.thm_alpha4_exact_part hK
example (hK : KDV.H_KCF) : KDV.stmt_thm_4d_span1 := KDV.thm_4d_span1 hK
example (hK : KDV.H_KCF) : KDV.stmt_thm_4d_span2 := KDV.thm_4d_span2 hK
example (hK : KDV.H_KCF) : KDV.stmt_thm_alpha5 := KDV.thm_alpha5 hK
example (hK : KDV.H_KCF) : KDV.stmt_thm_alpha5_cons := KDV.thm_alpha5_cons hK
