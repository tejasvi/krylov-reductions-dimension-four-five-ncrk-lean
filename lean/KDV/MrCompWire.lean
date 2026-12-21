import KDV.MrComp
import KDV.R9Main

/-!
# The comparison with `M(r)`: hypothesis-free away from `r = 9`, and from the structure statement at `r = 9`

* `mr_comparison_ne9 : stmt_mr_comparison_ne9`: the comparison at `r ∈ {6, 7, 8, 10, 12}`, with no hypothesis
  (Theorem 1.1(2) at `r ≠ 9` wired as in `KDV.MainV`).
* `mr_comparison_of_r9 (h : R9.stmt_r9_struct)` and `mr_comparison_of_parts` (the frame, the case analysis and the
  compressions at `r = 9`): the full comparison through `R9.thm_alpha4_exact_of_r9` (the theorem `KDV.mr_comparison` in
  `KDV.MainV` applies it to the proved Theorem 1.1(2)).
-/

namespace KDV
namespace MrComp

/-- **Theorem 1.1(2) at `r ∈ {0, …, 8} ∪ {10, 12}`**, wired from the proved inputs as in `KDV.MainV`. -/
theorem thm_alpha4_exact_ne9_wired : stmt_thm_alpha4_exact_ne9 := by
  have h2 : H_dim2 := Dim2.h_dim2_of_kcf kcf
  have h3 : H_span3 := Span3.h_span3_of_kcf kcf
  have hpar : Syz.stmt_krylov_params_ext :=
    ParamsExt.krylov_params_ext_of (stage_explicit h2 kcf)
      (prop31_of (Syz.decomp_of ClaimA.claimA (Syz.kernel_of ClaimA.claimA ClaimB.claimB))) h2 h3
  exact Exact3.thm_alpha4_exact_ne9_of (Thm11.thm_alpha4_of (krylov_params_of h2 h3 kcf)) (Syz.thm_syzygy_of hpar)
    (Syz.thm_alpha4_exact_12_of hpar)

/-- **The comparison with `M(r)` at `r ∈ {6, 7, 8, 10, 12}`**, with no hypothesis. -/
theorem mr_comparison_ne9 : stmt_mr_comparison_ne9 := mr_comparison_ne9_of thm_alpha4_exact_ne9_wired

/-- **The comparison** from `stmt_r9_struct`. -/
theorem mr_comparison_of_r9 (h : R9.stmt_r9_struct) : stmt_mr_comparison :=
  mr_comparison_of_exact (R9.thm_alpha4_exact_of_r9 h)

/-- **The comparison** from the three parts at `r = 9`. -/
theorem mr_comparison_of_parts (hA : R9.stmt_r9_branch) (hB : R9.stmt_r9_frame) (hC : R9.stmt_r9_comp) :
    stmt_mr_comparison :=
  mr_comparison_of_exact (R9.thm_alpha4_exact_of_parts hA hB hC)

end MrComp
end KDV
