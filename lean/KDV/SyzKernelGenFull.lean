import KDV.SyzKernelGen
import KDV.ClaimAG
import KDV.ClaimBG

/-! # The general kernel step: `kernel_gen_of` applied to Claim A, Claim B and the row-vector lemma. -/

namespace KDV
namespace SyzGen

/-- **The kernel step** of Proposition 3.1 for general blocks and zero columns. -/
theorem kernel_gen : stmt_kernel_gen := kernel_gen_of ClaimAG.claimA_gen ClaimBG.claimB_gen ClaimBG.rowvec_gen

end SyzGen
end KDV
