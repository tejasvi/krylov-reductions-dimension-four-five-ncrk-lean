import KDV.KCFMin
import KDV.KCFSplit
import KDV.KCFGen
import KDV.KCF

/-!
# The Kronecker reduction of the singular part of a matrix pencil

`kcf_inf`: over every infinite field, a pencil `x M₁ + y M₂` is strictly equivalent to the direct sum of a part of
full column rank at some point, right-singular blocks `L_ε` (`ε ≥ 1`) and a zero block (`H_KCF'`). In particular
`H_KCF` (`kcf`), the consequence of the Kronecker canonical form used by the paper, holds.
-/

namespace KDV

/-- The Kronecker reduction of the singular part of a matrix pencil, over every infinite field. -/
theorem kcf_inf : H_KCF' := KCF.kcf'_of KCFMin.kcf_min (kcf_split_of KCFMin.kcf_min) KCFGen.kcf_gen

/-- `H_KCF`, the consequence of the Kronecker canonical form used by the paper. -/
theorem kcf : H_KCF := KCF.kcf_of' kcf_inf

end KDV
