import KDV.SpecP3
import MLNC.Spec5

/-!
# [Tom26c, Theorem 1.4(2)] in full

The upper bound `ncrk ≤ ⌊3 crk/2⌋` in dimension `≤ 3` over every field with `α_F(3) = 3/2` (`stmt_p3_dim3`), and its
exactness for every field and every rank (`MLNC.stmt_thm_dim3_exact`, from the included MLNC record).
-/

namespace KDV

/-- **[Tom26c, Theorem 1.4(2)]**: the upper bound and its exactness. -/
def stmt_p3_dim3_full : Prop := stmt_p3_dim3 ∧ MLNC.stmt_thm_dim3_exact

end KDV
