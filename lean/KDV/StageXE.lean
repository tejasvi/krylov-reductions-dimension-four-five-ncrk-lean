import KDV.StageX
import KDV.StageE4B

/-!
# The explicit Krylov stage, with the bound `r_{Q_Q} ≤ m₁⁽¹⁾ + z₀`

`stmt_stage_explicit` from `[Tom26c, Theorem 1.4(1)]` and the Kronecker canonical form: `stage_explicit_of` with the
bound `RQQBound` (`rqq_bound`).
-/

namespace KDV

/-- **The explicit Krylov stage.** -/
theorem stage_explicit (h2 : H_dim2) (hK : H_KCF) : Syz.stmt_stage_explicit :=
  stage_explicit_of h2 hK rqq_bound

end KDV
