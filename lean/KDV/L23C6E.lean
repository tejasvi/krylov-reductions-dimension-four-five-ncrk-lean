import KDV.L23C6D
import KDV.SpecL23C
import KDV.KCFMain
import KDV.Dim2

/-!
# Lemma 2.3(2): the `z₀`-elimination bounds (`stmt_lem23_z0`)

The first-stage bound `N ≤ r_Q + s_Q − z_{0Q} − k_Q` (`L23C6.z0_stage1`) and the second-stage bound
`N − k_Q ≤ r_R' + s_R' − z_{0R}' − k_R'` (`L23C6.z0_stage2`), with `[Tom26c, Theorem 1.4(1)]` from the Kronecker
canonical form (`Dim2.h_dim2_of_kcf kcf`).
-/

namespace KDV
namespace L23C6

open NF

/-- **Lemma 2.3(2)**, the `z₀`-elimination bounds of both stages. -/
theorem lem23_z0 : stmt_lem23_z0 := by
  intro K _ _ r c b L hA hrk N B₀ B₁ B₂ h₀ h₁ h₂ hspan F kt c'' eW W hW hW0 hRQ2 _hcrk hdcol B₀' B₁' B₂' h₀' h₁'
    h₂' hspan' _hmax _hpos G
  have h2 : H_dim2 := Dim2.h_dim2_of_kcf kcf
  exact ⟨z0_stage1 h2 hA hrk h₀ h₁ h₂ hspan F eW W hW hW0 hdcol,
    z0_stage2 h2 hA hrk F eW W hW hW0 hRQ2 h₀' h₁' h₂' hspan' G⟩

end L23C6
end KDV
