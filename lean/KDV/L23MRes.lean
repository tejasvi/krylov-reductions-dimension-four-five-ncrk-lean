import KDV.L23MC
import KDV.Dim3
import KDV.Dim2
import KDV.KCFMain

/-!
# Lemma 2.2(3): the residual matrix `ℳ` (`stmt_lem22_residual`)

`crk(ℳ) ≤ r − r_R + k_t − s*` (`L23M.res_crk`), `d^col(ℳ) ≥ d_Q − p_Q* + k_t` (`L23M.res_dcol`), and
`2N ≤ 3 r_R − k_t`, `N ≤ k_t + r − p_Q*` (`L23M.res_N`, with [Tom26c, Theorem 1.4(2)] `KDV.dim3_ub_of`
from `KDV.Dim2.h_dim2_of_kcf KDV.kcf`).
-/

namespace KDV
namespace NF

/-- **Lemma 2.2(3)**, the residual matrix (`stmt_lem22_residual`). -/
theorem lem22_residual : stmt_lem22_residual := by
  intro K _ _ r c b L hA hrk N B₀ B₁ B₂ hB₀ hB₁ hB₂ hspan F kt c'' eW W hW hW0 hkt hdkt
  have hN : N = (EightFifths.ncrkB L : ℤ) - r := rfl
  obtain ⟨h1, h2⟩ := L23M.res_N (KDV.dim3_ub_of (KDV.Dim2.h_dim2_of_kcf KDV.kcf)) hA hrk hspan F eW W hW hW0 hkt
  rw [hN]
  exact ⟨L23M.res_crk hA hrk hB₀ hB₁ hB₂ hspan F hkt, L23M.res_dcol hspan F hdkt, h1, h2⟩

end NF
end KDV
