import KDV.L23MF

/-!
# Lemma 2.3(4)–(5): the residual submatrices `𝒩_BIG` and `𝒩̃` (`stmt_lem23_matrix`)

`𝒩_BIG`: `dim ≤ 3` (`L23M.nbig_dim`), `ncrk ≥ N` (`L23M.nbig_ncrk`), `crk ≤ r − r_Q + k_R' − s_R'`
(`L23M.nbig_crk`), `d^row ≥ k_R' + d_R − s_R' − r_{1R}'` (`L23M.nbig_drow`), `d^col ≥ k_Q + d^col(Q_{2b,1L})`
(`L23M.nbig_dcol`). `𝒩̃`: `dim ≤ 3` (`L23M.ntilde_dim`), `ncrk ≥ N − a` (`L23M.nbig_ncrk`, `L23M.ntilde_ncrk`),
`crk ≤ r_{1Q} + r_{1R}'` (`L23M.ntilde_crk`), `d^col ≥ k_Q + d^col(Q_{2b,1L})` (`L23M.ntilde_dcol`),
`d^row ≥ k_R' + d^row(R_{1,top})` (`L23M.ntilde_drow`). Finally `a = r − p_Q* − p_R'*` (`L23M.a_eq`).
-/

namespace KDV
namespace NF

/-- **Lemma 2.3(4) and (5)**, the residual submatrices (`stmt_lem23_matrix`). -/
theorem lem23_matrix : stmt_lem23_matrix := by
  intro K _ _ r c b L hA hrk N B₀ B₁ B₂ hB₀ hB₁ hB₂ hspan F kt c'' eW W hW hW0 hRQ0 _hkt hdkt B₀' B₁' B₂' hB₀' hB₁'
    hB₂' hspan' _hmax _hpos G
  have hN : N = (EightFifths.ncrkB L : ℤ) - r := rfl
  have h1 := L23M.nbig_ncrk G hA hrk hspan hspan' hW hW0
  have h2 := L23M.ntilde_ncrk G
  refine ⟨L23M.a_eq G, L23M.nbig_dim G hspan, ?_, L23M.nbig_crk G hA hrk hB₀' hB₁' hB₂' hspan hspan' hW0,
    L23M.nbig_drow G hW hW0 hspan', L23M.nbig_dcol G hW hW0 hdkt, L23M.ntilde_dim G hspan, ?_,
    L23M.ntilde_crk G hA hrk hB₀ hB₁ hB₂ hB₀' hB₁' hB₂' hspan hspan' hW0 hRQ0, L23M.ntilde_dcol G hW hW0 hdkt,
    L23M.ntilde_drow G⟩
  · rw [hN]
    exact h1
  · rw [hN]
    omega

end NF
end KDV
