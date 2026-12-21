import KDV.L23CA
import KDV.L23BWrap

/-!
# Lemma 2.3(4)–(5), the consequences (`stmt_lem23_cons`)

From the matrix-level assertions (`L23M.nbig_*`, `L23M.ntilde_*`, `L23M.a_eq`), the span bounds of Lemma 2.3(3)
(`L23B.dcolL_Q2b1L_ge`, `L23B.drowL_R1top_ge`) and [Tom26c, Theorem 1.4(2), (3)] for the families `𝒩_BIG`, `𝒩̃`
(`L23C.transfer_ub`, `L23C.transfer_span`).
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen L23M L23C

/-- **Lemma 2.3(4) and (5)**, the consequences (`stmt_lem23_cons`). -/
theorem lem23_cons : stmt_lem23_cons := by
  intro K _ _ r c b L hA hrk N B₀ B₁ B₂ hB₀ hB₁ hB₂ hspan F kt c'' eW W hW hW0 hRQ0 _hkt hdkt B₀' B₁' B₂' hB₀'
    hB₁' hB₂' hspan' _hmax _hpos G
  have hN : N = (EightFifths.ncrkB L : ℤ) - r := rfl
  -- `𝒩_BIG`
  have hb1 := nbig_ncrk G hA hrk hspan hspan' hW hW0
  have hb2 := nbig_crk G hA hrk hB₀' hB₁' hB₂' hspan hspan' hW0
  have hb3 := nbig_drow G hW hW0 hspan'
  have hb4 := nbig_dcol G hW hW0 hdkt
  have hbu : 2 * NF.ncrkL L (NBigNF G) ≤ 3 * crkL L (NBigNF G) := transfer_ub (NBigL G) (nbig_dim G hspan)
  have hbs : (dcolL L (NBigNF G) : ℤ) ≤ 3 * (2 * (crkL L (NBigNF G) : ℤ) - NF.ncrkL L (NBigNF G)) ∧
      (drowL L (NBigNF G) : ℤ) ≤ 3 * (2 * (crkL L (NBigNF G) : ℤ) - NF.ncrkL L (NBigNF G)) :=
    transfer_span (NBigL G) (nbig_dim G hspan)
  -- `𝒩̃`
  have ht1 := ntilde_ncrk G
  have ht2 := ntilde_crk G hA hrk hB₀ hB₁ hB₂ hB₀' hB₁' hB₂' hspan hspan' hW0 hRQ0
  have ht3 := ntilde_dcol G hW hW0 hdkt
  have ht4 := ntilde_drow G
  have hts : (dcolL L (NTildeNF G) : ℤ) ≤ 3 * (2 * (crkL L (NTildeNF G) : ℤ) - NF.ncrkL L (NTildeNF G)) ∧
      (drowL L (NTildeNF G) : ℤ) ≤ 3 * (2 * (crkL L (NTildeNF G) : ℤ) - NF.ncrkL L (NTildeNF G)) :=
    transfer_span (NTildeL G) (ntilde_dim G hspan)
  have ha := a_eq G
  -- Lemma 2.3(3)
  have hq := L23B.dcolL_Q2b1L_ge F eW W hRQ0 hB₀' hB₁' hB₂' hspan' G
  have hr := L23B.drowL_R1top_ge hA hrk hB₀ hB₁ hB₂ hspan F eW W hW hW0 hdkt
  obtain ⟨hbs1, hbs2⟩ := hbs
  obtain ⟨hts1, hts2⟩ := hts
  rw [hN]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end NF
end KDV
