import KDV.NF23B
import KDV.NF22D

/-!
# The block normal form of Lemma 2.3 (`stmt_lem23_normal_form`)

The second-stage form (`NF23P.exists_form23`, from Lemma 2.2(1) applied to `R_{2,bot}ᵀ`) together with Lemma 2.3(1)
(`NF23P.part1`) is the normal form `NF23`.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

/-- **[the paper, Lemma 2.3], the block normal form**, from Lemma 2.2(1). -/
theorem lem23_normal_form_of (h22 : stmt_lem22_normal_form) : stmt_lem23_normal_form := by
  intro K _ _ r c b L _ _ B₀ B₁ B₂ F kt c'' eW W _ _ hRQ2 B₀' B₁' B₂' h₀ h₁ h₂ hspan hli hmax hpos
  obtain ⟨G⟩ := NF23P.exists_form23 h22 L F eW W B₀' B₁' B₂' h₀ h₁ h₂ hspan hli hmax hpos
  obtain ⟨P⟩ := NF23P.part1 L F eW W hRQ2 B₀' B₁' B₂' h₀ h₁ h₂ hspan G
  exact ⟨⟨G.m, G.ε, G.z0, G.q, G.n, G.a, G.hε, G.eS, G.eR, G.U, G.W₂, G.hU, G.hW₂, G.P₁, G.P₂, G.QQ₁, G.QQ₂,
    G.R2a1, G.R2b1, G.form, G.crk22, G.crkQQ, G.hLQ, G.hq, P.kR, P.q₂, P.eQ, P.W', P.hW', P.hQ2b, P.crk2b,
    P.drow2b, P.ncrk2b, P.kR_le, P.hRQ⟩⟩

/-- **[the paper, Lemma 2.3], the block normal form.** -/
theorem lem23_normal_form : stmt_lem23_normal_form := lem23_normal_form_of NF22.lem22_normal_form

end NF
end KDV
