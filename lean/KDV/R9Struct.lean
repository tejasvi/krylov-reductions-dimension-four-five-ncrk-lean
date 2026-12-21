import KDV.SpecR9

/-!
# `ncrk(L) ≤ 13` at `r = 9` from the three parts

`r9_struct_of (hA : stmt_r9_branch) (hB : stmt_r9_frame) (hC : stmt_r9_comp) : stmt_r9_struct`: given the explicit
data of both stages, if `ncrk(L) ≥ 14` then the frame exists (`stmt_r9_frame`), its algebraic data fall into a branch
(`stmt_r9_branch`, with `Infinite K` from `IsAlgClosed K`), and the branch gives a compression of size `13`
(`stmt_r9_comp`), a contradiction; otherwise `ncrk(L) ≤ 13` directly.
-/

namespace KDV
namespace R9

/-- **`stmt_r9_struct`** from the case analysis, the frame and the compressions. -/
theorem r9_struct_of (hA : stmt_r9_branch) (hB : stmt_r9_frame) (hC : stmt_r9_comp) : stmt_r9_struct := by
  intro K _ _ c b L hdim hAL hrk U V D₁ DC U₂ V₂ hQ ex1 hQ₂ ex2 hU hU₂
  by_contra hcon
  obtain ⟨F⟩ := hB K c b L hdim hAL hrk (by omega) U V D₁ DC U₂ V₂ hQ ex1 hQ₂ ex2 hU hU₂
  exact hcon (hC K c b L F (hA K F.d F.rel))

end R9
end KDV
