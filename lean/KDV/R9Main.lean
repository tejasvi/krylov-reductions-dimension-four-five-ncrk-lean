import KDV.R9Int
import KDV.SpecR9
import KDV.R9Struct
import KDV.Syz
import KDV.Exact3
import KDV.StageXE
import KDV.KCFMain
import KDV.Dim2
import KDV.Span3
import KDV.Prop31L
import KDV.ClaimA
import KDV.ClaimB
import KDV.SyzDecomp
import KDV.SyzKernel
import KDV.KrylovParams
import KDV.Thm11

/-!
# Theorem 1.1(2) of the paper from the structure statement at `r = 9`

* `r9_core`: a normalized `L` (`dim L ≤ 4`, `diag(I₉, 0) ∈ L`, all ranks `≤ 9`) over an algebraically closed field
  has `ncrk(L) ≤ 13`. If `ncrk(L) ≥ 14`, the integer forcing (`r9_forced`) supplies the explicit data of both stages
  at `k = 1` with `codim U = 2` and `codim U₂ = 1`, and `stmt_r9_struct` gives `ncrk(L) ≤ 13`.
* `mfm4_9_le`: `M_{F,4}(9) ≤ 13` over every field (base change to `F̄` and normalization, `Syz.syz_mfm4_le_of`).
* `r9_exact_of`: `stmt_thm_alpha4_exact` from `M_{F,4}(9) = 13` (with `Lower.mfm4_lb`) and
  `stmt_thm_alpha4_exact_ne9` at the other ranks.
* `thm_alpha4_exact_of_r9 (h : stmt_r9_struct) : stmt_thm_alpha4_exact`: the same with the proved inputs (the
  Kronecker canonical form `kcf`, `[Tom26c, Theorem 1.4(1), (3)]`, the explicit stage interface, Proposition 3.1,
  Theorems 1.1(1) and 1.2 and `M_{F,4}(12) = 18`), wired as in `KDV.MainV`; `thm_alpha4_exact_of_parts` from the
  three parts (`R9Struct.r9_struct_of`).
-/

namespace KDV
namespace R9

open Matrix Module MLNC KDV.EightFifths

section

variable {K : Type} [Field K]

/-- **`ncrk(L) ≤ 13`** for a normalized `L` with `r = 9`. -/
theorem r9_core (h : stmt_r9_struct) (hstx : Syz.stmt_stage_explicit) (h2 : H_dim2) (h3 : H_span3)
    [IsAlgClosed K] {c b : ℕ} (L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ 9) :
    ncrkB L ≤ 13 := by
  by_cases hN : 9 + 5 ≤ ncrkB L
  · obtain ⟨U, V, D₁, DC, U₂, V₂, hQ, ex1, hUV₂, ex2, -, -, -, hU, -, -, -, hU₂, -, -⟩ :=
      r9_forced hstx h2 h3 L hdim hA hrk rfl hN
    exact h K c b L hdim hA hrk U V D₁ DC U₂ V₂ hQ ex1 hUV₂ ex2 (by omega) (by omega)
  · omega

end

/-- **`M_{F,4}(9) ≤ 13`** over every field. -/
theorem mfm4_9_le (h : stmt_r9_struct) (hstx : Syz.stmt_stage_explicit) (h2 : H_dim2) (h3 : H_span3)
    (F : Type) [Field F] : MFm F 4 9 ≤ 13 :=
  Syz.syz_mfm4_le_of F 9 13 fun _ _ _ _ L₂ hd hA hr => r9_core h hstx h2 h3 L₂ hd hA hr

/-- **Theorem 1.1(2)** from `stmt_r9_struct` and Theorem 1.1(2) at the other ranks. -/
theorem r9_exact_of (h : stmt_r9_struct) (hstx : Syz.stmt_stage_explicit) (h2 : H_dim2) (h3 : H_span3)
    (hne9 : stmt_thm_alpha4_exact_ne9) : stmt_thm_alpha4_exact := by
  intro F _ r hr
  by_cases h9 : r = 9
  · subst h9
    exact le_antisymm ((mfm4_9_le h hstx h2 h3 F).trans (by norm_num)) (Lower.mfm4_lb F 9)
  · exact hne9 F r (by omega)

/-- **Theorem 1.1(2)** of the paper (`M_{F,4}(r) = ⌊3r/2⌋` for `r ∈ {0, …, 10} ∪ {12}`) from the structure statement
at `r = 9`. -/
theorem thm_alpha4_exact_of_r9 (h : stmt_r9_struct) : stmt_thm_alpha4_exact := by
  have h2 : H_dim2 := Dim2.h_dim2_of_kcf kcf
  have h3 : H_span3 := Span3.h_span3_of_kcf kcf
  have hstx : Syz.stmt_stage_explicit := stage_explicit h2 kcf
  have hpar : Syz.stmt_krylov_params_ext :=
    ParamsExt.krylov_params_ext_of hstx
      (prop31_of (Syz.decomp_of ClaimA.claimA (Syz.kernel_of ClaimA.claimA ClaimB.claimB))) h2 h3
  have hne9 : stmt_thm_alpha4_exact_ne9 :=
    Exact3.thm_alpha4_exact_ne9_of (Thm11.thm_alpha4_of (krylov_params_of h2 h3 kcf)) (Syz.thm_syzygy_of hpar)
      (Syz.thm_alpha4_exact_12_of hpar)
  exact r9_exact_of h hstx h2 h3 hne9

/-- **Theorem 1.1(2)** of the paper from the frame, the case analysis and the compressions at `r = 9`. -/
theorem thm_alpha4_exact_of_parts (hA : stmt_r9_branch) (hB : stmt_r9_frame) (hC : stmt_r9_comp) :
    stmt_thm_alpha4_exact :=
  thm_alpha4_exact_of_r9 (r9_struct_of hA hB hC)

end R9
end KDV
