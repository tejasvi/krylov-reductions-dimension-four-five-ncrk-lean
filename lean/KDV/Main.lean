import KDV.Cons
import KDV.Lower
import KDV.Rec
import MLNC.Main

/-!
# Assembly: the consequences of Theorems 1.1(1) and 1.4(1)
-/

namespace KDV

/-- **Theorem 1.1(1)**, consequences, from the bound of Theorem 1.1(1). -/
theorem thm_alpha4_cons_of (h4 : stmt_thm_alpha4) : stmt_thm_alpha4_cons := fun F _ =>
  ⟨Cons.alpha4_lb MLNC.thm_dim3_exact MLNC.ncrk_popcount F, Cons.alpha4_ub h4 F, Cons.MF4_5t h4 F⟩

/-- **Theorem 1.4**, consequences, from the bound of Theorem 1.4(1). -/
theorem thm_alpha5_cons_of (h5 : stmt_thm_alpha5) : stmt_thm_alpha5_cons := fun F _ => by
  obtain ⟨h15, h20, h25, h30⟩ := Cons.MF5_vals h5 F
  exact ⟨Lower.alpha5_lb F, Cons.alpha5_ub h5 F,
    fun m hm => ⟨Lower.alpha_lb F m hm, Rec.alpha_upper_of h5 F m hm⟩, h15, h20, h25, h30⟩

end KDV
