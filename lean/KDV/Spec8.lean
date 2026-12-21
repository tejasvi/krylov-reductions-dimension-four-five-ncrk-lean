import KDV.Spec

/-!
# Lean statement: the numerical remark after Theorem 1.3(2)
-/

namespace KDV

open MLNC Matrix Module

/-- **Theorem 1.3(2)**, the remark: in the setting of `stmt_thm_4d_span2`, at `N = (97/162) r` (i.e.
`162 N = 97 r`), `99 d_col(L) ≤ 170 r` and `99 d_row(L) ≤ 170 r`, i.e. `d_col(L), d_row(L) ≤ (170/99) r`. -/
def stmt_thm_4d_span2_remark : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (c b : ℕ) (L : Submodule K (Matrix (Fin c) (Fin b) K)),
    finrank K L ≤ 4 → 1 ≤ sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' L) →
    let r := sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' L)
    let N := ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K)) - r
    162 * N = 97 * r →
      99 * finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range B.mulVecLin)) ≤
          170 * r ∧
      99 * finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range Bᵀ.mulVecLin)) ≤
          170 * r

end KDV
