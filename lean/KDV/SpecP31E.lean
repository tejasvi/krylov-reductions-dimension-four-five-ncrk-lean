import KDV.SpecSyzGen
import KDV.ResTilde

/-!
# Interface for Proposition 3.1: the non-commutative rank of the reduced residual

In the setting of `SyzGen.stmt_prop31_gen` (explicit data with `k_t = r₁` for both Krylov stages, blocks `L_{ε_i}`,
`L_{ε'_i}` and `z₀`, `z₀'` zero columns, and `r < 2N`), the reduced residual
`Ñ(B) = (Π T₂ P(B) E₁  Π T₂ Q(B) G₂; R(B) E₁  0)` (`ResTilde.resTF`), formed with a matrix `Π` whose rows are a
basis of the second-stage space `V₂` (for instance `Π = F_{r,2}ᵀ`), has
`ncrk Ñ(L) = k_Q + k_R' = r_{1Q} + r_{1R}'`, where `r_{1Q} = Σ ε_i` and `r_{1R}' = Σ ε'_i`.
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

/-- **Proposition 3.1**, the rank of `Ñ`: under the hypotheses of `stmt_prop31_gen`, for every `Π` whose rows form
a basis of `V₂`, `ncrk Ñ(L) = r_{1Q} + r_{1R}'`. -/
def stmt_prop31_ncrk_eq : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    finrank K L ≤ 4 → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let N : ℤ := (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r
    (r : ℤ) < 2 * N →
    ∀ (m : ℕ) (ε : Fin m → ℕ) (z0 m' : ℕ) (ε' : Fin m' → ℕ) (z0' : ℕ) (U : Submodule K (Fin b → K))
      (V : Submodule K (Fin r → K)) (D₁ : Residual.Coords r b U V) (DC : Stage1.AdaptedC (Stage1.Csp L V))
      (U₂ : Submodule K (Fin DC.p' → K)) (V₂ : Submodule K (Fin D₁.p' → K)),
      (∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) → StageExplicitGen (L.map (Params.pr1 K r c b)) ε z0 U V →
      (∀ w ∈ L.map (Params.pr2 D₁ DC), ∀ u ∈ U₂, w.1 *ᵥ u ∈ V₂) →
      StageExplicitGen (L.map (Params.pr2 D₁ DC)) ε' z0' U₂ V₂ →
      ∀ Pm : Matrix (Fin (Fintype.card (XI ε' z0' ⊕ YI ε'))) (Fin D₁.p') K,
        LinearMap.range Pmᵀ.mulVecLin = V₂ → Function.Injective Pmᵀ.mulVecLin →
        ncrkOver K (ResTilde.resTF D₁ Pm L : Set (Matrix (Fin (Fintype.card (XI ε' z0' ⊕ YI ε') + c))
          (Fin (finrank K V + D₁.q)) K)) = Fintype.card (YI ε) + Fintype.card (YI ε')

end SyzGen
end KDV
