import KDV.SpecP31E
import KDV.SpecL23M

/-!
# Interface for Proposition 3.1: the bound on `ncrk(𝒩_BIG)`

In the setting of `SyzGen.stmt_prop31_ncrk_eq` (the coordinates of the reduced residual `Ñ`), `F^r = S₁ ⊕ S₂` with
`S₁ = V` (basis `E₁`) and `S₂` in the coordinates `T₂`, `E₂` of `D₁`; the rows `S_{2b}` are taken by a matrix `Π`
whose rows are a basis of the second-stage space `V₂`, and the columns `S_{2a}` are spanned by `E₂ K_a`, where the
columns of `K_a` are a basis of `ker Π` (`a = r − s_Q − r_{1Q} − s_R' − r_{1R}'` of them). Then

`𝒩_BIG(B) = (Π T₂ P E₁  Π T₂ P E₂ K_a  Π T₂ Q G₂; R E₁  R E₂ K_a  0)` (`NBigT`)

is the matrix `(P_{2b,1} P_{2b,2a} Q_{2b,1L}; R_{1,top} R_{2a,top} 0; 0 R_{2a,bot,1} 0)` up to zero rows and columns
and fixed invertible row and column operations, as `Ñ = (Π T₂ P E₁  Π T₂ Q G₂; R E₁  0)` (`ResTilde.resT`) is
`(P_{2b,1} Q_{2b,1L}; R_{1,top} 0)`; deleting the columns `S_{2a}` of `𝒩_BIG` gives `Ñ`.

* `stmt_prop31_nbig_le`: `ncrk(𝒩_BIG) ≤ a + r_{1Q} + r_{1R}'` (`= r − s_Q − s_R'`).
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- `𝒩_BIG(B) = (Π T₂ P(B) E₁  Π T₂ P(B) E₂ K_a  Π T₂ Q(B) G₂; R(B) E₁  R(B) E₂ K_a  0)`: rows `Π` (the rows
`S_{2b}`) and `F^c`, columns `S₁ ⊕ S_{2a}` (`E₁` and `E₂ K_a`) and `F^q` (`G₂`). -/
noncomputable def NBigT {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}
    (D : Residual.Coords r b U V) {p'' a : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K) (Ka : Matrix (Fin D.p') (Fin a) K)
    (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (Fin p'' ⊕ Fin c) ((Fin (finrank K V) ⊕ Fin a) ⊕ Fin D.q) K :=
  Matrix.fromBlocks (Matrix.fromCols (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁) (Pm * D.T₂ * B.toBlocks₁₁ * D.E₂ * Ka))
    (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂) (Matrix.fromCols (B.toBlocks₂₁ * D.E₁) (B.toBlocks₂₁ * D.E₂ * Ka)) 0

/-- **Proposition 3.1**, the bound on `𝒩_BIG`: under the hypotheses of `stmt_prop31_ncrk_eq`, for every `Π` whose
rows form a basis of `V₂` and every `K_a` whose `a = r − s_Q − r_{1Q} − s_R' − r_{1R}'` columns form a basis of
`ker Π`, `ncrk(𝒩_BIG) ≤ a + r_{1Q} + r_{1R}'`. -/
def stmt_prop31_nbig_le : Prop :=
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
      ∀ (a : ℕ) (Ka : Matrix (Fin D₁.p') (Fin a) K), Pm * Ka = 0 → Function.Injective Ka.mulVecLin →
        (a : ℤ) = r - (Fintype.card (XI ε z0) + Fintype.card (YI ε) + Fintype.card (XI ε' z0') +
          Fintype.card (YI ε')) →
        NF.ncrkL L (NBigT D₁ Pm Ka) ≤ a + Fintype.card (YI ε) + Fintype.card (YI ε')

end SyzGen
end KDV
