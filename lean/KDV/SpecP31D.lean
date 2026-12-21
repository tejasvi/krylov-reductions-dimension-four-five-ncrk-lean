import KDV.SpecP31E

/-!
# Lean statement: Proposition 3.1, the decomposition of `P` for `L` itself

The setting is the one of `SyzGen.stmt_prop31_ncrk_eq`. `L` has dimension `≤ 4`, contains `A = diag(I_r, 0)`, has all
ranks `≤ r`, and satisfies `r < 2N`. Both Krylov stages have explicit terminal data with `k_t = r₁`
(`StageExplicitGen`), with blocks `L_{ε_i}`, `L_{ε'_i}` and `z₀`, `z₀'` zero columns. The coordinates are:
* `D₁` for the first-stage compression `(U, V)`;
* `DC` for the span `C` of the column spaces of `R E₁`;
* `(U₂, V₂)` for the second stage.

Unlike `stmt_prop31_ncrk_eq`, the statement does not assume that `(U, V)` and `(U₂, V₂)` are compressions (that
`Q(B) U ⊆ V`, and likewise for the second stage); the decomposition does not need it. For the compressions of the
paper, the blocks below are the paper's (`Q_{2b,1}` possibly with additional zero columns).

In the coordinates of the reduced residual `Ñ(B) = (Π T₂ P(B) E₁  Π T₂ Q(B) G₂; R(B) E₁  0)` (`ResTilde.resT`):
* `Π T₂ P(B) E₁` is the block `P_{2b,1}(B)` of `P`;
* `Π T₂ Q(B) G₂` is the block `Q_{2b,1}(B)` of `Q`;
* `R(B) E₁` is the block `R₁(B)` of `R`;
* the rows of `Π` lie in `V₂`.

`stmt_prop31_decomp_L` (**Proposition 3.1**, the decomposition): there are constant matrices `W₁`, `A₁` with
`P_{2b,1}(B) = Q_{2b,1}(B) W₁ + A₁ R₁(B)` for every `B ∈ L`.

The paper writes this with `Q_{2b,1L}` (the `k_R'` live columns of `Q_{2b,1}`) and `R_{1,top}` (the `k_Q` live rows of
`R₁`). Since `Q_{2b,1} W' = (Q_{2b,1L} | 0)` and `W R₁ = (R_{1,top}; 0)` with `W'`, `W` invertible, the two forms are
equivalent; the form above uses the blocks of `ResTilde.resT`. The explicit-coordinate version of the decomposition
is `SyzGen.stmt_decomp_gen`.
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

/-- **Proposition 3.1**, the decomposition, for `L`: under the hypotheses of `stmt_prop31_ncrk_eq` (for any `Π` whose
rows lie in `V₂`), there are constant `W₁`, `A₁` with `Π T₂ P(B) E₁ = (Π T₂ Q(B) G₂) W₁ + A₁ (R(B) E₁)` for every
`B ∈ L`. -/
def stmt_prop31_decomp_L : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    finrank K L ≤ 4 → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let N : ℤ := (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r
    (r : ℤ) < 2 * N →
    ∀ (m : ℕ) (ε : Fin m → ℕ) (z0 m' : ℕ) (ε' : Fin m' → ℕ) (z0' : ℕ) (U : Submodule K (Fin b → K))
      (V : Submodule K (Fin r → K)) (D₁ : Residual.Coords r b U V) (DC : Stage1.AdaptedC (Stage1.Csp L V))
      (U₂ : Submodule K (Fin DC.p' → K)) (V₂ : Submodule K (Fin D₁.p' → K)),
      StageExplicitGen (L.map (Params.pr1 K r c b)) ε z0 U V →
      StageExplicitGen (L.map (Params.pr2 D₁ DC)) ε' z0' U₂ V₂ →
      ∀ (p'' : ℕ) (Pm : Matrix (Fin p'') (Fin D₁.p') K), LinearMap.range Pmᵀ.mulVecLin ≤ V₂ →
        ∃ (W₁ : Matrix (Fin D₁.q) (Fin (finrank K V)) K) (A₁ : Matrix (Fin p'') (Fin c) K),
          ∀ B ∈ L, Pm * D₁.T₂ * B.toBlocks₁₁ * D₁.E₁ =
            Pm * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂ * W₁ + A₁ * (B.toBlocks₂₁ * D₁.E₁)

end SyzGen
end KDV
