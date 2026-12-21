import KDV.Spec

/-!
# Lean statement: Lemma 2.1 (the residual compression bound)
-/

namespace KDV

open MLNC Matrix Module

/-- **Lemma 2.1** (`lem:m-comp-gen`), the residual matrix: let `L` be a linear space of `(r + c) × (r + b)` matrices
over an algebraically closed field `K` with `dim(L) ≤ m`, all ranks `≤ r`, containing `A = diag(I_r, 0)`, with
`N := ncrk(L) − r ≥ 1`; write `B = (P Q; R 0)`, `r_Q`, `r_R` for the maximal ranks of `Q(B)`, `R(B)` and `d_R` for
the dimension of the span of the row spaces of the `R(B)` in `K^r`. For every `(p_Q, q_Q)`-compression of `Q(L)`
(subspaces `U ⊆ K^b`, `V ⊆ K^r` with `Q(B) U ⊆ V`, `p_Q = dim V`, `q_Q = b − dim U`) there is a matrix space `𝓜`
(the residual submatrix `(P₂₁ Q₂₁; R₁ 0)` of the paper) with `dim 𝓜 ≤ m − 1`, `ncrk(𝓜) ≥ N`,
`d_row(𝓜) ≥ d_R + p_Q − r` and `crk(𝓜) ≤ r − r_R − 2 r_Q + p_Q + 2 q_Q`. -/
def stmt_lem_residual : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (m r c b : ℕ)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    finrank K L ≤ m → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let ncrkLK := ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _))
    r + 1 ≤ ncrkLK →
    let LQ : Set (Matrix (Fin r) (Fin b) K) :=
      (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)
    let LR : Set (Matrix (Fin c) (Fin r) K) :=
      (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)
    let rQ := sSup ((fun X : Matrix (Fin r) (Fin b) K => X.rank) '' LQ)
    let rR := sSup ((fun X : Matrix (Fin c) (Fin r) K => X.rank) '' LR)
    let dR := finrank K (Submodule.span K (⋃ X ∈ LR, Set.range Xᵀ.mulVecLin))
    ∀ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin r → K)), (∀ X ∈ LQ, ∀ u ∈ U, X *ᵥ u ∈ V) →
      ∃ (c' b' : ℕ) (𝓜 : Submodule K (Matrix (Fin c') (Fin b') K)),
        finrank K 𝓜 + 1 ≤ m ∧
        ncrkLK - r ≤ ncrkOver K (𝓜 : Set (Matrix (Fin c') (Fin b') K)) ∧
        (dR : ℤ) + finrank K V - r ≤
          finrank K (Submodule.span K (⋃ X ∈ (𝓜 : Set (Matrix (Fin c') (Fin b') K)), Set.range Xᵀ.mulVecLin)) ∧
        ((sSup ((fun X : Matrix (Fin c') (Fin b') K => X.rank) '' (𝓜 : Set _)) : ℕ) : ℤ) ≤
          r - rR - 2 * rQ + finrank K V + 2 * (b - finrank K U)

end KDV
