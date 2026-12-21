import KDV.Spec2
import KDV.SpecL23M

/-!
# Lean statements: Lemma 2.1, the explicit residual submatrix and the two `α`-bounds

Setting of Lemma 2.1 and of `KDV.stmt_lem_residual`: `L` is a linear space of
`(r + c) × (r + b)` matrices over an algebraically closed field `K` (the paper's `F̄`, with its `c − r`, `b − r` written
`c`, `b`), with `dim(L) ≤ m`, all ranks `≤ r`, `A = diag(I_r, 0) ∈ L` and `N := ncrk(L) − r ≥ 1`. Write
`B = (P Q; R 0)`, `r_Q`, `r_R` for the maximal ranks of `Q(B)`, `R(B)`, and `d_R` for the dimension of the span of
the row spaces of the `R(B)`.

* `stmt_lem21_residual_explicit` (**Lemma 2.1**, the residual submatrix itself). Take an admissible basis change: a
  conjugation `S` of `K^r` (so `P ↦ S P S⁻¹`, `Q ↦ S Q T`, `R ↦ R S⁻¹`) and a column change `T` of `K^b`. Split the
  rows of `Q` as `K^{p_Q} ⊕ K^{r − p_Q}` (`eR`) and its columns as `K^{q_Q} ⊕ K^{b − q_Q}` (`eC`), so that
  `Q = (Q₁₁ Q₁₂; Q₂₁ 0)` on `L`. Then the residual submatrix `ℳ(B) = (P₂₁(B) Q₂₁(B); R₁(B) 0)` (`resL21`) satisfies
  `dim ℳ(L) ≤ m − 1`, `ncrk(ℳ) ≥ N`, `d^row(ℳ) ≥ d_R + p_Q − r` and `crk(ℳ) ≤ r − r_R − 2 r_Q + p_Q + 2 q_Q`. The
  families `crk`, `ncrk`, `d^row`, `dim` over `B ∈ L` are those of `KDV.SpecL23M` (`NF.crkL`, `NF.ncrkL`, `NF.drowL`,
  `NF.dimL`).
* `stmt_lem21_alpha_Q` (**Lemma 2.1**, "Consequently"): for every `(p_Q, q_Q)`-compression of `Q(L)` (subspaces
  `U ⊆ K^b`, `V ⊆ K^r` with `Q(B) U ⊆ V`, `p_Q = dim V`, `q_Q = b − dim U`, as in `stmt_lem_residual`),
  `N ≤ α_{F̄}(m − 1)(r − r_R − 2 r_Q + p_Q + 2 q_Q)`.
* `stmt_lem21_alpha_R` (**Lemma 2.1**, "symmetrically"): for every `(p_R, q_R)`-compression of `R(L)` (subspaces
  `U' ⊆ K^r`, `V' ⊆ K^c` with `R(B) U' ⊆ V'`, `p_R = dim V'`, `q_R = r − dim U'`),
  `N ≤ α_{F̄}(m − 1)(r − r_Q − 2 r_R + q_R + 2 p_R)`.

Here `α_{F̄}(m − 1) = alphaF K (m − 1)` (`KDV.Spec`), and `m − 1` is natural-number subtraction. `dim ℳ(L) ≤ m − 1` is
written `dim ℳ(L) + 1 ≤ m`, as in `stmt_lem_residual`.
-/

namespace KDV

open MLNC Matrix Module NF

variable {K : Type} [Field K]

/-- The residual submatrix `ℳ(B) = (P₂₁(B) Q₂₁(B); R₁(B) 0)` of Lemma 2.1 in the coordinates of an admissible basis
change: `P₂₁` = the rows `K^{r − p}` and the columns `K^p` of `S P(B) S⁻¹`, `Q₂₁` = the rows `K^{r − p}` and the
columns `K^q` of `S Q(B) T`, `R₁` = the columns `K^p` of `R(B) S⁻¹`. -/
noncomputable def resL21 {r c b p p' q q' : ℕ} (S : Matrix (Fin r) (Fin r) K) (T : Matrix (Fin b) (Fin b) K)
    (eR : Fin r ≃ Fin p ⊕ Fin p') (eC : Fin b ≃ Fin q ⊕ Fin q') (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (Fin p' ⊕ Fin c) (Fin p ⊕ Fin q) K :=
  Matrix.fromBlocks ((S * B.toBlocks₁₁ * S⁻¹).reindex eR eR).toBlocks₂₁
    ((S * B.toBlocks₁₂ * T).reindex eR eC).toBlocks₂₁ ((B.toBlocks₂₁ * S⁻¹).reindex (Equiv.refl _) eR).toCols₁ 0

/-- **Lemma 2.1**, the residual submatrix: for every admissible basis change `(S, T)` putting `Q`
into the form `(Q₁₁ Q₁₂; Q₂₁ 0)` (`p_Q` and `r − p_Q` rows, `q_Q` and `b − q_Q` columns) on `L`, the residual
submatrix `ℳ = (P₂₁ Q₂₁; R₁ 0)` satisfies `dim ℳ(L) ≤ m − 1`, `ncrk(ℳ) ≥ N`, `d^row(ℳ) ≥ d_R + p_Q − r` and
`crk(ℳ) ≤ r − r_R − 2 r_Q + p_Q + 2 q_Q`. -/
def stmt_lem21_residual_explicit : Prop :=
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
    ∀ (p p' q q' : ℕ) (eR : Fin r ≃ Fin p ⊕ Fin p') (eC : Fin b ≃ Fin q ⊕ Fin q')
      (S : Matrix (Fin r) (Fin r) K) (T : Matrix (Fin b) (Fin b) K), IsUnit S.det → IsUnit T.det →
      (∀ B ∈ L, ((S * B.toBlocks₁₂ * T).reindex eR eC).toBlocks₂₂ = 0) →
      NF.dimL L (resL21 S T eR eC) + 1 ≤ m ∧
      (ncrkLK : ℤ) - r ≤ NF.ncrkL L (resL21 S T eR eC) ∧
      (dR : ℤ) + p - r ≤ NF.drowL L (resL21 S T eR eC) ∧
      (NF.crkL L (resL21 S T eR eC) : ℤ) ≤ r - rR - 2 * rQ + p + 2 * q

/-- **Lemma 2.1**, "Consequently": for every `(p_Q, q_Q)`-compression of `Q(L)`,
`N ≤ α_{F̄}(m − 1)(r − r_R − 2 r_Q + p_Q + 2 q_Q)`. -/
def stmt_lem21_alpha_Q : Prop :=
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
    ∀ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin r → K)), (∀ X ∈ LQ, ∀ u ∈ U, X *ᵥ u ∈ V) →
      (ncrkLK : ℝ) - r ≤
        alphaF K (m - 1) * ((r : ℝ) - rR - 2 * rQ + finrank K V + 2 * ((b : ℝ) - finrank K U))

/-- **Lemma 2.1**, "symmetrically": for every `(p_R, q_R)`-compression of `R(L)`,
`N ≤ α_{F̄}(m − 1)(r − r_Q − 2 r_R + q_R + 2 p_R)`. -/
def stmt_lem21_alpha_R : Prop :=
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
    ∀ (U' : Submodule K (Fin r → K)) (V' : Submodule K (Fin c → K)), (∀ X ∈ LR, ∀ u ∈ U', X *ᵥ u ∈ V') →
      (ncrkLK : ℝ) - r ≤
        alphaF K (m - 1) * ((r : ℝ) - rQ - 2 * rR + ((r : ℝ) - finrank K U') + 2 * finrank K V')

end KDV
