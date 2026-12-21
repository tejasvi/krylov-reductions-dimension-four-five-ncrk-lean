import KDV.KrylovX

/-!
# Lean statement: the Krylov-space step of Lemma 2.2(2)

Let `Q'` be a space of `(r_Q + c') × (r_Q + b')` matrices over an algebraically closed field `K`, with all ranks
`≤ r_Q`, containing `A = diag(I_{r_Q}, 0)`, and let `B₁, B₂ ∈ Q'` be such that every member is `t A + x B₁ + y B₂`
(so `dim Q' ≤ 3`). In the coordinates `(t, x, y)`,
`Q(t, x, y) = (t I_{r_Q} + P_Q(x, y), Q_Q(x, y); R_Q(x, y), 0)` with `P_Q(x, y) = x P₁ + y P₂`,
`Q_Q(x, y) = x Q₁ + y Q₂`, `R_Q(x, y) = x R₁ + y R₂` (`Pᵢ, Qᵢ, Rᵢ` the blocks of `Bᵢ`). Over `K(x, y)`
(`Krylov.GF K`, with the generic pencil `x M₁ + y M₂` written `Krylov.gen M₁ M₂`):

* `krylovSp`: the `P_Q`-invariant Krylov subspace `𝒦 = Σ_{j ≥ 0} im(P_Q(x, y)^j Q_Q(x, y)) ⊆ K(x, y)^{r_Q}`;
* `stackedNF eS C B`: for a conjugation `C` of `K^{r_Q}` and a splitting `K^{r_Q} = K^{S_row} ⊕ K^{S_col}` (`eS`),
  the stacked block `M = (P_{S_col, S_row}; R_{*, S_row})` of `C P C⁻¹` and `R C⁻¹` (`B = (P Q; R *)`), on the
  columns `S_row` and the rows `S_col ⊔ {r_Q + 1, …, r_Q + c'}`.

`stmt_krylov_kernel` (**Lemma 2.2(2)**, the Krylov-space step `dim ker(M*) ≥ dim 𝒦`): the Krylov loop ends at a
conjugation `C` and a splitting `S_row ⊔ S_col` (`s* = |S_row|`) such that

* the terminal stacked pencil `M*(x, y) = x M*₁ + y M*₂` consists solely of right-singular blocks `L_{ε_i}`
  (`ε_i ≥ 1`) and `z₀*` zero columns: `U M*ᵢ = ((⊕ L_{ε_i} | 0); 0)` (`x`- and `y`-parts) for an invertible `U`;
* every `v ∈ 𝒦` vanishes on `S_col` (in the coordinates `C`);
* `dim_{K(x, y)} ker(M*) = s* − r₁*` (`r₁* = Σ ε_i`), `dim_{K(x, y)} ker(M*) ≥ dim_{K(x, y)} 𝒦`, and
  `dim_{K(x, y)} 𝒦 ≥ r_{Q_Q} = crk(Q_Q)`.
-/

namespace KDV
namespace KryK

open Matrix Module

variable {K : Type} [Field K] {rq c' b' : ℕ}

/-- The Krylov subspace `𝒦 = Σ_{j ≥ 0} im(P_Q(x, y)^j Q_Q(x, y)) ⊆ K(x, y)^{r_Q}` of the pencil
`(t I + P_Q(x, y), Q_Q(x, y); R_Q(x, y), 0) = t A + x B₁ + y B₂`. -/
noncomputable def krylovSp (B₁ B₂ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) :
    Submodule (Krylov.GF K) (Fin rq → Krylov.GF K) :=
  Submodule.span (Krylov.GF K) (⋃ j : ℕ, Set.range
    ((Krylov.gen B₁.toBlocks₁₁ B₂.toBlocks₁₁ ^ j * Krylov.gen B₁.toBlocks₁₂ B₂.toBlocks₁₂).mulVecLin))

/-- The stacked block `M = (P_{S_col, S_row}; R_{*, S_row})` of a member `B = (P Q; R *)` after the conjugation `C`
of `K^{r_Q}` (`P ↦ C P C⁻¹`, `R ↦ R C⁻¹`), along `K^{r_Q} = K^{S_row} ⊕ K^{S_col}` (`eS`). -/
noncomputable def stackedNF {s q : ℕ} (eS : Fin rq ≃ Fin s ⊕ Fin q) (C : Matrix (Fin rq) (Fin rq) K)
    (B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) : Matrix (Fin q ⊕ Fin c') (Fin s) K :=
  Matrix.fromRows ((C * B.toBlocks₁₁ * C⁻¹).reindex eS eS).toBlocks₂₁
    ((B.toBlocks₂₁ * C⁻¹).reindex (Equiv.refl _) eS).toCols₁

/-- **Lemma 2.2(2), the Krylov-space step**: for a standalone `Q'` as in Lemma 2.2(2) (all ranks `≤ r_Q`,
`diag(I_{r_Q}, 0) ∈ Q'`, members `t A + x B₁ + y B₂`), there are a conjugation `C` of `K^{r_Q}` and a splitting
`K^{r_Q} = K^{S_row} ⊕ K^{S_col}` at which the stacked pencil `M*` consists solely of right-singular blocks
`L_{ε_i}` (`ε_i ≥ 1`) and `z₀*` zero columns, every vector of the Krylov space `𝒦` vanishes on `S_col`, and
`dim ker(M*) = s* − r₁*`, `dim ker(M*) ≥ dim 𝒦 ≥ r_{Q_Q}` over `K(x, y)`. -/
def stmt_krylov_kernel : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (rq c' b' : ℕ)
    (Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)),
    Matrix.fromBlocks 1 0 0 0 ∈ Q' → (∀ X ∈ Q', X.rank ≤ rq) →
    ∀ B₁ B₂ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K, B₁ ∈ Q' → B₂ ∈ Q' →
      (∀ B ∈ Q', ∃ t x y : K, B = t • Matrix.fromBlocks 1 0 0 0 + x • B₁ + y • B₂) →
    ∃ (s q : ℕ) (eS : Fin rq ≃ Fin s ⊕ Fin q) (C : Matrix (Fin rq) (Fin rq) K) (k z0 zr : ℕ) (ε : Fin k → ℕ)
      (eC : Fin s ≃ (Σ i, Fin (ε i + 1)) ⊕ Fin z0) (eR : Fin q ⊕ Fin c' ≃ (Σ i, Fin (ε i)) ⊕ Fin zr)
      (U : Matrix (Fin q ⊕ Fin c') (Fin q ⊕ Fin c') K),
      (∀ i, 1 ≤ ε i) ∧ IsUnit C.det ∧ IsUnit U.det ∧
      -- `M*` consists of the blocks `L_{ε_i}` and `z₀*` zero columns
      (U * stackedNF eS C B₁).reindex eR eC =
        Matrix.fromRows (Krylov.LpadX ε z0) (0 : Matrix (Fin zr) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K) ∧
      (U * stackedNF eS C B₂).reindex eR eC =
        Matrix.fromRows (Krylov.LpadY ε z0) (0 : Matrix (Fin zr) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K) ∧
      -- `𝒦` vanishes on `S_col`
      (∀ v ∈ krylovSp B₁ B₂, ∀ i : Fin q, (C.map (Krylov.cst K) *ᵥ v) (eS.symm (Sum.inr i)) = 0) ∧
      -- `dim ker(M*) = s* − r₁*`
      finrank (Krylov.GF K) (LinearMap.ker (Krylov.gen (stackedNF eS C B₁) (stackedNF eS C B₂)).mulVecLin) +
        Fintype.card (Σ i, Fin (ε i)) = s ∧
      -- `dim ker(M*) ≥ dim 𝒦`
      finrank (Krylov.GF K) (krylovSp B₁ B₂) ≤
        finrank (Krylov.GF K) (LinearMap.ker (Krylov.gen (stackedNF eS C B₁) (stackedNF eS C B₂)).mulVecLin) ∧
      -- `dim 𝒦 ≥ r_{Q_Q}`
      sSup ((fun X : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => X.toBlocks₁₂.rank) '' Q') ≤
        finrank (Krylov.GF K) (krylovSp B₁ B₂)

end KryK
end KDV
