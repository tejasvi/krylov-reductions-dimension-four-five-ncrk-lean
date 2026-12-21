import KDV.SpecNF

/-!
# Lean statements: Lemma 2.2(1) and (3) of the paper for every spanning triple

The statements `stmt_lem22_normal_form` and `stmt_lem22_row_form` of `KDV.SpecNF` without the hypothesis that
`Q(B₀), Q(B₁), Q(B₂)` are linearly independent: `L = span(A, B₀, B₁, B₂)` with `rank Q(B₀) = crk Q(L) ≥ 1` and
`dim Q(L) ≤ 3` arbitrary. The normal form `NF22` and the row-form data `R1NF` are those of `KDV.SpecNF`.

* `stmt_lem22_normal_form_gen` (**Lemma 2.2(1)**): the normal form `NF22 L B₀ B₁ B₂` exists.
* `stmt_lem22_row_form_gen` (**Lemma 2.2(3)**, the row form): in the coordinates of some normal form `F`, an
  invertible `W` with `W R S⁻¹ = (R_{1,top} R_{2,top}; 0 R_{2,bot})`, `k_t = crk(R₁) = d^col(R₁) = ncrk(R₁) ≤ r₁*`
  and `R_{2,bot} Q₂₁ ≡ 0`.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

/-- **Lemma 2.2(1)** of the paper: the normal form exists for every spanning triple `B₀, B₁, B₂` with
`rank Q(B₀) = crk Q(L) ≥ 1`. -/
def stmt_lem22_normal_form_gen : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    ∀ B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀ ∈ L → B₁ ∈ L → B₂ ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) →
      (∀ B ∈ L, B.toBlocks₁₂.rank ≤ B₀.toBlocks₁₂.rank) → 1 ≤ B₀.toBlocks₁₂.rank →
      Nonempty (NF22 L B₀ B₁ B₂)

/-- **Lemma 2.2(3)** of the paper, **the row form**, for every spanning triple: in the coordinates of a normal form
`F` of Lemma 2.2(1), an invertible `W` with `W R(B) S⁻¹ = (R_{1,top} R_{2,top}; 0 R_{2,bot})` (rows split by `eW`
into `k_t` and the rest), where `k_t = crk(R₁) = d^col(R₁) = ncrk(R₁) ≤ r₁*` and `R_{2,bot}(B) Q₂₁(B) = 0` for every
`B ∈ L`. -/
def stmt_lem22_row_form_gen : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    ∀ B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀ ∈ L → B₁ ∈ L → B₂ ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) →
      (∀ B ∈ L, B.toBlocks₁₂.rank ≤ B₀.toBlocks₁₂.rank) → 1 ≤ B₀.toBlocks₁₂.rank →
      ∃ (F : NF22 L B₀ B₁ B₂) (kt c'' : ℕ) (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K),
        IsUnit W.det ∧
        -- `W R S⁻¹ = (R_{1,top} R_{2,top}; 0 R_{2,bot})`
        (∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) ∧
        -- `R_{2,bot} Q₂₁ ≡ 0`
        (∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₂ *
          ((F.S * B.toBlocks₁₂ * F.T).reindex F.eR F.eC).toBlocks₂₁ = 0) ∧
        -- `k_t = crk(R₁) = d^col(R₁) = ncrk(R₁) ≤ r₁*`
        sSup ((fun B => (R1NF F B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = kt ∧
        finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
          Set.range (R1NF F B).mulVecLin)) = kt ∧
        ncrkOver K ((fun B => (R1NF F B).reindex (Equiv.refl _) (Fintype.equivFin _)) ''
          (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = kt ∧
        kt ≤ Fintype.card (YI F.ε)

end NF
end KDV
