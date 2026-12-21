import KDV.SpecNF23
import KDV.SpecNFGen

/-!
# Lean statement: the block normal form of Lemma 2.3 of the paper for every spanning triple

`stmt_lem23_normal_form_gen` is `KDV.NF.stmt_lem23_normal_form` without the hypothesis that
`R_{2,bot}(B₀'), R_{2,bot}(B₁'), R_{2,bot}(B₂')` are linearly independent: it covers every `dim R_{2,bot} ≤ 3`,
including the case `dim R_{2,bot} ≤ 2` treated in the proof of Lemma 2.3. The normal form `NF23` and the data
`R2botNF`, `Q21NF`, `rRRNF` are those of `KDV.SpecNF23`.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

/-- **[the paper, Lemma 2.3], the block normal form, for every spanning triple**: for every normal form `F` of
Lemma 2.2(1) with row coordinates `W` of Lemma 2.2(3) (`W R S⁻¹` block upper triangular, `R_{2,bot} Q₂₁ ≡ 0`) and
every spanning triple `(B₀', B₁', B₂')` with `rank R_{2,bot}(B₀') = crk(R_{2,bot}) ≥ 1`, the normal form `NF23`
exists. -/
def stmt_lem23_normal_form_gen : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    ∀ (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (F : NF22 L B₀ B₁ B₂) (kt c'' : ℕ)
      (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K), IsUnit W.det →
      (∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) →
      (∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0) →
    ∀ B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀' ∈ L → B₁' ∈ L → B₂' ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂') →
      (∀ B ∈ L, (R2botNF F eW W B).rank ≤ (R2botNF F eW W B₀').rank) → 1 ≤ (R2botNF F eW W B₀').rank →
      Nonempty (NF23 L F eW W B₀' B₁' B₂')

end NF
end KDV
