import KDV.SpecL23M

/-!
# Lean statement: the span bounds of Lemma 2.3(3)

In the coordinates of `KDV.SpecL23M`: a normal form `F : NF22 L B₀ B₁ B₂` of Lemma 2.2(1) (`S₁` indexed by
`XI ε z₀ ⊕ YI ε`, so `s_Q = |XI F.ε F.z0|`, `r_{1Q} = |YI F.ε|`, `z_{0Q} = F.z0`), row coordinates `W` of Lemma 2.2(3)
(`W R S⁻¹ = (R_{1,top} R_{2,top}; 0 R_{2,bot})`, `k_Q = k_t = crk(R₁) = d^col(R₁)` rows on top), and a normal form
`G : NF23 L F eW W B₀' B₁' B₂'` of Lemma 2.3 (`S_{2b}` indexed by `XI ε' z₀' ⊕ YI ε'`, so `s_R' = |XI G.ε G.z0|`,
`r_{1R}' = |YI G.ε|`, `z_{0R}' = G.z0`, `k_R' = G.kR`). The blocks are those of `SpecL23M`:
`R_{1,top}(B) = R1topNF F eW W B` (the top `k_t` rows and the columns `S₁` of `W R(B) S⁻¹`) and
`Q_{2b,1L}(B) = Q2b1LNF G B` (the rows `S_{2b}` and the first `k_R'` columns of `U Q₂₁(B) W'`), with `d^row` and
`d^col` of a family over `B ∈ L` as `drowL` and `dcolL`.

* `stmt_lem23_span` (**Lemma 2.3(3)**, the span bounds):
  `d^row(R_{1,top}) ≥ 3 k_Q + s_Q − 2 r_{1Q} − z_{0Q}` and `d^col(Q_{2b,1L}) ≥ 3 k_R' + s_R' − 2 r_{1R}' − z_{0R}'`.

The hypotheses are those of `stmt_lem23_matrix`, minus the `let N` binding (the span bounds do not involve `N`). The
third assertion of Lemma 2.3(3), `d^col(R) ≤ 4 k_Q + 4 r_R' + 2 s_R' − 3N`, is an integer inequality and is part of
`KrylovIneqs`; it is not restated here.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

/-- **Lemma 2.3(3)**, the span bounds, in the coordinates of `SpecL23M`: for every normal form `F` of Lemma 2.2(1), row
coordinates `W` of Lemma 2.2(3) (`W R S⁻¹` block upper triangular, `R_{2,bot} Q₂₁ ≡ 0`, `k_Q = crk(R₁) = d^col(R₁)`)
and normal form `G` of Lemma 2.3,
`d^row(R_{1,top}) ≥ 3 k_Q + s_Q − 2 r_{1Q} − z_{0Q}` and `d^col(Q_{2b,1L}) ≥ 3 k_R' + s_R' − 2 r_{1R}' − z_{0R}'`. -/
def stmt_lem23_span : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    ∀ B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀ ∈ L → B₁ ∈ L → B₂ ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) →
    ∀ (F : NF22 L B₀ B₁ B₂) (kt c'' : ℕ) (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K),
      IsUnit W.det → (∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) →
      (∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0) → crkL L (R1NF F) = kt → dcolL L (R1NF F) = kt →
    ∀ B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀' ∈ L → B₁' ∈ L → B₂' ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂') →
      (∀ B ∈ L, (R2botNF F eW W B).rank ≤ (R2botNF F eW W B₀').rank) → 1 ≤ (R2botNF F eW W B₀').rank →
    ∀ G : NF23 L F eW W B₀' B₁' B₂',
      -- `d^row(R_{1,top}) ≥ 3 k_Q + s_Q − 2 r_{1Q} − z_{0Q}`
      (3 * kt + Fintype.card (XI F.ε F.z0) : ℤ) - 2 * Fintype.card (YI F.ε) - F.z0 ≤ drowL L (R1topNF F eW W) ∧
      -- `d^col(Q_{2b,1L}) ≥ 3 k_R' + s_R' − 2 r_{1R}' − z_{0R}'`
      (3 * G.kR + Fintype.card (XI G.ε G.z0) : ℤ) - 2 * Fintype.card (YI G.ε) - G.z0 ≤ dcolL L (Q2b1LNF G)

end NF
end KDV
