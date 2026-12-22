import KDV.SpecL23M

/-!
# Lean statement: Proposition 3.1 in the coordinates of the normal forms of Lemmas 2.2 and 2.3

Let `L ⊆ Mat_{(r+c)×(r+b)}(K)` (`K` algebraically closed, `dim L ≤ 4`) contain `A = diag(I_r, 0)`, have all ranks
`≤ r`, and satisfy `r < 2N`, `N = ncrk(L) − r` (the hypotheses of Lemma 2.3). Fix, as in `KDV.NF.stmt_lem23_matrix`:
* a normal form `F : NF22 L B₀ B₁ B₂` of Lemma 2.2(1) (`F^r = S₁ ⊕ S₂`, `S₁` indexed by `XI ε z₀ ⊕ YI ε`,
  `s_Q = |XI ε z₀|`, `r_{1Q} = |YI ε|`);
* row coordinates `W` of Lemma 2.2(3): `W R S⁻¹ = (R_{1,top} R_{2,top}; 0 R_{2,bot})` with `k_Q` rows on top,
  `R_{2,bot} Q₂₁ ≡ 0` and `k_Q = crk(R₁) = d^col(R₁)`;
* a normal form `G : NF23 L F eW W B₀' B₁' B₂'` of Lemma 2.3 (`S₂ = S_{2a} ⊕ S_{2b}`, `S_{2b}` indexed by
  `XI ε' z₀' ⊕ YI ε'`, `s_R' = |XI ε' z₀'|`, `r_{1R}' = |YI ε'|`, `a = dim S_{2a}`, and `k_R'` columns `Q_{2b,1L}`).

The blocks are those of `KDV.NF.SpecL23M`: `P_{2b,1}` (`P2b1NF`, rows `S_{2b}`, columns `S₁`), `Q_{2b,1L}`
(`Q2b1LNF`), `R_{1,top}` (`R1topNF`), the reduced residual `𝒩̃ = (P_{2b,1} Q_{2b,1L}; R_{1,top} 0)` (`NTildeNF`) and
`𝒩_BIG = (P_{2b,1} P_{2b,2a} Q_{2b,1L}; R_{1,top} R_{2a,top} 0; 0 R_{2a,bot,1} 0)` (`NBigNF`).

`stmt_prop31_nf` (**Proposition 3.1**, the bilinear syzygy lemma, in these coordinates): if `k_Q = r_{1Q}` and
`k_R' = r_{1R}'`, then there are constant matrices `W₁` (`k_R' × p_Q*`) and `A₁` (`p_R'* × k_Q`) with
`P_{2b,1}(B) = Q_{2b,1L}(B) W₁ + A₁ R_{1,top}(B)` for every `B ∈ L`; consequently `ncrk(𝒩̃) = k_Q + k_R'`
`= r_{1Q} + r_{1R}'` and `N ≤ ncrk(𝒩_BIG) ≤ a + r_{1Q} + r_{1R}' = r − s_Q − s_R'`.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

/-- **Proposition 3.1** in the coordinates of the normal forms of Lemmas 2.2 and 2.3: under the hypotheses of
`stmt_lem23_matrix`, with `dim L ≤ 4` and `r < 2N`, if `k_Q = r_{1Q}` and `k_R' = r_{1R}'`, then
`P_{2b,1} = Q_{2b,1L} W₁ + A₁ R_{1,top}` with constant `W₁`, `A₁`, `ncrk(𝒩̃) = k_Q + k_R'`, and
`N ≤ ncrk(𝒩_BIG) ≤ a + r_{1Q} + r_{1R}' = r − s_Q − s_R'`. -/
def stmt_prop31_nf : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    finrank K L ≤ 4 →
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let N : ℤ := (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r
    (r : ℤ) < 2 * N →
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
      -- `k_Q = r_{1Q}` and `k_R' = r_{1R}'`
      kt = Fintype.card (YI F.ε) → G.kR = Fintype.card (YI G.ε) →
      -- the decomposition `P_{2b,1} = Q_{2b,1L} W₁ + A₁ R_{1,top}`
      (∃ (W₁ : Matrix (Fin G.kR) (XI F.ε F.z0 ⊕ YI F.ε) K) (A₁ : Matrix (XI G.ε G.z0 ⊕ YI G.ε) (Fin kt) K),
        ∀ B ∈ L, P2b1NF G B = Q2b1LNF G B * W₁ + A₁ * R1topNF F eW W B) ∧
      -- `ncrk(𝒩̃) = k_Q + k_R'`
      ncrkL L (NTildeNF G) = kt + G.kR ∧
      -- `N ≤ ncrk(𝒩_BIG) ≤ a + r_{1Q} + r_{1R}' = r − s_Q − s_R'`
      N ≤ ncrkL L (NBigNF G) ∧
      ncrkL L (NBigNF G) ≤ G.a + Fintype.card (YI F.ε) + Fintype.card (YI G.ε) ∧
      ((G.a + Fintype.card (YI F.ε) + Fintype.card (YI G.ε) : ℕ) : ℤ) =
        r - Fintype.card (XI F.ε F.z0) - Fintype.card (XI G.ε G.z0)

end NF
end KDV
