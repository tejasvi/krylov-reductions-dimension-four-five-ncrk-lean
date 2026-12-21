import KDV.SpecNF23Gen
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Lean statements: the residual matrices of Lemma 2.2(3) and Lemma 2.3(4)–(5)

Let `L`, `B₀, B₁, B₂` and a normal form `F : NF22 L B₀ B₁ B₂` of Lemma 2.2(1) be as in `KDV.NF.SpecNF`, with
`F^r = S₁ ⊕ S₂` (`S₁` indexed by `XI ε z₀ ⊕ YI ε`, `p_Q* = s* + r₁*`), row coordinates `W` of Lemma 2.2(3)
(`W R S⁻¹ = (R_{1,top} R_{2,top}; 0 R_{2,bot})`, `k_t` rows on top, `k_t = crk(R₁) = d^col(R₁)`), and, for
Lemma 2.3, a normal form `G : NF23 L F eW W B₀' B₁' B₂'` (`S₂ = S_{2a} ⊕ S_{2b}`, `S_{2b}` indexed by
`XI ε' z₀' ⊕ YI ε'`). All blocks are taken in these coordinates: `P(B)` becomes `S P(B) S⁻¹` (`PNF`), then
`diag(I, U) S P(B) S⁻¹ diag(I, U⁻¹)`; `R(B)` becomes `W R(B) S⁻¹`, then the rows below `R_{1,top}` are changed by `W₂`
and the columns `S₂` by `U⁻¹`; `Q₂₁(B)` becomes `U Q₂₁(B) W'`.

For a family `M(B)`, `B ∈ L`, of matrices: `crk` is the maximal rank (`crkL`), `ncrk` the minimal compression size
(`ncrkL`), `d^col` and `d^row` the dimensions of the spans of the column and row spaces (`dcolL`, `drowL`), and `dim`
the dimension of the span of the matrices (`dimL`). With `r_Q = crk(Q)`, `r_R = crk(R)`, `d_Q = d^col(Q)`,
`d_R = d^row(R)` and `N = ncrk(L) − r`:

* `stmt_lem22_residual` (**Lemma 2.2(3)**, the residual matrix): `ℳ = (P₂₁ Q₂₁; R₁ 0)` (`resNF`) satisfies
  `crk(ℳ) ≤ r − r_R + k_t − s*` and `d^col(ℳ) ≥ d_Q − p_Q* + k_t`; consequently `2N ≤ 3r_R − k_t` and
  `N ≤ k_t + r − p_Q*`.
* `stmt_lem23_matrix` (**Lemma 2.3(4) and (5)**): along `F^r = S₁ ⊕ S_{2a} ⊕ S_{2b}`,
  `𝒩_BIG = (P_{2b,1} P_{2b,2a} Q_{2b,1L}; R_{1,top} R_{2a,top} 0; 0 R_{2a,bot,1} 0)` (`NBigNF`) satisfies
  `dim 𝒩_BIG ≤ 3`, `ncrk(𝒩_BIG) ≥ N`, `crk(𝒩_BIG) ≤ r − r_Q + k_R' − s_R'`,
  `d^row(𝒩_BIG) ≥ k_R' + d_R − s_R' − r_{1R}'`, `d^col(𝒩_BIG) ≥ k_Q + d^col(Q_{2b,1L})`, and
  `𝒩̃ = (P_{2b,1} Q_{2b,1L}; R_{1,top} 0)` (`NTildeNF`) satisfies `dim 𝒩̃ ≤ 3`, `ncrk(𝒩̃) ≥ N − a` with
  `a = r − s_Q − r_{1Q} − s_R' − r_{1R}'`, `crk(𝒩̃) ≤ r_{1Q} + r_{1R}'`, `d^col(𝒩̃) ≥ k_Q + d^col(Q_{2b,1L})` and
  `d^row(𝒩̃) ≥ k_R' + d^row(R_{1,top})`.

The statements quantify over every normal form `F`, every row form `W` (with the facts `k_t = crk(R₁) = d^col(R₁)`
and, for Lemma 2.3, `R_{2,bot} Q₂₁ ≡ 0` as hypotheses) and every normal form `G`, as `stmt_lem23_normal_form_gen`
does; there is no linear-independence hypothesis on `Q(Bᵢ)` or `R_{2,bot}(Bᵢ')`. The numerical consequences of
`𝒩_BIG` and `𝒩̃` (via [Tom26c, Theorem 1.4(2), (3)]) are not restated; they are part of `KrylovIneqs` and of E3
(`2N ≤ 3(r − r_Q + k_R' − s_R')`) of `Syz.stmt_krylov_params_ext`.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

variable {K : Type} [Field K]

section Families

variable {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) {m n : Type} [Fintype m]
  [Fintype n]

/-- `crk(M)` of a family `M(B)`, `B ∈ L`: the maximal rank. -/
noncomputable def crkL (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) : ℕ :=
  sSup ((fun B => (M B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))

/-- `ncrk(M)` of a family `M(B)`, `B ∈ L`: the minimal compression size (rows and columns indexed by `Fin`). -/
noncomputable def ncrkL (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) : ℕ :=
  ncrkOver K ((fun B => (M B).reindex (Fintype.equivFin m) (Fintype.equivFin n)) ''
    (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))

/-- `d^col(M)`: the dimension of the span of the column spaces of `M(B)`, `B ∈ L`. -/
noncomputable def dcolL (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) : ℕ :=
  finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    Set.range (M B).mulVecLin))

/-- `d^row(M)`: the dimension of the span of the row spaces of `M(B)`, `B ∈ L`. -/
noncomputable def drowL (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) : ℕ :=
  finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    Set.range (M B)ᵀ.mulVecLin))

/-- `dim(M)`: the dimension of the span of the matrices `M(B)`, `B ∈ L`. -/
noncomputable def dimL (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) : ℕ :=
  finrank K (Submodule.span K ((fun B => M B) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))))

end Families

section Blocks

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- `P(B)` in the coordinates of `F`: `S P(B) S⁻¹` along `S₁ ⊕ S₂`. -/
noncomputable def PNF (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K :=
  (F.S * B.toBlocks₁₁ * F.S⁻¹).reindex F.eR F.eR

/-- The residual matrix `ℳ(B) = (P₂₁(B) Q₂₁(B); R₁(B) 0)` of the compression of Lemma 2.2(1). -/
noncomputable def resNF (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (Fin F.p' ⊕ Fin c) ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.q) K :=
  Matrix.fromBlocks (PNF F B).toBlocks₂₁ (Q21NF F B) (R1NF F B) 0

variable (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)

/-- `R_{1,top}(B)`: the top `k_t` rows and the columns `S₁` of `W R(B) S⁻¹`. -/
noncomputable def R1topNF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : Matrix (Fin kt) (XI F.ε F.z0 ⊕ YI F.ε) K :=
  ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₁

variable {F eW W} {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (G : NF23 L F eW W B₀' B₁' B₂')

/-- `R_{2a,top}(B)`: the top `k_t` rows and the columns `S_{2a}` of `W R(B) S⁻¹ diag(I, U⁻¹)`. -/
noncomputable def R2aTopNF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : Matrix (Fin kt) (Fin G.a) K :=
  ((((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₂ * G.U⁻¹).reindex (Equiv.refl _) G.eS).toCols₁

/-- `R_{2a,bot,1}(B)`: the first `q_R'*` rows of `W₂ R_{2,bot}(B) U⁻¹` and the columns `S_{2a}`. -/
noncomputable def R2aBot1NF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : Matrix (Fin G.q) (Fin G.a) K :=
  ((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS).toBlocks₁₁

/-- `P_{2b,1}(B)`: the rows `S_{2b}` and the columns `S₁` of `diag(I, U) S P(B) S⁻¹ diag(I, U⁻¹)`. -/
noncomputable def P2b1NF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (XI G.ε G.z0 ⊕ YI G.ε) (XI F.ε F.z0 ⊕ YI F.ε) K :=
  ((G.U * (PNF F B).toBlocks₂₁).reindex G.eS (Equiv.refl _)).toRows₂

/-- `P_{2b,2a}(B)`: the rows `S_{2b}` and the columns `S_{2a}` of `diag(I, U) S P(B) S⁻¹ diag(I, U⁻¹)`. -/
noncomputable def P2b2aNF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (XI G.ε G.z0 ⊕ YI G.ε) (Fin G.a) K :=
  ((G.U * (PNF F B).toBlocks₂₂ * G.U⁻¹).reindex G.eS G.eS).toBlocks₂₁

/-- `Q_{2b,1L}(B)`: the rows `S_{2b}` and the first `k_R'` columns of `U Q₂₁(B) W'`. -/
noncomputable def Q2b1LNF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (XI G.ε G.z0 ⊕ YI G.ε) (Fin G.kR) K :=
  ((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁

/-- `𝒩_BIG(B) = (P_{2b,1} P_{2b,2a} Q_{2b,1L}; R_{1,top} R_{2a,top} 0; 0 R_{2a,bot,1} 0)`: rows
`S_{2b} ⊕ (F^{k_t} ⊕ F^{q_R'*})`, columns `(S₁ ⊕ S_{2a}) ⊕ F^{k_R'}`. -/
noncomputable def NBigNF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix ((XI G.ε G.z0 ⊕ YI G.ε) ⊕ (Fin kt ⊕ Fin G.q)) (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ Fin G.kR) K :=
  Matrix.fromBlocks (Matrix.fromCols (P2b1NF G B) (P2b2aNF G B)) (Q2b1LNF G B)
    (Matrix.fromBlocks (R1topNF F eW W B) (R2aTopNF G B) 0 (R2aBot1NF G B)) 0

/-- `𝒩̃(B) = (P_{2b,1} Q_{2b,1L}; R_{1,top} 0)`: rows `S_{2b} ⊕ F^{k_t}`, columns `S₁ ⊕ F^{k_R'}`. -/
noncomputable def NTildeNF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix ((XI G.ε G.z0 ⊕ YI G.ε) ⊕ Fin kt) ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.kR) K :=
  Matrix.fromBlocks (P2b1NF G B) (Q2b1LNF G B) (R1topNF F eW W B) 0

end Blocks

/-- **Lemma 2.2(3)**, the residual matrix: for every normal form `F` of Lemma 2.2(1) and row coordinates `W` of
Lemma 2.2(3) (`W R S⁻¹` block upper triangular with `k_t = crk(R₁) = d^col(R₁)` rows on top), the residual matrix
`ℳ = (P₂₁ Q₂₁; R₁ 0)` satisfies `crk(ℳ) ≤ r − r_R + k_t − s*` and `d^col(ℳ) ≥ d_Q − p_Q* + k_t`, and
`2N ≤ 3r_R − k_t`, `N ≤ k_t + r − p_Q*`. -/
def stmt_lem22_residual : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let N : ℤ := (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r
    ∀ B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀ ∈ L → B₁ ∈ L → B₂ ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) →
    ∀ (F : NF22 L B₀ B₁ B₂) (kt c'' : ℕ) (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K),
      IsUnit W.det → (∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) →
      crkL L (R1NF F) = kt → dcolL L (R1NF F) = kt →
      (crkL L (resNF F) : ℤ) ≤ r - crkL L (fun B => B.toBlocks₂₁) + kt - Fintype.card (XI F.ε F.z0) ∧
      (dcolL L (fun B => B.toBlocks₁₂) : ℤ) - (Fintype.card (XI F.ε F.z0) + Fintype.card (YI F.ε)) + kt ≤
        dcolL L (resNF F) ∧
      2 * N ≤ 3 * (crkL L (fun B => B.toBlocks₂₁) : ℤ) - kt ∧
      N ≤ kt + r - (Fintype.card (XI F.ε F.z0) + Fintype.card (YI F.ε))

/-- **Lemma 2.3(4) and (5)**, the residual submatrices: for every normal form `F` of Lemma 2.2(1), row coordinates `W`
of Lemma 2.2(3) (`W R S⁻¹` block upper triangular, `R_{2,bot} Q₂₁ ≡ 0`, `k_Q = crk(R₁) = d^col(R₁)`) and normal form
`G` of Lemma 2.3, `𝒩_BIG` satisfies `dim ≤ 3`, `ncrk ≥ N`, `crk ≤ r − r_Q + k_R' − s_R'`,
`d^row ≥ k_R' + d_R − s_R' − r_{1R}'`, `d^col ≥ k_Q + d^col(Q_{2b,1L})`, and `𝒩̃` satisfies `dim ≤ 3`,
`ncrk ≥ N − a` (`a = r − s_Q − r_{1Q} − s_R' − r_{1R}'`), `crk ≤ r_{1Q} + r_{1R}'`, `d^col ≥ k_Q + d^col(Q_{2b,1L})`,
`d^row ≥ k_R' + d^row(R_{1,top})`. -/
def stmt_lem23_matrix : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let N : ℤ := (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r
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
      -- `a = r − s_Q − r_{1Q} − s_R' − r_{1R}'`
      (G.a : ℤ) = r - (Fintype.card (XI F.ε F.z0) + Fintype.card (YI F.ε) + Fintype.card (XI G.ε G.z0) +
        Fintype.card (YI G.ε)) ∧
      -- Lemma 2.3(4): `𝒩_BIG`
      dimL L (NBigNF G) ≤ 3 ∧ N ≤ ncrkL L (NBigNF G) ∧
      (crkL L (NBigNF G) : ℤ) ≤ r - crkL L (fun B => B.toBlocks₁₂) + G.kR - Fintype.card (XI G.ε G.z0) ∧
      (G.kR : ℤ) + drowL L (fun B => B.toBlocks₂₁) - Fintype.card (XI G.ε G.z0) - Fintype.card (YI G.ε) ≤
        drowL L (NBigNF G) ∧
      kt + dcolL L (Q2b1LNF G) ≤ dcolL L (NBigNF G) ∧
      -- Lemma 2.3(5): `𝒩̃`
      dimL L (NTildeNF G) ≤ 3 ∧ N - G.a ≤ ncrkL L (NTildeNF G) ∧
      crkL L (NTildeNF G) ≤ Fintype.card (YI F.ε) + Fintype.card (YI G.ε) ∧
      kt + dcolL L (Q2b1LNF G) ≤ dcolL L (NTildeNF G) ∧
      G.kR + drowL L (R1topNF F eW W) ≤ drowL L (NTildeNF G)

end NF
end KDV
