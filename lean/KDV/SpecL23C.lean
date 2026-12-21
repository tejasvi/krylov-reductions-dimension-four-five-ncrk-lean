import KDV.SpecL23M

/-!
# Lean statements: the numerical assertions of Lemmas 2.2 and 2.3 for the normal-form quantities

The setting, the normal forms `F : NF22` (Lemma 2.2(1)), the row coordinates `W` (Lemma 2.2(3)), `G : NF23`
(Lemma 2.3) and the families `crkL`, `ncrkL`, `dcolL`, `drowL`, `dimL` are those of `KDV.SpecL23M`. The quantities:
`N = ncrk(L) − r`, `r_Q = crk(Q)`, `r_R = crk(R)`, `d_Q = d^col(Q)`, `d_R = d^row(R)`; for the first stage
`s_Q = s* = |XI ε z₀|`, `r_{1Q} = r₁* = |YI ε|`, `z_{0Q} = z₀*`, `m₁^{(1)*} = #{i : ε_i = 1}`, `r_{Q_Q}` (`rQQ`) and
`k_Q = k_t`; for the second stage `r_R' = crk(R_{2,bot})`, `s_R' = |XI ε' z₀'|`, `r_{1R}' = |YI ε'|`, `z_{0R}' = z₀'`,
`m_{1R}^{(1)'} = #{i : ε'_i = 1}`, `r_{R_R}'` (`rRRNF`) and `k_R'`.

* `stmt_lem22_rQQ` (**Lemma 2.2(2)**, both stages): `r_{Q_Q} ≤ m₁^{(1)*} + z₀*` and
  `r_{R_R}' ≤ m_{1R}^{(1)'} + z_{0R}'`.
* `stmt_lem22_residual_ext` (**Lemmas 2.1 and 2.2(3)**): the residual matrix `ℳ = (P₂₁ Q₂₁; R₁ 0)` satisfies
  `dim ℳ ≤ 3` and `ncrk(ℳ) ≥ N`; `2N ≤ 3(r − r_R + k_t − s*) ≤ 3(r − r_R − (s* − r₁*))`;
  `3N + d_Q + 6r_R + 5s* − r₁* − 5k_t ≤ 6r` (eq:mstar-col); `5N ≤ 3r + 3(r_Q − r_R)` (eq:5N-side).
* `stmt_lem23_rRp` (**Lemma 2.3**, preamble): `r_R' ≤ r_R − k_Q`.
* `stmt_lem23_z0` (**Lemma 2.3(2)**): `N ≤ r_Q + s_Q − z_{0Q} − k_Q` and `N − k_Q ≤ r_R' + s_R' − z_{0R}' − k_R'`.
* `stmt_lem23_dcolR` (**Lemma 2.3(3)**, third bound): `d^col(R) ≤ 4k_Q + 4r_R' + 2s_R' − 3N`.
* `stmt_lem23_cons` (**Lemma 2.3(4) and (5)**, the consequences): `2N ≤ 3(r − r_Q + k_R' − s_R')`,
  `3N + d_R + 6r_Q + 5s_R' − r_{1R}' − 5k_R' ≤ 6r`, `3N + k_Q + 6r_Q + 7s_R' − 2r_{1R}' − 3k_R' − z_{0R}' ≤ 6r`,
  `3N + 3s_Q + 4s_R' + k_Q + 3k_R' − 3r_{1Q} − 5r_{1R}' − z_{0R}' ≤ 3r` and
  `3N + 4s_Q + 3s_R' + 3k_Q + k_R' − 5r_{1Q} − 3r_{1R}' − z_{0Q} ≤ 3r`.

As in `KDV.SpecL23M`, the statements quantify over every normal form `F`, every row form `W` (with
`k_t = crk(R₁) = d^col(R₁)` and, for Lemma 2.3, `R_{2,bot} Q₂₁ ≡ 0` as hypotheses) and every normal form `G`; there is
no restriction on `dim L` or on `N`.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

/-- **Lemma 2.2(2)**, the block counts of the terminal pencil, for both stages: `r_{Q_Q} ≤ m₁^{(1)*} + z₀*` for every
normal form `F` of Lemma 2.2(1), and `r_{R_R}' ≤ m_{1R}^{(1)'} + z_{0R}'` for every normal form `G` of Lemma 2.3. -/
def stmt_lem22_rQQ : Prop :=
  (∀ (K : Type) [Field K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
      (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (F : NF22 L B₀ B₁ B₂),
      rQQ L B₀ ≤ Fintype.card {i // F.ε i = 1} + F.z0) ∧
  (∀ (K : Type) [Field K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
      (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (F : NF22 L B₀ B₁ B₂) (kt c'' : ℕ)
      (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
      (B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (G : NF23 L F eW W B₀' B₁' B₂'),
      rRRNF F eW W B₀' ≤ Fintype.card {i // G.ε i = 1} + G.z0)

/-- **Lemmas 2.1 and 2.2(3)**, the residual matrix and the consequences: for every normal form `F` and row form `W`,
`ℳ = (P₂₁ Q₂₁; R₁ 0)` has `dim ℳ ≤ 3` and `ncrk(ℳ) ≥ N`, and `2N ≤ 3(r − r_R + k_t − s*) ≤ 3(r − r_R − (s* − r₁*))`,
`3N + d_Q + 6r_R + 5s* − r₁* − 5k_t ≤ 6r`, `5N ≤ 3r + 3(r_Q − r_R)`. -/
def stmt_lem22_residual_ext : Prop :=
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
      -- `dim ℳ ≤ 3`, `ncrk(ℳ) ≥ N`
      dimL L (resNF F) ≤ 3 ∧ N ≤ ncrkL L (resNF F) ∧
      -- `2N ≤ 3(r − r_R + k_t − s*) ≤ 3(r − r_R − (s* − r₁*))`
      2 * N ≤ 3 * ((r : ℤ) - crkL L (fun B => B.toBlocks₂₁) + kt - Fintype.card (XI F.ε F.z0)) ∧
      3 * ((r : ℤ) - crkL L (fun B => B.toBlocks₂₁) + kt - Fintype.card (XI F.ε F.z0)) ≤
        3 * ((r : ℤ) - crkL L (fun B => B.toBlocks₂₁) - (Fintype.card (XI F.ε F.z0) - Fintype.card (YI F.ε))) ∧
      -- (eq:mstar-col)
      3 * N + dcolL L (fun B => B.toBlocks₁₂) + 6 * (crkL L (fun B => B.toBlocks₂₁) : ℤ) +
        5 * Fintype.card (XI F.ε F.z0) - Fintype.card (YI F.ε) - 5 * kt ≤ 6 * r ∧
      -- (eq:5N-side)
      5 * N ≤ 3 * r + 3 * ((crkL L (fun B => B.toBlocks₁₂) : ℤ) - crkL L (fun B => B.toBlocks₂₁))

/-- **Lemma 2.3**, preamble: for every normal form `F` and row form `W`, `r_R' = crk(R_{2,bot}) ≤ r_R − k_Q`. -/
def stmt_lem23_rRp : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    ∀ B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀ ∈ L → B₁ ∈ L → B₂ ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) →
    ∀ (F : NF22 L B₀ B₁ B₂) (kt c'' : ℕ) (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K),
      IsUnit W.det → (∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) →
      crkL L (R1NF F) = kt → dcolL L (R1NF F) = kt →
      (crkL L (R2botNF F eW W) : ℤ) ≤ crkL L (fun B => B.toBlocks₂₁) - kt

/-- **Lemma 2.3(2)**, the `z₀`-elimination bounds of both stages: for every normal form `F`, row form `W` and normal
form `G`, `N ≤ r_Q + s_Q − z_{0Q} − k_Q` and `N − k_Q ≤ r_R' + s_R' − z_{0R}' − k_R'`. -/
def stmt_lem23_z0 : Prop :=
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
      N ≤ (crkL L (fun B => B.toBlocks₁₂) : ℤ) + Fintype.card (XI F.ε F.z0) - F.z0 - kt ∧
      N - kt ≤ (crkL L (R2botNF F eW W) : ℤ) + Fintype.card (XI G.ε G.z0) - G.z0 - G.kR

/-- **Lemma 2.3(3)**, the third bound: for every normal form `F`, row form `W` and normal form `G`,
`d^col(R) ≤ 4k_Q + 4r_R' + 2s_R' − 3N`. -/
def stmt_lem23_dcolR : Prop :=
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
      (dcolL L (fun B => B.toBlocks₂₁) : ℤ) ≤
        4 * kt + 4 * (crkL L (R2botNF F eW W) : ℤ) + 2 * Fintype.card (XI G.ε G.z0) - 3 * N

/-- **Lemma 2.3(4) and (5)**, the consequences: for every normal form `F`, row form `W` and normal form `G`,
`2N ≤ 3(r − r_Q + k_R' − s_R')`, `3N + d_R + 6r_Q + 5s_R' − r_{1R}' − 5k_R' ≤ 6r`,
`3N + k_Q + 6r_Q + 7s_R' − 2r_{1R}' − 3k_R' − z_{0R}' ≤ 6r`,
`3N + 3s_Q + 4s_R' + k_Q + 3k_R' − 3r_{1Q} − 5r_{1R}' − z_{0R}' ≤ 3r` and
`3N + 4s_Q + 3s_R' + 3k_Q + k_R' − 5r_{1Q} − 3r_{1R}' − z_{0Q} ≤ 3r`. -/
def stmt_lem23_cons : Prop :=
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
      -- Lemma 2.3(4)
      2 * N ≤ 3 * ((r : ℤ) - crkL L (fun B => B.toBlocks₁₂) + G.kR - Fintype.card (XI G.ε G.z0)) ∧
      3 * N + drowL L (fun B => B.toBlocks₂₁) + 6 * (crkL L (fun B => B.toBlocks₁₂) : ℤ) +
        5 * Fintype.card (XI G.ε G.z0) - Fintype.card (YI G.ε) - 5 * G.kR ≤ 6 * r ∧
      3 * N + kt + 6 * (crkL L (fun B => B.toBlocks₁₂) : ℤ) + 7 * Fintype.card (XI G.ε G.z0) -
        2 * Fintype.card (YI G.ε) - 3 * G.kR - G.z0 ≤ 6 * r ∧
      -- Lemma 2.3(5)
      3 * N + 3 * Fintype.card (XI F.ε F.z0) + 4 * Fintype.card (XI G.ε G.z0) + kt + 3 * G.kR -
        3 * Fintype.card (YI F.ε) - 5 * Fintype.card (YI G.ε) - G.z0 ≤ 3 * r ∧
      3 * N + 4 * Fintype.card (XI F.ε F.z0) + 3 * Fintype.card (XI G.ε G.z0) + 3 * kt + G.kR -
        5 * Fintype.card (YI F.ε) - 3 * Fintype.card (YI G.ε) - F.z0 ≤ 3 * r

end NF
end KDV
