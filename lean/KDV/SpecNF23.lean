import KDV.SpecNF

/-!
# Lean statement: the block normal form of Lemma 2.3 of the paper

Let `L`, `B₀, B₁, B₂` be as in `KDV.NF.stmt_lem22_normal_form`, and fix the coordinates of Lemma 2.2(1) and (3):
a normal form `F : NF22 L B₀ B₁ B₂` (`F^r = S₁ ⊕ S₂`, `S₁ = F^{p_Q*}` indexed by `XI ε z₀ ⊕ YI ε`, `S₂ = F^{p'}`) and
an invertible `W` with `W R S⁻¹ = (R_{1,top} R_{2,top}; 0 R_{2,bot})` (rows split by `eW` into the first `k_Q`
rows and `c''` rows) and `R_{2,bot} Q₂₁ ≡ 0`. Write `R_{2,bot}(B)` (`R2botNF`, `c'' × p'`) and `Q₂₁(B)` (`Q21NF`,
`p' × q_Q*`). Let `(B₀', B₁', B₂')` be another spanning triple with `rank R_{2,bot}(B₀') = r_R' := crk(R_{2,bot}) ≥ 1`
and `R_{2,bot}(B₀'), R_{2,bot}(B₁'), R_{2,bot}(B₂')` linearly independent: this restricts the normal form to
`dim R_{2,bot} = 3` (the case `dim R_{2,bot} ≤ 2` of the proof of Lemma 2.3 is not formalized here).

**Lemma 2.3** applies Lemma 2.2(1) to the standalone space `Q' := R_{2,bot}ᵀ` in the coordinates
`(t', x', y')` of `(B₀', B₁', B₂')`. Its normal form (`NF23`) consists of an admissible conjugation `diag(I, U)` on
`S₂` (`U` invertible; it acts by `R_{2,bot} ↦ R_{2,bot} U⁻¹` and `Q₂₁ ↦ U Q₂₁`), row operations `W₂` on the rows
`k_Q + 1, …, c − r` of `W R`, a split `S₂ = S_{2a} ⊕ S_{2b}` (`eS`: `F^a ⊕ (XI ε' z₀' ⊕ YI ε')`, `dim S_{2b} = p_R'* =
s_R' + r_{1R}'`) and a split of the rows of `R_{2,bot}` (`eR`: `F^{q_R'*} ⊕ (XI ε' z₀' ⊕ F^{n'})`), such that

`W₂ R_{2,bot} U⁻¹ = (R_{2a,bot,1}  R_{2b,bot,1}; 0  R_{2b,bot,2})` with `R_{2b,bot,2}ᵀ(t', x', y') =
(t' I_{s_R'} + P'*(x', y') | Q'*_Q(x', y'); (R̃'*_right(x', y') 0) | 0)` (the form `Q12NF` of Lemma 2.2(1)),

so that `W R = (R_{1,top} R_{2a,top} R_{2b,top}; 0 R_{2a,bot,1} R_{2b,bot,1}; 0 0 R_{2b,bot,2})`, where
`crk(R_{2b,bot,2}) = s_R'` and `R_{2a,bot,1}` has `q_R'* = r_R' − s_R'` rows, together with the properties of
Lemma 2.2(1) for `Q'` (`crk(Q'*_Q) = r_{R_R}'`, `(R̃'*_right 0) Q'*_Q ≡ 0`), and **Lemma 2.3(1)**: an invertible `W'`
on the `q_Q*` columns of `Q₂₁` (an admissible column change of `Q`) and a split `eQ` of these columns into `k_R'` and
the rest with `U Q₂₁ W' = (Q_{2a,1L} Q_{2a,1R}; Q_{2b,1L} 0)`, where `Q_{2b,1L}` has
`k_R' = crk(Q_{2b,1}) = d^row(Q_{2b,1}) = ncrk(Q_{2b,1}) ≤ min(r_{1R}', q_Q*)` columns, and
`R_{2a,bot,1} Q_{2a,1R} ≡ 0`. The operations `U`, `W₂`, `W'` leave `S₁`, `Q₁₂`, `R_{1,top}` and the zero block below
`R_{1,top}` unchanged (they act only on `S₂`, on the rows below `R_{1,top}`, and on the columns of `Q₁₁`, `Q₂₁`).

`stmt_lem23_rR_pos` is the first claim of Lemma 2.3: if `N = ncrk(L) − r > r/2`, then `r_R' = crk(R_{2,bot}) ≥ 1`.
The matrix-level intermediates of Lemma 2.3(2)–(5) are not stated here; their inequalities are part of
`KrylovIneqs`, and `2N ≤ 3(r − r_Q + k_R' − s_R')` is part of `Syz.stmt_krylov_params_ext`.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

variable {K : Type} [Field K]

section Defs

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- `R_{2,bot}(B)`: the rows below `R_{1,top}` and the columns `S₂` of `W R(B) S⁻¹`. -/
noncomputable def R2botNF (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : Matrix (Fin c'') (Fin F.p') K :=
  ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₂

/-- `Q₂₁(B)`: the rows `S₂` and the first `q_Q*` columns of `S Q(B) T`. -/
noncomputable def Q21NF (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (Fin F.p') (Fin F.q) K :=
  ((F.S * B.toBlocks₁₂ * F.T).reindex F.eR F.eC).toBlocks₂₁

/-- `r_{R_R}'`: the commutative rank of `Q'(B) = R_{2,bot}(B)ᵀ` restricted to `ker Q'(B₀')`, `B ∈ L`. -/
noncomputable def rRRNF (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) (B₀' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : ℕ :=
  sSup ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
    finrank K ((LinearMap.ker (R2botNF F eW W B₀')ᵀ.mulVecLin).map (R2botNF F eW W B)ᵀ.mulVecLin)) '' (L : Set _))

end Defs

/-- **The normal form of Lemma 2.3** in the coordinates `F`, `eW`, `W` of Lemma 2.2(1), (3) and the spanning triple
`(B₀', B₁', B₂')`: the conjugation `U` of `S₂`, the row operations `W₂`, the splits `eS` (`S₂ = S_{2a} ⊕ S_{2b}`) and
`eR` (rows of `R_{2,bot}`), the blocks `R_{2a,bot,1} = lin3 R2a1`, `R_{2b,bot,1} = lin3 R2b1` and
`R_{2b,bot,2} = (Q12NF ε z₀ n P₁ P₂ QQ₁ QQ₂)ᵀ` (in the coordinates `(t', x', y')`), and the column change `W'` of
Lemma 2.3(1) with the split `eQ` (`k_R'` columns `Q_{2b,1L}` and `q₂` further columns). -/
structure NF23 {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ}
    (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) where
  m : ℕ
  ε : Fin m → ℕ
  z0 : ℕ
  q : ℕ
  n : ℕ
  a : ℕ
  hε : ∀ i, 1 ≤ ε i
  eS : Fin F.p' ≃ Fin a ⊕ (XI ε z0 ⊕ YI ε)
  eR : Fin c'' ≃ Fin q ⊕ (XI ε z0 ⊕ Fin n)
  U : Matrix (Fin F.p') (Fin F.p') K
  W₂ : Matrix (Fin c'') (Fin c'') K
  hU : IsUnit U.det
  hW₂ : IsUnit W₂.det
  P₁ : Matrix (XI ε z0) (XI ε z0) K
  P₂ : Matrix (XI ε z0) (XI ε z0) K
  QQ₁ : Matrix (XI ε z0) (Fin n) K
  QQ₂ : Matrix (XI ε z0) (Fin n) K
  R2a1 : Fin 3 → Matrix (Fin q) (Fin a) K
  R2b1 : Fin 3 → Matrix (Fin q) (XI ε z0 ⊕ YI ε) K
  /-- `W₂ R_{2,bot}(t', x', y') U⁻¹ = (R_{2a,bot,1} R_{2b,bot,1}; 0 R_{2b,bot,2})`, `R_{2b,bot,2}ᵀ = Q12NF`. -/
  form : ∀ t x y : K, (W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * U⁻¹).reindex eR eS =
    Matrix.fromBlocks (Syz.SEP.lin3 R2a1 t x y) (Syz.SEP.lin3 R2b1 t x y) 0 (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y)ᵀ
  /-- `crk(R_{2b,bot,2}) = s_R'`. -/
  crk22 : sSup (Set.range fun v : Fin 3 → K => (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ (v 0) (v 1) (v 2)).rank) =
    Fintype.card (XI ε z0)
  /-- `crk(Q'*_Q) = r_{R_R}'`. -/
  crkQQ : sSup (Set.range fun v : Fin 2 → K => (v 0 • QQ₁ + v 1 • QQ₂).rank) = rRRNF F eW W B₀'
  /-- `(R̃'*_right 0) Q'*_Q ≡ 0`. -/
  hLQ : ∀ x y : K, (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) * (x • QQ₁ + y • QQ₂) = 0
  /-- `q_R'* = r_R' − s_R'`. -/
  hq : q + Fintype.card (XI ε z0) = (R2botNF F eW W B₀').rank
  /-- Lemma 2.3(1): the column change `W'` of `Q₂₁` and the split of its columns. -/
  kR : ℕ
  q₂ : ℕ
  eQ : Fin F.q ≃ Fin kR ⊕ Fin q₂
  W' : Matrix (Fin F.q) (Fin F.q) K
  hW' : IsUnit W'.det
  /-- `Q_{2b,1} W' = (Q_{2b,1L} | 0)`. -/
  hQ2b : ∀ B ∈ L, ((U * Q21NF F B * W').reindex eS eQ).toBlocks₂₂ = 0
  /-- `k_R' = crk(Q_{2b,1})`. -/
  crk2b : sSup ((fun B => (((U * Q21NF F B).reindex eS (Equiv.refl _)).toRows₂).rank) ''
    (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = kR
  /-- `k_R' = d^row(Q_{2b,1})`. -/
  drow2b : finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    Set.range (((U * Q21NF F B).reindex eS (Equiv.refl _)).toRows₂)ᵀ.mulVecLin)) = kR
  /-- `k_R' = ncrk(Q_{2b,1})`. -/
  ncrk2b : ncrkOver K ((fun B => (((U * Q21NF F B).reindex eS (Equiv.refl _)).toRows₂).reindex
    (Fintype.equivFin _) (Equiv.refl _)) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = kR
  /-- `k_R' ≤ min(r_{1R}', q_Q*)`. -/
  kR_le : kR ≤ Fintype.card (YI ε) ∧ kR ≤ F.q
  /-- `R_{2a,bot,1} Q_{2a,1R} ≡ 0`. -/
  hRQ : ∀ B ∈ L, ((W₂ * R2botNF F eW W B * U⁻¹).reindex eR eS).toBlocks₁₁ *
    ((U * Q21NF F B * W').reindex eS eQ).toBlocks₁₂ = 0

/-- **[the paper, Lemma 2.3], the block normal form**: for every normal form `F` of Lemma 2.2(1) with row coordinates
`W` of Lemma 2.2(3) (`W R S⁻¹` block upper triangular, `R_{2,bot} Q₂₁ ≡ 0`) and every spanning triple
`(B₀', B₁', B₂')` with `R_{2,bot}(B₀')`, `R_{2,bot}(B₁')`, `R_{2,bot}(B₂')` linearly independent and
`rank R_{2,bot}(B₀') = crk(R_{2,bot}) ≥ 1`, the normal form `NF23` exists. -/
def stmt_lem23_normal_form : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    ∀ (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (F : NF22 L B₀ B₁ B₂) (kt c'' : ℕ)
      (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K), IsUnit W.det →
      (∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) →
      (∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0) →
    ∀ B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀' ∈ L → B₁' ∈ L → B₂' ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂') →
      LinearIndependent K ![R2botNF F eW W B₀', R2botNF F eW W B₁', R2botNF F eW W B₂'] →
      (∀ B ∈ L, (R2botNF F eW W B).rank ≤ (R2botNF F eW W B₀').rank) → 1 ≤ (R2botNF F eW W B₀').rank →
      Nonempty (NF23 L F eW W B₀' B₁' B₂')

/-- **[the paper, Lemma 2.3], `r_R' ≥ 1`**: in the coordinates of a normal form `F` of Lemma 2.2(1) (with `B₀ ∈ L`) and
row coordinates `W` of Lemma 2.2(3) (`W R S⁻¹` block upper triangular with `k_t = crk(R₁) ≤ r₁*` rows on top), if
`r < 2N` (`N = ncrk(L) − r`), then `crk(R_{2,bot}) ≥ 1`. -/
def stmt_lem23_rR_pos : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let N : ℤ := (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r
    (r : ℤ) < 2 * N →
    ∀ (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K), B₀ ∈ L → ∀ (F : NF22 L B₀ B₁ B₂) (kt c'' : ℕ)
      (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K), IsUnit W.det →
      (∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) →
      sSup ((fun B => (R1NF F B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = kt →
      kt ≤ Fintype.card (YI F.ε) →
      1 ≤ sSup ((fun B => (R2botNF F eW W B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))

end NF
end KDV
