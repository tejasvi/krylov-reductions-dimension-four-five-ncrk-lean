import KDV.SpecSyzGen
import KDV.SyzDecomp

/-!
# Lean statements: the block normal forms of Lemma 2.2(1) and (3) of the paper

Let `L ⊆ Mat_{(r+c)×(r+b)}(K)` (`K` algebraically closed) contain `A = diag(I_r, 0)` and have all ranks `≤ r`, so
every member is `B = (P(B) Q(B); R(B) 0)` with `Q(B) = B.toBlocks₁₂` (`r × b`) and `R(B) = B.toBlocks₂₁` (`c × r`).
Let `L = span(A, B₀, B₁, B₂)` with `rank Q(B₀) = r_Q := crk Q(L) ≥ 1` and `Q(B₀), Q(B₁), Q(B₂)` linearly independent
(`dim Q(L) = 3`, as in the paper), and write `Q(t, x, y) = Q(t B₀ + x B₁ + y B₂)`.
An *admissible* basis change is `B ↦ diag(S, W) B diag(S⁻¹, T)` (`S`, `W`, `T` invertible); it fixes `A` and acts by
`Q ↦ S Q T`, `R ↦ W R S⁻¹`.

* `stmt_lem22_normal_form` (**Lemma 2.2(1)**): after an admissible basis change, with the rows of `Q` split as
  `F^r = F^{p*} ⊕ F^{r−p*}` and its columns as `F^b = F^{q*} ⊕ F^{b−q*}`,
  `Q(t, x, y) = (Q₁₁ Q₁₂; Q₂₁ 0)` with
  `Q₁₂(t, x, y) = (t I_{s*} + P*(x, y) | Q*_Q(x, y); (R̃*_right(x, y) 0_{r₁*×z₀*}) | 0)` (`Q12NF`), where
  `R̃*_right = ⊕_i L_{ε_i}` (`ε_i ≥ 1`, `m₁*` blocks, `r₁* = ∑ ε_i` rows, `r₁* + m₁*` columns), the rows of `Q₁₂` are
  indexed by `XI ε z₀ ⊕ YI ε` (`s* = ∑ (ε_i + 1) + z₀` and `r₁*` rows, `p* = s* + r₁*`), `P*` and `Q*_Q` are linear in
  `(x, y)`, `crk(Q₁₂) = s*`, `crk(Q*_Q) = r_{Q_Q}`, `(R̃*_right 0) Q*_Q ≡ 0`, and `q* = r_Q − s*`. Here `r_{Q_Q}` is
  the commutative rank of the block `Q_Q` of `Q` at `B₀`, i.e. of `Q(B)` restricted to `ker Q(B₀)` (`rQQ`).
  The data and properties are bundled as `NF22`.
* `stmt_lem22_row_form` (**Lemma 2.2(3)**, the row form): in the coordinates of (1), with `R = (R₁ | R₂)` along
  `F^{p*} ⊕ F^{r−p*}`, there is an invertible `W` with `W R = (R_{1,top} R_{2,top}; 0 R_{2,bot})`, where
  `R_{1,top}` has `k_t := crk(R₁) = d^col(R₁) = ncrk(R₁) ≤ r₁*` rows and `R_{2,bot} Q₂₁ ≡ 0`.

The numerical consequences of Lemma 2.2(2) and (3) are the inequalities of `stmt_stage` and `stmt_krylov_params`.
-/

namespace KDV
namespace NF

open Matrix Module MLNC SyzGen

variable {K : Type} [Field K]

/-- `Q₁₂(t, x, y) = (t I + P*(x, y) | Q*_Q(x, y); (⊕ L_{ε_i}(x, y) | 0) | 0)` with `P* = x P₁ + y P₂` and
`Q*_Q = x QQ₁ + y QQ₂`. -/
def Q12NF {m : ℕ} (ε : Fin m → ℕ) (z0 n : ℕ) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K)
    (QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K) (t x y : K) : Matrix (XI ε z0 ⊕ YI ε) (XI ε z0 ⊕ Fin n) K :=
  Matrix.fromBlocks (t • 1 + (x • P₁ + y • P₂)) (x • QQ₁ + y • QQ₂)
    (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) 0

/-- `r_{Q_Q}`: the commutative rank of `Q(B)` restricted to `ker Q(B₀)`, `B ∈ L`. -/
noncomputable def rQQ {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (B₀ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : ℕ :=
  sSup ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
    finrank K ((LinearMap.ker B₀.toBlocks₁₂.mulVecLin).map B.toBlocks₁₂.mulVecLin)) '' (L : Set _))

/-- **The normal form of Lemma 2.2(1)** for `L` in the coordinates `t B₀ + x B₁ + y B₂`: an invertible row change
`S` and column change `T` of `Q` (the `Q`-part of an admissible basis change), the splittings `eR` of the rows of `Q`
(`(XI ε z₀ ⊕ YI ε) ⊕ F^{p'}`, `p' = r − p*`) and `eC` of its columns (`F^{q} ⊕ (XI ε z₀ ⊕ F^{n})`, `q = q*`), and the
blocks `Q₁₁ = Syz.SEP.lin3 Q11`, `Q₂₁ = Syz.SEP.lin3 Q21` (linear in `(t, x, y)`) and `Q₁₂ = Q12NF`. -/
structure NF22 {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) where
  m : ℕ
  ε : Fin m → ℕ
  z0 : ℕ
  q : ℕ
  n : ℕ
  p' : ℕ
  hε : ∀ i, 1 ≤ ε i
  eR : Fin r ≃ (XI ε z0 ⊕ YI ε) ⊕ Fin p'
  eC : Fin b ≃ Fin q ⊕ (XI ε z0 ⊕ Fin n)
  S : Matrix (Fin r) (Fin r) K
  T : Matrix (Fin b) (Fin b) K
  hS : IsUnit S.det
  hT : IsUnit T.det
  P₁ : Matrix (XI ε z0) (XI ε z0) K
  P₂ : Matrix (XI ε z0) (XI ε z0) K
  QQ₁ : Matrix (XI ε z0) (Fin n) K
  QQ₂ : Matrix (XI ε z0) (Fin n) K
  Q11 : Fin 3 → Matrix (XI ε z0 ⊕ YI ε) (Fin q) K
  Q21 : Fin 3 → Matrix (Fin p') (Fin q) K
  /-- `S Q(t, x, y) T = (Q₁₁ Q₁₂; Q₂₁ 0)`. -/
  form : ∀ t x y : K, (S * (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ * T).reindex eR eC =
    Matrix.fromBlocks (Syz.SEP.lin3 Q11 t x y) (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y) (Syz.SEP.lin3 Q21 t x y) 0
  /-- `crk(Q₁₂) = s*`. -/
  crk12 : sSup (Set.range fun v : Fin 3 → K => (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ (v 0) (v 1) (v 2)).rank) =
    Fintype.card (XI ε z0)
  /-- `crk(Q*_Q) = r_{Q_Q}`. -/
  crkQQ : sSup (Set.range fun v : Fin 2 → K => (v 0 • QQ₁ + v 1 • QQ₂).rank) = rQQ L B₀
  /-- `(R̃*_right 0) Q*_Q ≡ 0`. -/
  hLQ : ∀ x y : K, (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) * (x • QQ₁ + y • QQ₂) = 0
  /-- `q* = r_Q − s*`. -/
  hq : q + Fintype.card (XI ε z0) = B₀.toBlocks₁₂.rank

/-- **Lemma 2.2(1)** of the paper: the normal form exists for every spanning triple `B₀, B₁, B₂` with `Q(B₀), Q(B₁),
Q(B₂)` linearly independent and `rank Q(B₀) = crk Q(L) ≥ 1`. -/
def stmt_lem22_normal_form : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    ∀ B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀ ∈ L → B₁ ∈ L → B₂ ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) →
      LinearIndependent K ![B₀.toBlocks₁₂, B₁.toBlocks₁₂, B₂.toBlocks₁₂] →
      (∀ B ∈ L, B.toBlocks₁₂.rank ≤ B₀.toBlocks₁₂.rank) → 1 ≤ B₀.toBlocks₁₂.rank →
      Nonempty (NF22 L B₀ B₁ B₂)

/-- `R₁(B)`: the first `p*` columns of `R(B) S⁻¹` in the coordinates of `F : NF22`. -/
noncomputable def R1NF {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (F : NF22 L B₀ B₁ B₂)
    (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : Matrix (Fin c) (XI F.ε F.z0 ⊕ YI F.ε) K :=
  ((B.toBlocks₂₁ * F.S⁻¹).reindex (Equiv.refl _) F.eR).toCols₁

/-- **Lemma 2.2(3)** of the paper, **the row form**: in the coordinates of a normal form `F` of Lemma 2.2(1), an
invertible `W` with `W R(B) S⁻¹ = (R_{1,top} R_{2,top}; 0 R_{2,bot})` (rows split by `eW` into `k_t` and the rest),
where `k_t = crk(R₁) = d^col(R₁) = ncrk(R₁) ≤ r₁*` and `R_{2,bot}(B) Q₂₁(B) = 0` for every `B ∈ L`. -/
def stmt_lem22_row_form : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    ∀ B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, B₀ ∈ L → B₁ ∈ L → B₂ ∈ L →
      (∀ B ∈ L, ∃ s t x y : K,
        B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) →
      LinearIndependent K ![B₀.toBlocks₁₂, B₁.toBlocks₁₂, B₂.toBlocks₁₂] →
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
