import KDV.Spec6
import KDV.ParamsStage
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Interface for Proposition 3.1 (the bilinear syzygy lemma) and Theorem 1.2

Proposition 3.1 is used by Theorem 1.2 only after both Krylov stages are known to have all right-singular blocks
`L₁` (`ε ≡ 1`), no zero columns (`z₀ = 0`) and `k_t = r₁ =: k`. Then `s = 2k`, and in suitable bases (the columns
of the blocks `L₁` ordered as `(x-columns, y-columns)`) the terminal blocks are

* stage 1, coordinates `(t, x, y)`: `Q°(t,x,y) = (t + x P₁ + y P₂; x I  y I)` (`Qcirc`, the first `s` columns of
  `Q₁₂`) and `R°(t,x,y) = (−(x I  y I) | t + x B₁ + y B₂)` (`Rcirc`, the normalized `R_{1,top}`), `R° Q° = 0`;
* stage 2 (on `R_{2,bot}ᵀ`), coordinates `(t', x', y') = g (t, x, y)` (`pc`, `g` invertible):
  `C = (t' + x' P₁' + y' P₂' | (x' I; y' I))` (`Ccirc`, the first `s'` rows of `R_{2b,bot,2}`) and
  `D = (−(x' I; y' I); t' + x' B₁' + y' B₂')` (`Dcirc`, the normalized `Q_{2b,1L}`), `C D = 0`.

The polynomial versions over `K[t, x, y] = MvPolynomial (Fin 3) K` are `CP`, `DP` (primed coordinates are the linear
forms `lf g i = ∑_j g_{ij} X_j`; Claim A for `(Q°ᵀ, R°ᵀ)` is the case `g = 1` with transposed data).

* `StageExplicit`, `stmt_stage_explicit`: the stage interface `stmt_stage` with the block counts `m₁`, `m₁⁽¹⁾`
  ((h): `s = r₁ + m₁ + z₀`, `m₁⁽¹⁾ ≤ m₁`, `m₁⁽¹⁾ = m₁ → r₁ = m₁`, `r_{Q_Q} ≤ m₁⁽¹⁾ + z₀`) and, in the case above,
  the explicit terminal data ((i)–(k)).
* `stmt_krylov_params_ext`: `stmt_krylov_params` with E1 (`5N ≤ 3r ± 3(r_Q − r_R)`), E2
  (`2N ≤ 3(r − r_R + k_Q − s_Q)`), E3 (`2N ≤ 3(r − r_Q + k_R' − s_R')`), E4 ((h) for both stages) and E5
  (Proposition 3.1 in the case above: `N ≤ r − s_Q − s_R'`).
* `stmt_claimA` (Claim A), `stmt_claimB` (Claim B), `stmt_kernel` (the kernel step), `stmt_rowvec` (row vectors killing
  `ker (x I  y I)`), `stmt_decomp` (the decomposition `P = D W₁ + A₁ R°`), `stmt_prop31` (Proposition 3.1 on `L`).
* `stmt_thm_alpha4_exact_12`: `M_{F,4}(12) = 18`.
-/

namespace KDV
namespace Syz

open Matrix Module MLNC

variable {K : Type} [Field K]

/-! ### The explicit terminal blocks -/

/-- `Q°(t, x, y) = (t + x P₁ + y P₂; x I  y I)`. -/
def Qcirc {k : ℕ} (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (t x y : K) :
    Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) (Fin k ⊕ Fin k) K :=
  Matrix.fromRows (t • 1 + x • P₁ + y • P₂) (Matrix.fromCols (x • 1) (y • 1))

/-- `R°(t, x, y) = (−(x I  y I) | t + x B₁ + y B₂)`. -/
def Rcirc {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t x y : K) : Matrix (Fin k) ((Fin k ⊕ Fin k) ⊕ Fin k) K :=
  Matrix.fromCols (-Matrix.fromCols (x • (1 : Matrix (Fin k) (Fin k) K)) (y • 1)) (t • 1 + x • B₁ + y • B₂)

/-- `C(t, x, y) = (t + x P₁ + y P₂ | (x I; y I))`. -/
def Ccirc {k : ℕ} (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (t x y : K) :
    Matrix (Fin k ⊕ Fin k) ((Fin k ⊕ Fin k) ⊕ Fin k) K :=
  Matrix.fromCols (t • 1 + x • P₁ + y • P₂) (Matrix.fromRows (x • 1) (y • 1))

/-- `D(t, x, y) = (−(x I; y I); t + x B₁ + y B₂)`. -/
def Dcirc {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t x y : K) : Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) (Fin k) K :=
  Matrix.fromRows (-Matrix.fromRows (x • (1 : Matrix (Fin k) (Fin k) K)) (y • 1)) (t • 1 + x • B₁ + y • B₂)

/-- The primed coordinates `g (t, x, y)`. -/
def pc (g : Matrix (Fin 3) (Fin 3) K) (t x y : K) : Fin 3 → K := g *ᵥ ![t, x, y]

/-! ### Polynomial versions -/

/-- The linear form `∑_j g_{ij} X_j`. -/
noncomputable def lf (g : Matrix (Fin 3) (Fin 3) K) (i : Fin 3) : MvPolynomial (Fin 3) K :=
  ∑ j, MvPolynomial.C (g i j) * MvPolynomial.X j

/-- `C` over `K[t, x, y]` in the coordinates `lf g`. -/
noncomputable def CP {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) :
    Matrix (Fin k ⊕ Fin k) ((Fin k ⊕ Fin k) ⊕ Fin k) (MvPolynomial (Fin 3) K) :=
  Matrix.fromCols (lf g 0 • 1 + lf g 1 • P₁.map MvPolynomial.C + lf g 2 • P₂.map MvPolynomial.C)
    (Matrix.fromRows (lf g 1 • 1) (lf g 2 • 1))

/-- `D` over `K[t, x, y]` in the coordinates `lf g`. -/
noncomputable def DP {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (B₁ B₂ : Matrix (Fin k) (Fin k) K) :
    Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) (Fin k) (MvPolynomial (Fin 3) K) :=
  Matrix.fromRows (-Matrix.fromRows (lf g 1 • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) K))) (lf g 2 • 1))
    (lf g 0 • 1 + lf g 1 • B₁.map MvPolynomial.C + lf g 2 • B₂.map MvPolynomial.C)

/-! ### The sub-lemmas of Proposition 3.1 -/

/-- **Claim A** of the proof of Proposition 3.1: over `K[t, x, y]`, a homogeneous vector of degree `d + 1` killed
by `C` is `D w` for a homogeneous `w` of degree `d`. -/
def stmt_claimA : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (g : Matrix (Fin 3) (Fin 3) K), IsUnit g.det →
    ∀ (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (B₁ B₂ : Matrix (Fin k) (Fin k) K),
      CP g P₁ P₂ * DP g B₁ B₂ = 0 →
      ∀ (d : ℕ) (z : (Fin k ⊕ Fin k) ⊕ Fin k → MvPolynomial (Fin 3) K),
        (∀ i, (z i).IsHomogeneous (d + 1)) → CP g P₁ P₂ *ᵥ z = 0 →
        ∃ w : Fin k → MvPolynomial (Fin 3) K, (∀ i, (w i).IsHomogeneous d) ∧ z = DP g B₁ B₂ *ᵥ w

/-- **Claim B** of the proof of Proposition 3.1: `D` has full column rank at every nonzero point. -/
def stmt_claimB : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t x y : K),
    (t ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) → Function.Injective (Dcirc B₁ B₂ t x y).mulVec

/-- **Row vectors**: a linear `W(x, y) = x W₁ + y W₂` killing `ker (x I  y I) = {(y u; −x u)}` is
`C₂ (x I  y I)`. -/
def stmt_rowvec : Prop :=
  ∀ (K : Type) [Field K] (k k' : ℕ) (W₁ W₂ : Matrix (Fin k') (Fin k ⊕ Fin k) K),
    (∀ (x y : K) (u : Fin k → K), (x • W₁ + y • W₂) *ᵥ Sum.elim (y • u) (-(x • u)) = 0) →
    ∃ C₂ : Matrix (Fin k') (Fin k) K, W₁ = C₂ * Matrix.fromCols (1 : Matrix (Fin k) (Fin k) K) 0 ∧
      W₂ = C₂ * Matrix.fromCols (0 : Matrix (Fin k) (Fin k) K) 1

/-- **The kernel step**: if `P̂(x, y) Q° = D W̃(x, y)` with `P̂ = x Z₁ + y Z₂` and `W̃ = x W₁ + y W₂` free of
`t`, then `W̃ = C₂ (x I  y I)`. -/
def stmt_kernel : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (k k' : ℕ) (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K)
    (B₁ B₂ : Matrix (Fin k) (Fin k) K), (∀ t x y : K, Rcirc B₁ B₂ t x y * Qcirc P₁ P₂ t x y = 0) →
    ∀ g : Matrix (Fin 3) (Fin 3) K, IsUnit g.det →
    ∀ (Pc₁ Pc₂ : Matrix (Fin k' ⊕ Fin k') (Fin k' ⊕ Fin k') K) (Bd₁ Bd₂ : Matrix (Fin k') (Fin k') K),
      (∀ t x y : K, Ccirc Pc₁ Pc₂ t x y * Dcirc Bd₁ Bd₂ t x y = 0) →
    ∀ (Z₁ Z₂ : Matrix ((Fin k' ⊕ Fin k') ⊕ Fin k') ((Fin k ⊕ Fin k) ⊕ Fin k) K)
      (W₁ W₂ : Matrix (Fin k') (Fin k ⊕ Fin k) K),
      (∀ t x y : K, (x • Z₁ + y • Z₂) * Qcirc P₁ P₂ t x y =
        Dcirc Bd₁ Bd₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * (x • W₁ + y • W₂)) →
      ∃ C₂ : Matrix (Fin k') (Fin k) K, W₁ = C₂ * Matrix.fromCols (1 : Matrix (Fin k) (Fin k) K) 0 ∧
        W₂ = C₂ * Matrix.fromCols (0 : Matrix (Fin k) (Fin k) K) 1

/-- **The decomposition**: if `C P Q° = 0` identically for a linear `P = t Z₀ + x Z₁ + y Z₂`, then
`P = D W₁ + A₁ R°` with constant `W₁`, `A₁`. -/
def stmt_decomp : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (k k' : ℕ) (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K)
    (B₁ B₂ : Matrix (Fin k) (Fin k) K), (∀ t x y : K, Rcirc B₁ B₂ t x y * Qcirc P₁ P₂ t x y = 0) →
    ∀ g : Matrix (Fin 3) (Fin 3) K, IsUnit g.det →
    ∀ (Pc₁ Pc₂ : Matrix (Fin k' ⊕ Fin k') (Fin k' ⊕ Fin k') K) (Bd₁ Bd₂ : Matrix (Fin k') (Fin k') K),
      (∀ t x y : K, Ccirc Pc₁ Pc₂ t x y * Dcirc Bd₁ Bd₂ t x y = 0) →
    ∀ Z₀ Z₁ Z₂ : Matrix ((Fin k' ⊕ Fin k') ⊕ Fin k') ((Fin k ⊕ Fin k) ⊕ Fin k) K,
      (∀ t x y : K, Ccirc Pc₁ Pc₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * (t • Z₀ + x • Z₁ + y • Z₂) *
        Qcirc P₁ P₂ t x y = 0) →
      ∃ (W₁ : Matrix (Fin k') ((Fin k ⊕ Fin k) ⊕ Fin k) K) (A₁ : Matrix ((Fin k' ⊕ Fin k') ⊕ Fin k') (Fin k) K),
        ∀ t x y : K, t • Z₀ + x • Z₁ + y • Z₂ =
          Dcirc Bd₁ Bd₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * W₁ + A₁ * Rcirc B₁ B₂ t x y

/-! ### The explicit stage -/

/-- **The explicit terminal data** of a Krylov stage on a pair space `W` when `ε ≡ 1`, `z₀ = 0` and `k_t = r₁ = k`:
a basis `(w₀, w₁, w₂)` of `W`, a basis `Fr` of `V` and `s = 2k` columns `Fx` in `U` (both with left inverses) with
`Q(t w₀ + x w₁ + y w₂) Fx = Fr Q°(t, x, y)`, and an invertible `Wr` with
`Wr R(t w₀ + x w₁ + y w₂) Fr = (R°(t, x, y); 0)` (rows split by `eW`). -/
def StageExplicit {ρ β γ : ℕ} (W : Submodule K (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K)) (k : ℕ)
    (U : Submodule K (Fin β → K)) (V : Submodule K (Fin ρ → K)) : Prop :=
  ∃ (w₀ w₁ w₂ : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K) (Fx : Matrix (Fin β) (Fin k ⊕ Fin k) K)
    (Fr : Matrix (Fin ρ) ((Fin k ⊕ Fin k) ⊕ Fin k) K) (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K)
    (B₁ B₂ : Matrix (Fin k) (Fin k) K) (γ' : ℕ) (eW : Fin γ ≃ Fin k ⊕ Fin γ') (Wr : Matrix (Fin γ) (Fin γ) K),
    w₀ ∈ W ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ LinearIndependent K ![w₀, w₁, w₂] ∧
    (∀ w ∈ W, ∃ t x y : K, w = t • w₀ + x • w₁ + y • w₂) ∧
    LinearMap.range Fr.mulVecLin = V ∧ (∃ Fl : Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) (Fin ρ) K, Fl * Fr = 1) ∧
    (∀ v, Fx *ᵥ v ∈ U) ∧ (∃ Gl : Matrix (Fin k ⊕ Fin k) (Fin β) K, Gl * Fx = 1) ∧ IsUnit Wr.det ∧
    (∀ t x y : K, (t • w₀ + x • w₁ + y • w₂).1 * Fx = Fr * Qcirc P₁ P₂ t x y) ∧
    (∀ t x y : K, (Wr * (t • w₀ + x • w₁ + y • w₂).2 * Fr).reindex eW (Equiv.refl _) =
      Matrix.fromRows (Rcirc B₁ B₂ t x y) 0)

/-- **The explicit Krylov stage**: `stmt_stage` with the block counts (h) and, when `z₀ = 0`, `ε ≡ 1`, `r₁ ≥ 1` and
`k_t = r₁`, the explicit terminal data (i)–(k). -/
def stmt_stage_explicit : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ρ β γ : ℕ)
    (W : Submodule K (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K)),
    finrank K W ≤ 3 → (∀ w ∈ W, w.2 * w.1 = 0) →
    let rQ : ℕ := sSup ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1.rank) '' (W : Set _))
    ∃ (s r1 z0 rQQ m1 m1one : ℕ) (U : Submodule K (Fin β → K)) (V : Submodule K (Fin ρ → K)),
      -- (a)
      (∀ w ∈ W, ∀ u ∈ U, w.1 *ᵥ u ∈ V) ∧ finrank K V ≤ s + r1 ∧ β - finrank K U ≤ rQ - s ∧
      r1 + z0 ≤ s ∧ s ≤ rQ ∧
      -- (b)
      ncrkOver K ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1) '' (W : Set _)) ≤
        rQ + rQQ ∧ rQQ + r1 ≤ s ∧
      -- (c), (d)
      (∃ w ∈ W, s ≤ finrank K (U.map w.1.mulVecLin)) ∧ (∀ w ∈ W, finrank K (U.map w.1.mulVecLin) ≤ s) ∧
      -- (h) the block counts
      s = r1 + m1 + z0 ∧ m1one ≤ m1 ∧ (m1one = m1 → r1 = m1) ∧ rQQ ≤ m1one + z0 ∧
      -- (e)–(g) and (i)–(k)
      (let kt : ℕ := finrank K (Submodule.span K
          (⋃ w ∈ (W : Set (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K)),
            (V.map w.2.mulVecLin : Set (Fin γ → K))))
       kt ≤ r1 ∧ (∃ w ∈ W, kt ≤ finrank K (V.map w.2.mulVecLin)) ∧
       ncrkOver K ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1) '' (W : Set _)) +
          z0 + kt ≤ rQ + s ∧
       (∀ (d : ℕ) (E : Matrix (Fin ρ) (Fin d) K), LinearMap.range E.mulVecLin = V →
         3 * kt + s ≤ 2 * r1 + z0 + finrank K (Submodule.span K
           (⋃ w ∈ (W : Set (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K)),
             Set.range (w.2 * E)ᵀ.mulVecLin))) ∧
       (z0 = 0 → m1one = m1 → 1 ≤ r1 → kt = r1 → StageExplicit W r1 U V))

/-! ### Proposition 3.1 on `L` and the extended parameters -/

/-- **Proposition 3.1** in the case `ε ≡ 1`, `z₀ = 0`, `k_t = r₁` of both stages: with the explicit data of the
first stage on `W₁ = {(Q(B), R(B))}` (compression `(U, V)`, `r_{1Q} = k`) and of the second stage on
`W₂ = {(R₂bot(B)ᵀ, Q₂₁(B)ᵀ)}` (built from coordinates `D₁` of `(U, V)` and `DC` of `C = span ⋃ R(B) V`; compression
`(U₂, V₂)`, `r_{1R}' = k'`), `N ≤ r − s_Q − s_R' = r − 2k − 2k'`. -/
def stmt_prop31 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    finrank K L ≤ 4 → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    ∀ (k k' : ℕ) (U : Submodule K (Fin b → K)) (V : Submodule K (Fin r → K)) (D₁ : Residual.Coords r b U V)
      (DC : Stage1.AdaptedC (Stage1.Csp L V)) (U₂ : Submodule K (Fin DC.p' → K))
      (V₂ : Submodule K (Fin D₁.p' → K)),
      (∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) → StageExplicit (L.map (Params.pr1 K r c b)) k U V →
      (∀ w ∈ L.map (Params.pr2 D₁ DC), ∀ u ∈ U₂, w.1 *ᵥ u ∈ V₂) →
      StageExplicit (L.map (Params.pr2 D₁ DC)) k' U₂ V₂ → 1 ≤ k → 1 ≤ k' →
      (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r ≤ r - 2 * k - 2 * k'

/-- **The extended Krylov parameters**: `stmt_krylov_params` with E1–E5. -/
def stmt_krylov_params_ext : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    finrank K L ≤ 4 → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let N : ℤ := (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r
    (r : ℤ) < 2 * N →
    ∃ rQ rR dQ dR dcR rQQ rRR sQ sR r1Q r1R kQ kR rRp z0Q z0R m1Q m1oneQ m1R m1oneR : ℤ,
      KrylovIneqs N r rQ rR dQ dR dcR rQQ rRR sQ sR r1Q r1R kQ kR rRp z0Q z0R ∧
      (finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
        Set.range B.mulVecLin)) : ℤ) ≤ r + dcR ∧
      -- E1
      5 * N ≤ 3 * r + 3 * (rQ - rR) ∧ 5 * N ≤ 3 * r + 3 * (rR - rQ) ∧
      -- E2, E3
      2 * N ≤ 3 * (r - rR + kQ - sQ) ∧ 2 * N ≤ 3 * (r - rQ + kR - sR) ∧
      -- E4
      0 ≤ z0Q ∧ 0 ≤ z0R ∧ 0 ≤ m1oneQ ∧ 0 ≤ m1oneR ∧
      sQ = r1Q + m1Q + z0Q ∧ m1oneQ ≤ m1Q ∧ (m1oneQ = m1Q → r1Q = m1Q) ∧ rQQ ≤ m1oneQ + z0Q ∧
      sR = r1R + m1R + z0R ∧ m1oneR ≤ m1R ∧ (m1oneR = m1R → r1R = m1R) ∧ rRR ≤ m1oneR + z0R ∧
      -- E5
      (z0Q = 0 → m1oneQ = m1Q → kQ = r1Q → 1 ≤ r1Q → z0R = 0 → m1oneR = m1R → kR = r1R → 1 ≤ r1R →
        N ≤ r - sQ - sR)

/-- **Theorem 1.1(2) at `r = 12`**: `M_{F,4}(12) = 18`. -/
def stmt_thm_alpha4_exact_12 : Prop :=
  ∀ (F : Type) [Field F], MFm F 4 12 = 18

end Syz
end KDV
