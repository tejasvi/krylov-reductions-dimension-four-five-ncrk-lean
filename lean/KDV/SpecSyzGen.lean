import KDV.SpecSyz
import KDV.KrylovX

/-!
# Interface for Proposition 3.1 (the bilinear syzygy lemma) in general form

A Krylov stage with `k_t = r₁` has, in suitable bases, the terminal blocks below, for arbitrary right-singular blocks
`L_{ε_i}` (`ε_i ≥ 1`, `i < m`) and `z₀` zero columns. The column index of `X` is `XI ε z₀ = (Σ i, Fin (ε_i + 1)) ⊕
Fin z₀` (`s = Σ (ε_i + 1) + z₀ = r₁ + m + z₀` columns), the row index of the blocks is `YI ε = Σ i, Fin ε_i`
(`r₁ = Σ ε_i` rows), and `L(x, y) = x Lx + y Ly` with `Lx = LpadX ε z₀`, `Ly = LpadY ε z₀` the parts of
`(⊕ L_{ε_i} | 0)`:

* stage 1, coordinates `(t, x, y)`: `Q°(t, x, y) = (t + x P₁ + y P₂; L(x, y))` (`QcircG`) and
  `R°(t, x, y) = (−L(x, y) | t + x B₁ + y B₂)` (`RcircG`), `R° Q° = 0`;
* stage 2, coordinates `(t', x', y') = g (t, x, y)`: `C = (t' + x' P₁' + y' P₂' | L'(x', y')ᵀ)` (`CcircG`) and
  `D = (−L'(x', y')ᵀ; t' + x' B₁' + y' B₂')` (`DcircG`), `C D = 0`.

`CPG`, `DPG` are the polynomial versions over `K[t, x, y] = MvPolynomial (Fin 3) K` in the coordinates `Syz.lf g`.

* `stmt_claimA_gen` (Claim A), `stmt_claimB_gen` (Claim B), `stmt_rowvec_gen` (row vectors killing
  `ker L(x, y)`), `stmt_kernel_gen` (the kernel step), `stmt_decomp_gen` (the decomposition `P = D W₁ + A₁ R°`);
* `StageExplicitGen`, `stmt_stage_explicit_gen`: the stage interface with the block counts and, when `k_t = r₁`, the
  explicit terminal data;
* `stmt_prop31_gen`: Proposition 3.1 on `L`, `N ≤ r − s_Q − s_R'`;
* `stmt_krylov_params_ext_gen`: the extended Krylov parameters with E5 for `k_Q = r_{1Q}`, `k_R' = r_{1R}'`.
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- The column index `(Σ i, Fin (ε_i + 1)) ⊕ Fin z₀` of `(⊕ L_{ε_i} | 0)`. -/
abbrev XI {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) : Type := (Σ i, Fin (ε i + 1)) ⊕ Fin z0

/-- The row index `Σ i, Fin ε_i` of `⊕ L_{ε_i}`. -/
abbrev YI {m : ℕ} (ε : Fin m → ℕ) : Type := Σ i, Fin (ε i)

/-! ### The explicit terminal blocks -/

/-- `Q°(t, x, y) = (t + x P₁ + y P₂; x Lx + y Ly)`. -/
def QcircG {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (t x y : K) :
    Matrix (XI ε z0 ⊕ YI ε) (XI ε z0) K :=
  Matrix.fromRows (t • 1 + x • P₁ + y • P₂) (x • Krylov.LpadX ε z0 + y • Krylov.LpadY ε z0)

/-- `R°(t, x, y) = (−(x Lx + y Ly) | t + x B₁ + y B₂)`. -/
def RcircG {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (B₁ B₂ : Matrix (YI ε) (YI ε) K) (t x y : K) :
    Matrix (YI ε) (XI ε z0 ⊕ YI ε) K :=
  Matrix.fromCols (-(x • Krylov.LpadX ε z0 + y • Krylov.LpadY ε z0)) (t • 1 + x • B₁ + y • B₂)

/-- `C(t, x, y) = (t + x P₁ + y P₂ | x Lxᵀ + y Lyᵀ)`. -/
def CcircG {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (t x y : K) :
    Matrix (XI ε z0) (XI ε z0 ⊕ YI ε) K :=
  Matrix.fromCols (t • 1 + x • P₁ + y • P₂) (x • (Krylov.LpadX ε z0)ᵀ + y • (Krylov.LpadY ε z0)ᵀ)

/-- `D(t, x, y) = (−(x Lxᵀ + y Lyᵀ); t + x B₁ + y B₂)`. -/
def DcircG {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (B₁ B₂ : Matrix (YI ε) (YI ε) K) (t x y : K) :
    Matrix (XI ε z0 ⊕ YI ε) (YI ε) K :=
  Matrix.fromRows (-(x • (Krylov.LpadX ε z0)ᵀ + y • (Krylov.LpadY ε z0)ᵀ)) (t • 1 + x • B₁ + y • B₂)

/-! ### Polynomial versions -/

/-- `C` over `K[t, x, y]` in the coordinates `Syz.lf g`. -/
noncomputable def CPG {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (ε : Fin m → ℕ) (z0 : ℕ)
    (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) : Matrix (XI ε z0) (XI ε z0 ⊕ YI ε) (MvPolynomial (Fin 3) K) :=
  Matrix.fromCols (Syz.lf g 0 • 1 + Syz.lf g 1 • P₁.map MvPolynomial.C + Syz.lf g 2 • P₂.map MvPolynomial.C)
    (Syz.lf g 1 • (Krylov.LpadX (K := K) ε z0)ᵀ.map MvPolynomial.C +
      Syz.lf g 2 • (Krylov.LpadY (K := K) ε z0)ᵀ.map MvPolynomial.C)

/-- `D` over `K[t, x, y]` in the coordinates `Syz.lf g`. -/
noncomputable def DPG {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (ε : Fin m → ℕ) (z0 : ℕ)
    (B₁ B₂ : Matrix (YI ε) (YI ε) K) : Matrix (XI ε z0 ⊕ YI ε) (YI ε) (MvPolynomial (Fin 3) K) :=
  Matrix.fromRows
    (-(Syz.lf g 1 • (Krylov.LpadX (K := K) ε z0)ᵀ.map MvPolynomial.C +
      Syz.lf g 2 • (Krylov.LpadY (K := K) ε z0)ᵀ.map MvPolynomial.C))
    (Syz.lf g 0 • 1 + Syz.lf g 1 • B₁.map MvPolynomial.C + Syz.lf g 2 • B₂.map MvPolynomial.C)

/-! ### The sub-lemmas of Proposition 3.1 -/

/-- **Claim A** of the proof of Proposition 3.1: over `K[t, x, y]`, a homogeneous vector of degree `d + 1` killed
by `C` is `D w` for a homogeneous `w` of degree `d`. -/
def stmt_claimA_gen : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ) (ε : Fin m → ℕ) (z0 : ℕ), (∀ i, 1 ≤ ε i) →
    ∀ g : Matrix (Fin 3) (Fin 3) K, IsUnit g.det →
    ∀ (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (B₁ B₂ : Matrix (YI ε) (YI ε) K),
      CPG g ε z0 P₁ P₂ * DPG g ε z0 B₁ B₂ = 0 →
      ∀ (d : ℕ) (z : XI ε z0 ⊕ YI ε → MvPolynomial (Fin 3) K),
        (∀ i, (z i).IsHomogeneous (d + 1)) → CPG g ε z0 P₁ P₂ *ᵥ z = 0 →
        ∃ w : YI ε → MvPolynomial (Fin 3) K, (∀ i, (w i).IsHomogeneous d) ∧ z = DPG g ε z0 B₁ B₂ *ᵥ w

/-- **Claim B** of the proof of Proposition 3.1: `D` has full column rank at every nonzero point. -/
def stmt_claimB_gen : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ) (ε : Fin m → ℕ) (z0 : ℕ), (∀ i, 1 ≤ ε i) →
    ∀ (B₁ B₂ : Matrix (YI ε) (YI ε) K) (t x y : K),
      (t ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) → Function.Injective (DcircG ε z0 B₁ B₂ t x y).mulVec

/-- **Row vectors**: a linear `W(x, y) = x W₁ + y W₂` killing `ker L(x, y)` at every point is `C₂ L(x, y)`. -/
def stmt_rowvec_gen : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (m : ℕ) (ε : Fin m → ℕ) (z0 : ℕ), (∀ i, 1 ≤ ε i) →
    ∀ (ι : Type) [Fintype ι] (W₁ W₂ : Matrix ι (XI ε z0) K),
      (∀ (x y : K) (v : XI ε z0 → K), (x • Krylov.LpadX ε z0 + y • Krylov.LpadY ε z0) *ᵥ v = 0 →
        (x • W₁ + y • W₂) *ᵥ v = 0) →
      ∃ C₂ : Matrix ι (YI ε) K, W₁ = C₂ * Krylov.LpadX ε z0 ∧ W₂ = C₂ * Krylov.LpadY ε z0

/-- **The kernel step**: if `P̂(x, y) Q° = D W̃(x, y)` with `P̂ = x Z₁ + y Z₂` and `W̃ = x W₁ + y W₂` free of
`t`, then `W̃ = C₂ L(x, y)`. -/
def stmt_kernel_gen : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (m : ℕ) (ε : Fin m → ℕ) (z0 m' : ℕ) (ε' : Fin m' → ℕ) (z0' : ℕ),
    (∀ i, 1 ≤ ε i) → (∀ i, 1 ≤ ε' i) →
    ∀ (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (B₁ B₂ : Matrix (YI ε) (YI ε) K),
      (∀ t x y : K, RcircG ε z0 B₁ B₂ t x y * QcircG ε z0 P₁ P₂ t x y = 0) →
    ∀ g : Matrix (Fin 3) (Fin 3) K, IsUnit g.det →
    ∀ (Pc₁ Pc₂ : Matrix (XI ε' z0') (XI ε' z0') K) (Bd₁ Bd₂ : Matrix (YI ε') (YI ε') K),
      (∀ t x y : K, CcircG ε' z0' Pc₁ Pc₂ t x y * DcircG ε' z0' Bd₁ Bd₂ t x y = 0) →
    ∀ (Z₁ Z₂ : Matrix (XI ε' z0' ⊕ YI ε') (XI ε z0 ⊕ YI ε) K) (W₁ W₂ : Matrix (YI ε') (XI ε z0) K),
      (∀ t x y : K, (x • Z₁ + y • Z₂) * QcircG ε z0 P₁ P₂ t x y =
        DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * (x • W₁ + y • W₂)) →
      ∃ C₂ : Matrix (YI ε') (YI ε) K, W₁ = C₂ * Krylov.LpadX ε z0 ∧ W₂ = C₂ * Krylov.LpadY ε z0

/-- **The decomposition**: if `C P Q° = 0` identically for a linear `P = t Z₀ + x Z₁ + y Z₂`, then
`P = D W₁ + A₁ R°` with constant `W₁`, `A₁`. -/
def stmt_decomp_gen : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (m : ℕ) (ε : Fin m → ℕ) (z0 m' : ℕ) (ε' : Fin m' → ℕ) (z0' : ℕ),
    (∀ i, 1 ≤ ε i) → (∀ i, 1 ≤ ε' i) →
    ∀ (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (B₁ B₂ : Matrix (YI ε) (YI ε) K),
      (∀ t x y : K, RcircG ε z0 B₁ B₂ t x y * QcircG ε z0 P₁ P₂ t x y = 0) →
    ∀ g : Matrix (Fin 3) (Fin 3) K, IsUnit g.det →
    ∀ (Pc₁ Pc₂ : Matrix (XI ε' z0') (XI ε' z0') K) (Bd₁ Bd₂ : Matrix (YI ε') (YI ε') K),
      (∀ t x y : K, CcircG ε' z0' Pc₁ Pc₂ t x y * DcircG ε' z0' Bd₁ Bd₂ t x y = 0) →
    ∀ Z₀ Z₁ Z₂ : Matrix (XI ε' z0' ⊕ YI ε') (XI ε z0 ⊕ YI ε) K,
      (∀ t x y : K, CcircG ε' z0' Pc₁ Pc₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) *
        (t • Z₀ + x • Z₁ + y • Z₂) * QcircG ε z0 P₁ P₂ t x y = 0) →
      ∃ (W₁ : Matrix (YI ε') (XI ε z0 ⊕ YI ε) K) (A₁ : Matrix (XI ε' z0' ⊕ YI ε') (YI ε) K),
        ∀ t x y : K, t • Z₀ + x • Z₁ + y • Z₂ =
          DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * W₁ +
            A₁ * RcircG ε z0 B₁ B₂ t x y

/-! ### The explicit stage -/

/-- **The explicit terminal data** of a Krylov stage on a pair space `W` with blocks `L_{ε_i}` (`ε_i ≥ 1`), `z₀`
zero columns and `k_t = r₁`: elements `w₀, w₁, w₂` spanning `W`, a basis `Fr` of `V` and `s` columns `Fx` in `U`
(both with left inverses) with `Q(t w₀ + x w₁ + y w₂) Fx = Fr Q°(t, x, y)`, and an invertible `Wr` with
`Wr R(t w₀ + x w₁ + y w₂) Fr = (R°(t, x, y); 0)` (rows split by `eW`). -/
def StageExplicitGen {ρ β γ : ℕ} (W : Submodule K (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K))
    {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (U : Submodule K (Fin β → K)) (V : Submodule K (Fin ρ → K)) : Prop :=
  (∀ i, 1 ≤ ε i) ∧
  ∃ (w₀ w₁ w₂ : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K) (Fx : Matrix (Fin β) (XI ε z0) K)
    (Fr : Matrix (Fin ρ) (XI ε z0 ⊕ YI ε) K) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K)
    (B₁ B₂ : Matrix (YI ε) (YI ε) K) (γ' : ℕ) (eW : Fin γ ≃ YI ε ⊕ Fin γ') (Wr : Matrix (Fin γ) (Fin γ) K),
    w₀ ∈ W ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ (∀ w ∈ W, ∃ t x y : K, w = t • w₀ + x • w₁ + y • w₂) ∧
    LinearMap.range Fr.mulVecLin = V ∧ (∃ Fl : Matrix (XI ε z0 ⊕ YI ε) (Fin ρ) K, Fl * Fr = 1) ∧
    (∀ v, Fx *ᵥ v ∈ U) ∧ (∃ Gl : Matrix (XI ε z0) (Fin β) K, Gl * Fx = 1) ∧ IsUnit Wr.det ∧
    (∀ t x y : K, (t • w₀ + x • w₁ + y • w₂).1 * Fx = Fr * QcircG ε z0 P₁ P₂ t x y) ∧
    (∀ t x y : K, (Wr * (t • w₀ + x • w₁ + y • w₂).2 * Fr).reindex eW (Equiv.refl _) =
      Matrix.fromRows (RcircG ε z0 B₁ B₂ t x y) 0)

/-- **The explicit Krylov stage**: `stmt_stage` with the block counts (h) and, when `k_t = r₁`, the explicit
terminal data with `s = Σ (ε_i + 1) + z₀` and `r₁ = Σ ε_i`. -/
def stmt_stage_explicit_gen : Prop :=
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
      -- (e)–(g) and the explicit data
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
       (kt = r1 → ∃ (m : ℕ) (ε : Fin m → ℕ), s = Fintype.card (XI ε z0) ∧ r1 = Fintype.card (YI ε) ∧
         StageExplicitGen W ε z0 U V))

/-! ### Proposition 3.1 on `L` and the extended parameters -/

/-- **Proposition 3.1**: if `r < 2N`, then with the explicit data (`k_t = r₁`) of the first stage on
`W₁ = {(Q(B), R(B))}` (compression `(U, V)`) and of the second stage on `W₂ = {(R₂bot(B)ᵀ, Q₂₁(B)ᵀ)}` (built from
coordinates `D₁` of `(U, V)` and `DC` of `C = span ⋃ R(B) V`; compression `(U₂, V₂)`),
`N ≤ r − s_Q − s_R'` with `s = Σ (ε_i + 1) + z₀` for each stage. -/
def stmt_prop31_gen : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    finrank K L ≤ 4 → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let N : ℤ := (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r
    (r : ℤ) < 2 * N →
    ∀ (m : ℕ) (ε : Fin m → ℕ) (z0 m' : ℕ) (ε' : Fin m' → ℕ) (z0' : ℕ) (U : Submodule K (Fin b → K))
      (V : Submodule K (Fin r → K)) (D₁ : Residual.Coords r b U V) (DC : Stage1.AdaptedC (Stage1.Csp L V))
      (U₂ : Submodule K (Fin DC.p' → K)) (V₂ : Submodule K (Fin D₁.p' → K)),
      (∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) → StageExplicitGen (L.map (Params.pr1 K r c b)) ε z0 U V →
      (∀ w ∈ L.map (Params.pr2 D₁ DC), ∀ u ∈ U₂, w.1 *ᵥ u ∈ V₂) →
      StageExplicitGen (L.map (Params.pr2 D₁ DC)) ε' z0' U₂ V₂ →
      N ≤ r - Fintype.card (XI ε z0) - Fintype.card (XI ε' z0')

/-- **The extended Krylov parameters**: `Syz.stmt_krylov_params_ext` with E5 for `k_Q = r_{1Q}` and
`k_R' = r_{1R}'` (general blocks and zero columns). -/
def stmt_krylov_params_ext_gen : Prop :=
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
      (kQ = r1Q → kR = r1R → N ≤ r - sQ - sR)

end SyzGen
end KDV
