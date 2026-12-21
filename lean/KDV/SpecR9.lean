import KDV.Prop31L
import KDV.SyzDecomp

/-!
# Interface for Theorem 1.1(2) at `r = 9` (`M_{F,4}(9) = 13`)

Let `L ⊆ Mat_{(9+c)×(9+b)}(K)` (`K` algebraically closed) be normalized (`A = diag(I₉, 0) ∈ L`, `dim L ≤ 4`, all
ranks `≤ 9`) with `ncrk(L) ≥ 14`. The Krylov inequalities force both stages to have one block `L₁`, no zero columns
and `k = r₁ = 1` (`s_Q = s_R' = 2`); the explicit data of both stages (`Syz.StageExplicit … 1 …`) then put `L`, after
invertible row and column operations, into the frame below (proof of Theorem 1.1(2) at `r = 9`). Coordinates:

* the first `9` rows and columns split as `S₁ ⊕ (B₂ ⊕ B₃)` (`RB`): `S₁ = V` (the first-stage compression, basis
  `F_r`), `B₃ = V₂` (the second-stage compression inside `S₂`), `B₂` a complement (the paper's `S_{2a}`); `S₁` and
  `B₃` are indexed by `S3 = (Fin 1 ⊕ Fin 1) ⊕ Fin 1`, the row index of `Q°` and the column index of `R°`;
* the `R`-rows split as `R1 ⊕ (R2 ⊕ rest)` (`RR`): `R1` is the row of `R_{1,top}` (`= R°` on `S₁`), `R2` the row of
  `R_{2a,bot,1}` (`(0 | r_top | u)`), the rest are rows of `R_{2b,bot}` (supported on `B₃`);
* the `Q`-columns split as `col4 ⊕ (col5 ⊕ rest)` (`QC`): `col4` is `Q_{2b,1L}` (`= D` on `B₃`), `col5` is
  `Q_{2a,1R}` (`(q_{S₁,5}; v₅; 0)`), the rest span the compression `U` (supported on `S₁`).

Entries linear in the first-stage coordinates `(t, x, y)` are written `Syz.SEP.lin3 M t x y = t M₀ + x M₁ + y M₂`;
the second-stage blocks are evaluated at `(t', x', y') = g (t, x, y)` (`Syz.pc`).

* `R9Data`, `R9Data.Rel`: the algebraic data (`r_top`, `v₅`, `P̃_{B₂,S₁}`, `P̃_{B₃,B₂}` and the stage blocks) and
  their relations (from `R Q = 0` and `R P Q = 0`).
* `IsR9Shape`, `R9Frame`: the frame of `L`.
* `BranchCert`: the five branches of the case analysis on `r_top`, `v₅`, each with the constants that clear one block,
  after a change of basis `G` of `B₂`.
* `stmt_r9_branch` (the case analysis), `stmt_r9_frame` (the frame exists), `stmt_r9_comp` (every branch gives a
  compression of size `13`), `stmt_r9_struct` (`ncrk(L) ≤ 13` from the explicit data of both stages).
-/

namespace KDV
namespace R9

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- The row index of `Q°` and the column index of `R°` for one block `L₁`: `(x-column ⊕ y-column) ⊕ L-row`. -/
abbrev S3 : Type := (Fin 1 ⊕ Fin 1) ⊕ Fin 1

/-- The first `9` coordinates `S₁ ⊕ (B₂ ⊕ B₃)`. -/
abbrev RB : Type := S3 ⊕ (Fin 3 ⊕ S3)

/-- The `R`-rows `R1 ⊕ (R2 ⊕ rest)`. -/
abbrev RR (c₂ : ℕ) : Type := Fin 1 ⊕ (Fin 1 ⊕ Fin c₂)

/-- The `Q`-columns `col4 ⊕ (col5 ⊕ rest)`. -/
abbrev QC (b₂ : ℕ) : Type := Fin 1 ⊕ (Fin 1 ⊕ Fin b₂)

/-! ### The algebraic data -/

/-- **The algebraic data of the frame.** The first stage has `Q° = Syz.Qcirc P₁ P₂` and `R° = Syz.Rcirc B₁ B₂`; the
second stage, in the coordinates `g (t, x, y)`, has `C = Syz.Ccirc Pc₁ Pc₂` (the rows of `R_{2b,bot,2}` on `B₃`) and
`D = Syz.Dcirc Bd₁ Bd₂` (the column `Q_{2b,1L}` on `B₃`). The linear blocks (coefficients of `t, x, y`) are
`r_top` (`rt`, row `R2` on `B₂`), `v₅` (`v5`, column `col5` on `B₂`), `P̃_{B₂,S₁}` (`P21`) and `P̃_{B₃,B₂}`
(`P32`). -/
structure R9Data (K : Type) [Field K] where
  P₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K
  P₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K
  B₁ : Matrix (Fin 1) (Fin 1) K
  B₂ : Matrix (Fin 1) (Fin 1) K
  g : Matrix (Fin 3) (Fin 3) K
  Pc₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K
  Pc₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K
  Bd₁ : Matrix (Fin 1) (Fin 1) K
  Bd₂ : Matrix (Fin 1) (Fin 1) K
  rt : Fin 3 → Matrix (Fin 1) (Fin 3) K
  v5 : Fin 3 → Matrix (Fin 3) (Fin 1) K
  P21 : Fin 3 → Matrix (Fin 3) S3 K
  P32 : Fin 3 → Matrix S3 (Fin 3) K

namespace R9Data

variable (d : R9Data K)

/-- `R°(t, x, y)`, the row `R1` on `S₁`. -/
def Ro (t x y : K) : Matrix (Fin 1) S3 K := Syz.Rcirc d.B₁ d.B₂ t x y

/-- `Q°(t, x, y)`, the first two columns of `Q₁₂` on `S₁`. -/
def Qo (t x y : K) : Matrix S3 (Fin 1 ⊕ Fin 1) K := Syz.Qcirc d.P₁ d.P₂ t x y

/-- `C(g (t, x, y))`, two rows of `R_{2b,bot,2}` on `B₃`. -/
def Cp (t x y : K) : Matrix (Fin 1 ⊕ Fin 1) S3 K :=
  Syz.Ccirc d.Pc₁ d.Pc₂ (Syz.pc d.g t x y 0) (Syz.pc d.g t x y 1) (Syz.pc d.g t x y 2)

/-- `D(g (t, x, y))`, the column `col4` on `B₃`. -/
def Dp (t x y : K) : Matrix S3 (Fin 1) K :=
  Syz.Dcirc d.Bd₁ d.Bd₂ (Syz.pc d.g t x y 0) (Syz.pc d.g t x y 1) (Syz.pc d.g t x y 2)

/-- **The relations of the algebraic data**: `R° Q° = 0` and `C D = 0` (from `R Q = 0` on both stages), `g`
invertible, `r_top ≠ 0` and `v₅ ≠ 0` (from `ncrk(L) ≥ 14`), and, from `R Q = 0` and
`R P Q = 0` with `P̃_{B₃,S₁} = 0`: `r_top v₅ = 0` (row `R2`, column `col5`), `r_top P̃_{B₂,S₁} Q° = 0` (row `R2`,
the first two columns of `Q₁₂`) and `C P̃_{B₃,B₂} v₅ = 0` (the rows `C`, column `col5`). -/
structure Rel : Prop where
  hRQ : ∀ t x y : K, Syz.Rcirc d.B₁ d.B₂ t x y * Syz.Qcirc d.P₁ d.P₂ t x y = 0
  hg : IsUnit d.g.det
  hCD : ∀ t x y : K, Syz.Ccirc d.Pc₁ d.Pc₂ t x y * Syz.Dcirc d.Bd₁ d.Bd₂ t x y = 0
  rt_ne : d.rt ≠ 0
  v5_ne : d.v5 ≠ 0
  rel_rv : ∀ t x y : K, Syz.SEP.lin3 d.rt t x y * Syz.SEP.lin3 d.v5 t x y = 0
  rel_rPQ : ∀ t x y : K, Syz.SEP.lin3 d.rt t x y * Syz.SEP.lin3 d.P21 t x y * d.Qo t x y = 0
  rel_CPv : ∀ t x y : K, d.Cp t x y * Syz.SEP.lin3 d.P32 t x y * Syz.SEP.lin3 d.v5 t x y = 0

end R9Data

/-! ### The branches -/

/-- **The branches of the case analysis**. Each branch comes with a change of basis `G` of `B₂`
(`G * Gi = 1`; it replaces `r_top, v₅, P̃_{B₂,S₁}, P̃_{B₃,B₂}` by `r_top Gi, G v₅, G P̃_{B₂,S₁}, P̃_{B₃,B₂} Gi`) and
constants clearing one block, which gives a compression of size `13`:

* `cover67Lin` (`dim span v₅ = 2`, `r_top = (r₄, 0, 0)`) and `cover67Rank1` (`dim span v₅ = dim span r_top = 1`):
  `(G v₅)₀ = 0` and row `0` of `G P̃_{B₂,S₁}` is `a R°` (cleared by row `R1`; rows `S₁ ⊔ {B₂ 1, B₂ 2} ⊔ R1`,
  columns `B₂ ⊔ B₃ ⊔ col4`);
* `cover85` (`dim span v₅ = 2`, `r_top = (r₄, λx', λy')`, `λ ≠ 0`): columns `1, 2` of `P̃_{B₃,B₂} Gi` are
  `D b_j + c (r_top Gi)_j` (cleared by `col4` and row `R2`; rows `S₁ ⊔ B₂ ⊔ R1 ⊔ R2`, columns `B₃ ⊔ {B₂ 0} ⊔ col4`);
* `cover76` (`dim span r_top = 2`, `v₅ = (v₄, 0, 0)`): `(r_top Gi)₀ = 0` and column `0` of `P̃_{B₃,B₂} Gi` is
  `D b₀` (cleared by `col4`; rows `S₁ ⊔ B₂ ⊔ R1`, columns `B₃ ⊔ {B₂ 1, B₂ 2} ⊔ col4`);
* `cover58` (`dim span r_top = 2`, `v₅ = (v₄, −μy', μx')`, `μ ≠ 0`): rows `1, 2` of `G P̃_{B₂,S₁}` are
  `a_j R° − (G v₅)_j c` (cleared by row `R1` and `col5`; rows `S₁ ⊔ {B₂ 0} ⊔ R1`, columns
  `B₂ ⊔ B₃ ⊔ col4 ⊔ col5`). -/
inductive BranchCert (d : R9Data K) : Prop
  | cover67Lin (G Gi : Matrix (Fin 3) (Fin 3) K) (a : K) (hG : G * Gi = 1) (hGi : Gi * G = 1)
      (hv : ∀ t x y : K, (G * Syz.SEP.lin3 d.v5 t x y) 0 0 = 0)
      (hP : ∀ (t x y : K) (k : S3), (G * Syz.SEP.lin3 d.P21 t x y) 0 k = a * d.Ro t x y 0 k) : BranchCert d
  | cover85 (G Gi : Matrix (Fin 3) (Fin 3) K) (b : Fin 3 → K) (c : S3 → K) (hG : G * Gi = 1) (hGi : Gi * G = 1)
      (hP : ∀ (t x y : K) (i : S3) (j : Fin 3), j ≠ 0 →
        (Syz.SEP.lin3 d.P32 t x y * Gi) i j = d.Dp t x y i 0 * b j + c i * (Syz.SEP.lin3 d.rt t x y * Gi) 0 j) :
      BranchCert d
  | cover76 (G Gi : Matrix (Fin 3) (Fin 3) K) (b₀ : K) (hG : G * Gi = 1) (hGi : Gi * G = 1)
      (hr : ∀ t x y : K, (Syz.SEP.lin3 d.rt t x y * Gi) 0 0 = 0)
      (hP : ∀ (t x y : K) (i : S3), (Syz.SEP.lin3 d.P32 t x y * Gi) i 0 = d.Dp t x y i 0 * b₀) : BranchCert d
  | cover58 (G Gi : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → K) (c : S3 → K) (hG : G * Gi = 1) (hGi : Gi * G = 1)
      (hP : ∀ (t x y : K) (j : Fin 3) (k : S3), j ≠ 0 →
        (G * Syz.SEP.lin3 d.P21 t x y) j k = a j * d.Ro t x y 0 k - (G * Syz.SEP.lin3 d.v5 t x y) j 0 * c k) :
      BranchCert d
  | cover67Rank1 (G Gi : Matrix (Fin 3) (Fin 3) K) (a : K) (hG : G * Gi = 1) (hGi : Gi * G = 1)
      (hv : ∀ t x y : K, (G * Syz.SEP.lin3 d.v5 t x y) 0 0 = 0)
      (hP : ∀ (t x y : K) (k : S3), (G * Syz.SEP.lin3 d.P21 t x y) 0 k = a * d.Ro t x y 0 k) : BranchCert d

/-! ### The frame -/

/-- **The frame shape** of one transformed member `M` at the first-stage coordinates `(t, x, y)` (after
`P̃_{B₃,S₁}` is cleared): with `P`-rows and columns `RB`, `R`-rows `RR c₂` and `Q`-columns `QC b₂`,

* `P̃_{B₃,S₁} = 0`, `P̃_{B₂,S₁} = P21`, `P̃_{B₃,B₂} = P32` (all other `P`-blocks are arbitrary);
* `col4 = D` on `B₃`; `col5 = v₅` on `B₂` and `0` on `B₃`; the rest of `Q` vanishes on `B₂ ⊔ B₃`;
* row `R1 = R°` on `S₁`; row `R2` is `0` on `S₁` and `r_top` on `B₂`; the rest of `R` vanishes on `S₁ ⊔ B₂`;
* the block (`R`-rows, `Q`-columns) is `0`. -/
def IsR9Shape (d : R9Data K) {c₂ b₂ : ℕ} (t x y : K) (M : Matrix (RB ⊕ RR c₂) (RB ⊕ QC b₂) K) : Prop :=
  (∀ (i : S3) (j : S3), M (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inl (Sum.inl j)) = 0) ∧
  (∀ (i : Fin 3) (j : S3), M (Sum.inl (Sum.inr (Sum.inl i))) (Sum.inl (Sum.inl j)) =
    Syz.SEP.lin3 d.P21 t x y i j) ∧
  (∀ (i : S3) (j : Fin 3), M (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inl (Sum.inr (Sum.inl j))) =
    Syz.SEP.lin3 d.P32 t x y i j) ∧
  (∀ i : S3, M (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inl 0)) = d.Dp t x y i 0) ∧
  (∀ i : Fin 3, M (Sum.inl (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inr (Sum.inl 0))) = Syz.SEP.lin3 d.v5 t x y i 0) ∧
  (∀ i : S3, M (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr (Sum.inl 0))) = 0) ∧
  (∀ (i : Fin 3 ⊕ S3) (k : Fin b₂), M (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inr (Sum.inr k))) = 0) ∧
  (∀ j : S3, M (Sum.inr (Sum.inl 0)) (Sum.inl (Sum.inl j)) = d.Ro t x y 0 j) ∧
  (∀ j : S3, M (Sum.inr (Sum.inr (Sum.inl 0))) (Sum.inl (Sum.inl j)) = 0) ∧
  (∀ j : Fin 3, M (Sum.inr (Sum.inr (Sum.inl 0))) (Sum.inl (Sum.inr (Sum.inl j))) = Syz.SEP.lin3 d.rt t x y 0 j) ∧
  (∀ (k : Fin c₂) (j : S3), M (Sum.inr (Sum.inr (Sum.inr k))) (Sum.inl (Sum.inl j)) = 0) ∧
  (∀ (k : Fin c₂) (j : Fin 3), M (Sum.inr (Sum.inr (Sum.inr k))) (Sum.inl (Sum.inr (Sum.inl j))) = 0) ∧
  (∀ (i : RR c₂) (q : QC b₂), M (Sum.inr i) (Sum.inr q) = 0)

/-- **The frame of `L`**: algebraic data with its relations, and invertible row and column operations `Xr`, `Xc`
followed by reindexings `eR`, `eC` putting every member of `L` into the frame shape. -/
structure R9Frame {c b : ℕ} (L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)) where
  d : R9Data K
  rel : d.Rel
  c₂ : ℕ
  b₂ : ℕ
  eR : Fin 9 ⊕ Fin c ≃ RB ⊕ RR c₂
  eC : Fin 9 ⊕ Fin b ≃ RB ⊕ QC b₂
  Xr : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin c) K
  Xc : Matrix (Fin 9 ⊕ Fin b) (Fin 9 ⊕ Fin b) K
  hXr : IsUnit Xr.det
  hXc : IsUnit Xc.det
  shape : ∀ B ∈ L, ∃ t x y : K, IsR9Shape d t x y ((Xr * B * Xc).reindex eR eC)

/-! ### The statements -/

/-- **The case analysis**: the relations of the algebraic data give one of the five branches. -/
def stmt_r9_branch : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (d : R9Data K), d.Rel → BranchCert d

/-- **Every branch gives a compression of size `13`**: `ncrk(L) ≤ 13` for a space with a frame. -/
def stmt_r9_comp : Prop :=
  ∀ (K : Type) [Field K] (c b : ℕ) (L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)) (F : R9Frame L),
    BranchCert F.d → EightFifths.ncrkB L ≤ 13

/-- **The frame exists**: for a normalized `L` with `r = 9` and `ncrk(L) ≥ 14`, given the explicit
data with `k = r₁ = 1` of the first stage on `W₁ = {(Q(B), R(B))}` (compression `(U, V)`, `codim U ≤ 2`) and of the
second stage on `W₂ = {(R₂bot(B)ᵀ, Q₂₁(B)ᵀ)}` (compression `(U₂, V₂)`, `codim U₂ ≤ 1`). -/
def stmt_r9_frame : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (c b : ℕ) (L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)),
    finrank K L ≤ 4 → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ 9) → 14 ≤ EightFifths.ncrkB L →
    ∀ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin 9 → K)) (D₁ : Residual.Coords 9 b U V)
      (DC : Stage1.AdaptedC (Stage1.Csp L V)) (U₂ : Submodule K (Fin DC.p' → K))
      (V₂ : Submodule K (Fin D₁.p' → K)),
      (∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) → Syz.StageExplicit (L.map (Params.pr1 K 9 c b)) 1 U V →
      (∀ w ∈ L.map (Params.pr2 D₁ DC), ∀ u ∈ U₂, w.1 *ᵥ u ∈ V₂) →
      Syz.StageExplicit (L.map (Params.pr2 D₁ DC)) 1 U₂ V₂ →
      b - finrank K U ≤ 2 → DC.p' - finrank K U₂ ≤ 1 →
      Nonempty (R9Frame L)

/-- **`ncrk(L) ≤ 13` at `r = 9`** from the explicit data with `k = r₁ = 1` of both stages (the hypotheses of
`stmt_r9_frame` without `ncrk(L) ≥ 14`). -/
def stmt_r9_struct : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (c b : ℕ) (L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)),
    finrank K L ≤ 4 → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ 9) →
    ∀ (U : Submodule K (Fin b → K)) (V : Submodule K (Fin 9 → K)) (D₁ : Residual.Coords 9 b U V)
      (DC : Stage1.AdaptedC (Stage1.Csp L V)) (U₂ : Submodule K (Fin DC.p' → K))
      (V₂ : Submodule K (Fin D₁.p' → K)),
      (∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) → Syz.StageExplicit (L.map (Params.pr1 K 9 c b)) 1 U V →
      (∀ w ∈ L.map (Params.pr2 D₁ DC), ∀ u ∈ U₂, w.1 *ᵥ u ∈ V₂) →
      Syz.StageExplicit (L.map (Params.pr2 D₁ DC)) 1 U₂ V₂ →
      b - finrank K U ≤ 2 → DC.p' - finrank K U₂ ≤ 1 →
      EightFifths.ncrkB L ≤ 13

end R9
end KDV
