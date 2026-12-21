import KDV.SpecSyzGen
import KDV.SyzDecomp
import Mathlib.Tactic.Module

/-!
# The decomposition `P = D W₁ + A₁ R°` for general blocks (the decomposition step of Proposition 3.1)

The proof of `Syz.decomp_of`, for arbitrary right-singular blocks `L_{ε_i}` and `z₀` zero columns on both stages
(column index `XI ε z₀ = (Σ i, Fin (ε_i + 1)) ⊕ Fin z₀`, row index `YI ε = Σ i, Fin ε_i`, either possibly empty), with
`L(x, y) = x Lx + y Ly` in place of `(x I  y I)`:

1. Columnwise, Claim A (`stmt_claimA_gen`, degree `2 → 1`) gives `P Q° = D W` with `W` linear (`claimA_quad_gen`).
2. `P̃ := P − D (W₀ | 0)` satisfies `P̃ Q° = D W̃(x, y)`, `W̃ = x (W₁' − W₀ P₁) + y (W₂' − W₀ P₂)`.
3. At `(1, 0, 0)` the right side vanishes and `Q°(1,0,0) = (I; 0)`, so the `t`-coefficient of `P̃` is `(0 | Z_b)`.
4. `P̂ := P̃ − Z_b R°` is free of `t` (`R°(1,0,0) = (0 | I)`) and `P̂ Q° = D W̃` (`R° Q° = 0`).
5. The kernel step (`stmt_kernel_gen`) gives `W̃ = C₂ L(x, y)`.
6. `P♯ := P̂ − D (0 | C₂)` satisfies `P♯ Q° = 0`, so Claim A for `(Q°ᵀ, R°ᵀ) = (C, D)` with transposed data
   (degree `1 → 0`, `claimA_left_gen`) gives `P♯ = A₂ R°`.

Hence `P = D (W₀ | C₂) + (A₂ + Z_b) R°`. The polynomial and evaluation tools are those of `Syz.SEP`.
-/

namespace KDV
namespace SyzGen
namespace DecompGen

open Matrix Syz.SEP

variable {K : Type} [Field K]

/-! ### Evaluation, linearity and transposes of the general blocks -/

theorem eval_CPG {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (ε : Fin m → ℕ) (z0 : ℕ)
    (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (v : Fin 3 → K) : (CPG g ε z0 P₁ P₂).map (MvPolynomial.eval v) =
      CcircG ε z0 P₁ P₂ (Syz.pc g (v 0) (v 1) (v 2) 0) (Syz.pc g (v 0) (v 1) (v 2) 1)
        (Syz.pc g (v 0) (v 1) (v 2) 2) := by
  simp only [CPG, CcircG, Matrix.fromCols_map, map_rh_add, map_rh_smul, map_rh_one, map_eval_C, eval_lf]

theorem eval_DPG {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (ε : Fin m → ℕ) (z0 : ℕ)
    (B₁ B₂ : Matrix (YI ε) (YI ε) K) (v : Fin 3 → K) : (DPG g ε z0 B₁ B₂).map (MvPolynomial.eval v) =
      DcircG ε z0 B₁ B₂ (Syz.pc g (v 0) (v 1) (v 2) 0) (Syz.pc g (v 0) (v 1) (v 2) 1)
        (Syz.pc g (v 0) (v 1) (v 2) 2) := by
  simp only [DPG, DcircG, Matrix.fromRows_map, map_rh_neg, map_rh_add, map_rh_smul, map_rh_one, map_eval_C,
    eval_lf]

theorem QcircG_lin {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (t x y : K) :
    QcircG ε z0 P₁ P₂ t x y =
      t • QcircG ε z0 P₁ P₂ 1 0 0 + x • QcircG ε z0 P₁ P₂ 0 1 0 + y • QcircG ε z0 P₁ P₂ 0 0 1 := by
  ext (i | i) j <;> simp [QcircG]

theorem RcircG_lin {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (B₁ B₂ : Matrix (YI ε) (YI ε) K) (t x y : K) :
    RcircG ε z0 B₁ B₂ t x y =
      t • RcircG ε z0 B₁ B₂ 1 0 0 + x • RcircG ε z0 B₁ B₂ 0 1 0 + y • RcircG ε z0 B₁ B₂ 0 0 1 := by
  ext i (j | j)
  · simp [RcircG]
    ring
  · simp [RcircG]

theorem DcircG_lin {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (B₁ B₂ : Matrix (YI ε) (YI ε) K) (t x y : K) :
    DcircG ε z0 B₁ B₂ t x y =
      t • DcircG ε z0 B₁ B₂ 1 0 0 + x • DcircG ε z0 B₁ B₂ 0 1 0 + y • DcircG ε z0 B₁ B₂ 0 0 1 := by
  ext (i | i) j
  · simp [DcircG]
    ring
  · simp [DcircG]

theorem CcircG_transpose {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (t x y : K) :
    CcircG ε z0 P₁ᵀ P₂ᵀ t x y = (QcircG ε z0 P₁ P₂ t x y)ᵀ := by
  simp only [CcircG, QcircG, Matrix.transpose_fromRows, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one]

theorem DcircG_transpose {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (B₁ B₂ : Matrix (YI ε) (YI ε) K) (t x y : K) :
    DcircG ε z0 B₁ᵀ B₂ᵀ t x y = (RcircG ε z0 B₁ B₂ t x y)ᵀ := by
  simp only [DcircG, RcircG, Matrix.transpose_fromCols, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_neg]

/-- `D(g(t, x, y))`. -/
def DgG {m' : ℕ} (ε' : Fin m' → ℕ) (z0' : ℕ) (Bd₁ Bd₂ : Matrix (YI ε') (YI ε') K) (g : Matrix (Fin 3) (Fin 3) K)
    (t x y : K) : Matrix (XI ε' z0' ⊕ YI ε') (YI ε') K :=
  DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2)

theorem DgG_lin {m' : ℕ} (ε' : Fin m' → ℕ) (z0' : ℕ) (Bd₁ Bd₂ : Matrix (YI ε') (YI ε') K)
    (g : Matrix (Fin 3) (Fin 3) K) (t x y : K) :
    DgG ε' z0' Bd₁ Bd₂ g t x y =
      t • DgG ε' z0' Bd₁ Bd₂ g 1 0 0 + x • DgG ε' z0' Bd₁ Bd₂ g 0 1 0 + y • DgG ε' z0' Bd₁ Bd₂ g 0 0 1 := by
  simp only [DgG]
  rw [DcircG_lin ε' z0' Bd₁ Bd₂ (Syz.pc g t x y 0), DcircG_lin ε' z0' Bd₁ Bd₂ (Syz.pc g 1 0 0 0),
    DcircG_lin ε' z0' Bd₁ Bd₂ (Syz.pc g 0 1 0 0), DcircG_lin ε' z0' Bd₁ Bd₂ (Syz.pc g 0 0 1 0)]
  simp only [pc_apply]
  module

/-! ### Claim A, transported to evaluations -/

/-- Columnwise Claim A (general blocks): `C(g ·) X Y = 0` for linear `X`, `Y` gives `X Y = D(g ·) W` with `W` linear. -/
theorem claimA_quad_gen (hA : stmt_claimA_gen) [Infinite K] {m' : ℕ} {ε' : Fin m' → ℕ} {z0' : ℕ}
    (hε' : ∀ i, 1 ≤ ε' i) {l n : Type} [Fintype l] [Fintype n] [DecidableEq l]
    [DecidableEq n] (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det)
    (Pc₁ Pc₂ : Matrix (XI ε' z0') (XI ε' z0') K)
    (Bd₁ Bd₂ : Matrix (YI ε') (YI ε') K)
    (hCD : ∀ t x y : K, CcircG ε' z0' Pc₁ Pc₂ t x y * DcircG ε' z0' Bd₁ Bd₂ t x y = 0)
    (X : Fin 3 → Matrix (XI ε' z0' ⊕ YI ε') l K) (Y : Fin 3 → Matrix l n K)
    (h : ∀ t x y : K, CcircG ε' z0' Pc₁ Pc₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) *
      (lin3 X t x y * lin3 Y t x y) = 0) :
    ∃ W : Fin 3 → Matrix (YI ε') n K, ∀ t x y : K,
      lin3 X t x y * lin3 Y t x y = DgG ε' z0' Bd₁ Bd₂ g t x y * lin3 W t x y := by
  have hev : ∀ v : Fin 3 → K, (linP X * linP Y).map (MvPolynomial.eval v) =
      lin3 X (v 0) (v 1) (v 2) * lin3 Y (v 0) (v 1) (v 2) := fun v => by
    rw [Matrix.map_mul, eval_linP, eval_linP]
  have hCDp : CPG g ε' z0' Pc₁ Pc₂ * DPG g ε' z0' Bd₁ Bd₂ = 0 := polyMat_ext fun v => by
    rw [Matrix.map_mul, eval_CPG, eval_DPG, hCD, map_rh_zero]
  have hz : CPG g ε' z0' Pc₁ Pc₂ * (linP X * linP Y) = 0 := polyMat_ext fun v => by
    rw [Matrix.map_mul, eval_CPG, hev, h, map_rh_zero]
  have hhom : ∀ b a, ((linP X * linP Y) a b).IsHomogeneous (1 + 1) := fun b a => by
    rw [Matrix.mul_apply]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => (linP_hom X a c).mul (linP_hom Y c b)
  have hzb : ∀ b, CPG g ε' z0' Pc₁ Pc₂ *ᵥ (fun a => (linP X * linP Y) a b) = 0 := fun b => by
    funext i
    exact congrFun (congrFun hz i) b
  choose w hw hwz using fun b => hA K m' ε' z0' hε' g hg Pc₁ Pc₂ Bd₁ Bd₂ hCDp 1
    (fun a => (linP X * linP Y) a b) (hhom b) (hzb b)
  have hlin : ∀ b i, ∃ c : Fin 3 → K, ∑ j, c j • MvPolynomial.X j = w b i := fun b i => by
    have hm : w b i ∈ MvPolynomial.homogeneousSubmodule (Fin 3) K 1 := hw b i
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hm
    exact (Submodule.mem_span_range_iff_exists_fun K).mp hm
  choose c hc using hlin
  refine ⟨fun j => Matrix.of fun i b => c b i j, fun t x y => ?_⟩
  have hPr : linP X * linP Y = DPG g ε' z0' Bd₁ Bd₂ * Matrix.of (fun i b => w b i) :=
    Matrix.ext fun a b => congrFun (hwz b) a
  have hW : (Matrix.of fun i b => w b i).map (MvPolynomial.eval ![t, x, y]) =
      lin3 (fun j => Matrix.of fun i b => c b i j) t x y := by
    ext i b
    simp [lin3, ← hc b i, Fin.sum_univ_three, mul_comm]
  have e := hev ![t, x, y]
  rw [hPr, Matrix.map_mul, eval_DPG, hW] at e
  exact e.symm

/-- Rowwise Claim A for `(Q°ᵀ, R°ᵀ)` (general blocks): `X Q° = 0` for linear `X` gives `X = A R°` with `A` constant. -/
theorem claimA_left_gen (hA : stmt_claimA_gen) [Infinite K] {m : ℕ} {ε : Fin m → ℕ} {z0 : ℕ} (hε : ∀ i, 1 ≤ ε i)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (B₁ B₂ : Matrix (YI ε) (YI ε) K)
    (hRQ : ∀ t x y : K, RcircG ε z0 B₁ B₂ t x y * QcircG ε z0 P₁ P₂ t x y = 0)
    (S : Fin 3 → Matrix ρ (XI ε z0 ⊕ YI ε) K) (h : ∀ t x y : K, lin3 S t x y * QcircG ε z0 P₁ P₂ t x y = 0) :
    ∃ A : Matrix ρ (YI ε) K, ∀ t x y : K, lin3 S t x y = A * RcircG ε z0 B₁ B₂ t x y := by
  have h1 : IsUnit (1 : Matrix (Fin 3) (Fin 3) K).det := by
    rw [Matrix.det_one]
    exact isUnit_one
  have hpc : ∀ (v : Fin 3 → K) (i : Fin 3), Syz.pc 1 (v 0) (v 1) (v 2) i = v i := fun v i => by
    fin_cases i <;> simp [pc_apply]
  have hT : CPG 1 ε z0 P₁ᵀ P₂ᵀ * DPG 1 ε z0 B₁ᵀ B₂ᵀ = 0 := polyMat_ext fun v => by
    rw [Matrix.map_mul, eval_CPG, eval_DPG, CcircG_transpose, DcircG_transpose, ← Matrix.transpose_mul, hRQ,
      Matrix.transpose_zero, map_rh_zero]
  have hz : CPG 1 ε z0 P₁ᵀ P₂ᵀ * (linP S)ᵀ = 0 := polyMat_ext fun v => by
    rw [Matrix.map_mul, eval_CPG, hpc v 0, hpc v 1, hpc v 2, CcircG_transpose, Matrix.transpose_map, eval_linP,
      ← Matrix.transpose_mul, h, Matrix.transpose_zero, map_rh_zero]
  have hza : ∀ a, CPG 1 ε z0 P₁ᵀ P₂ᵀ *ᵥ (fun c => linP S a c) = 0 := fun a => by
    funext i
    exact congrFun (congrFun hz i) a
  choose w hw hwz using fun a =>
    hA K m ε z0 hε 1 h1 P₁ᵀ P₂ᵀ B₁ᵀ B₂ᵀ hT 0 (fun c => linP S a c) (fun c => linP_hom S a c) (hza a)
  have hconst : ∀ a i, w a i = MvPolynomial.C ((w a i).coeff 0) := fun a i =>
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hw a i).totalDegree_le)
  refine ⟨Matrix.of fun a i => (w a i).coeff 0, fun t x y => ?_⟩
  ext a c
  have e2 : ∀ i, MvPolynomial.eval ![t, x, y] (DPG 1 ε z0 B₁ᵀ B₂ᵀ c i) = RcircG ε z0 B₁ B₂ t x y i c := fun i => by
    have h' := congrFun (congrFun (eval_DPG 1 ε z0 B₁ᵀ B₂ᵀ ![t, x, y]) c) i
    rw [hpc, hpc, hpc, DcircG_transpose] at h'
    exact h'
  calc lin3 S t x y a c = MvPolynomial.eval ![t, x, y] (linP S a c) :=
        (congrFun (congrFun (eval_linP S ![t, x, y]) a) c).symm
    _ = MvPolynomial.eval ![t, x, y] ((DPG 1 ε z0 B₁ᵀ B₂ᵀ *ᵥ w a) c) :=
        congrArg (MvPolynomial.eval ![t, x, y]) (congrFun (hwz a) c)
    _ = ∑ i, (Matrix.of fun a i => (w a i).coeff 0) a i * RcircG ε z0 B₁ B₂ t x y i c := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e2 i, hconst a i, MvPolynomial.eval_C, Matrix.of_apply, mul_comm]
    _ = (Matrix.of (fun a i => (w a i).coeff 0) * RcircG ε z0 B₁ B₂ t x y) a c := (Matrix.mul_apply).symm

end DecompGen

open DecompGen

/-- **The decomposition** for general blocks, from Claim A (`stmt_claimA_gen`) and the kernel step
(`stmt_kernel_gen`). -/
theorem decomp_gen_of (hA : stmt_claimA_gen) (hker : stmt_kernel_gen) : stmt_decomp_gen := by
  intro K _ _ m ε z0 m' ε' z0' hε hε' P₁ P₂ B₁ B₂ hRQ g hg Pc₁ Pc₂ Bd₁ Bd₂ hCD Z₀ Z₁ Z₂ hP
  -- (1) `P Q° = D W`
  obtain ⟨W, hW⟩ := claimA_quad_gen hA hε' g hg Pc₁ Pc₂ Bd₁ Bd₂ hCD ![Z₀, Z₁, Z₂]
    ![QcircG ε z0 P₁ P₂ 1 0 0, QcircG ε z0 P₁ P₂ 0 1 0, QcircG ε z0 P₁ P₂ 0 0 1] fun t x y => by
      show CcircG ε' z0' Pc₁ Pc₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) *
        ((t • Z₀ + x • Z₁ + y • Z₂) *
        (t • QcircG ε z0 P₁ P₂ 1 0 0 + x • QcircG ε z0 P₁ P₂ 0 1 0 + y • QcircG ε z0 P₁ P₂ 0 0 1)) = 0
      rw [← QcircG_lin, ← Matrix.mul_assoc]
      exact hP t x y
  have h1 : ∀ t x y : K, (t • Z₀ + x • Z₁ + y • Z₂) * QcircG ε z0 P₁ P₂ t x y =
      DgG ε' z0' Bd₁ Bd₂ g t x y * (t • W 0 + x • W 1 + y • W 2) := fun t x y => by
    rw [QcircG_lin ε z0 P₁ P₂ t x y]
    exact hW t x y
  -- (2) subtract `D (W₀ | 0)`
  obtain ⟨E₁, hE₁⟩ : ∃ E : Matrix (YI ε') (XI ε z0 ⊕ YI ε) K, E = Matrix.fromCols (W 0) 0 := ⟨_, rfl⟩
  obtain ⟨Wt₁, hWt₁⟩ : ∃ M : Matrix (YI ε') (XI ε z0) K, M = W 1 - W 0 * P₁ := ⟨_, rfl⟩
  obtain ⟨Wt₂, hWt₂⟩ : ∃ M : Matrix (YI ε') (XI ε z0) K, M = W 2 - W 0 * P₂ := ⟨_, rfl⟩
  have hE₁Q : ∀ t x y : K, E₁ * QcircG ε z0 P₁ P₂ t x y = W 0 * (t • 1 + x • P₁ + y • P₂) := fun t x y => by
    rw [hE₁, QcircG, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
  have h2 : ∀ t x y : K, (t • Z₀ + x • Z₁ + y • Z₂ - DgG ε' z0' Bd₁ Bd₂ g t x y * E₁) * QcircG ε z0 P₁ P₂ t x y =
      DgG ε' z0' Bd₁ Bd₂ g t x y * (x • Wt₁ + y • Wt₂) := fun t x y => by
    rw [Matrix.sub_mul, h1, Matrix.mul_assoc, hE₁Q, ← Matrix.mul_sub, hWt₁, hWt₂]
    congr 1
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    module
  -- (3) the `t`-coefficient kills `(I; 0)`
  obtain ⟨Zt, hZt⟩ : ∃ M : Matrix (XI ε' z0' ⊕ YI ε') (XI ε z0 ⊕ YI ε) K,
      M = Z₀ - DgG ε' z0' Bd₁ Bd₂ g 1 0 0 * E₁ := ⟨_, rfl⟩
  have h3 : Zt.toCols₁ = 0 := by
    have e := h2 1 0 0
    simp only [one_smul, zero_smul, add_zero, Matrix.mul_zero] at e
    rw [← hZt, ← Matrix.fromCols_toCols Zt, QcircG, Matrix.fromCols_mul_fromRows] at e
    simpa using e
  have hR100 : RcircG ε z0 B₁ B₂ 1 0 0 = Matrix.fromCols 0 1 := by
    simp [RcircG]
  have hZ₀ : Z₀ = DgG ε' z0' Bd₁ Bd₂ g 1 0 0 * E₁ + Zt.toCols₂ * RcircG ε z0 B₁ B₂ 1 0 0 := by
    rw [hR100, Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one, ← h3, Matrix.fromCols_toCols, hZt]
    abel
  -- (4) subtract `Z_b R°`: `P̂ = x Ẑ₁ + y Ẑ₂`
  obtain ⟨Zh₁, hZh₁⟩ : ∃ M : Matrix (XI ε' z0' ⊕ YI ε') (XI ε z0 ⊕ YI ε) K,
      M = Z₁ - DgG ε' z0' Bd₁ Bd₂ g 0 1 0 * E₁ - Zt.toCols₂ * RcircG ε z0 B₁ B₂ 0 1 0 := ⟨_, rfl⟩
  obtain ⟨Zh₂, hZh₂⟩ : ∃ M : Matrix (XI ε' z0' ⊕ YI ε') (XI ε z0 ⊕ YI ε) K,
      M = Z₂ - DgG ε' z0' Bd₁ Bd₂ g 0 0 1 * E₁ - Zt.toCols₂ * RcircG ε z0 B₁ B₂ 0 0 1 := ⟨_, rfl⟩
  have h4a : ∀ t x y : K, t • Z₀ + x • Z₁ + y • Z₂ - DgG ε' z0' Bd₁ Bd₂ g t x y * E₁ -
      Zt.toCols₂ * RcircG ε z0 B₁ B₂ t x y =
      x • Zh₁ + y • Zh₂ := fun t x y => by
    rw [DgG_lin ε' z0' Bd₁ Bd₂ g t x y, RcircG_lin ε z0 B₁ B₂ t x y, hZ₀, hZh₁, hZh₂]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have h4 : ∀ t x y : K, (x • Zh₁ + y • Zh₂) * QcircG ε z0 P₁ P₂ t x y =
      DgG ε' z0' Bd₁ Bd₂ g t x y * (x • Wt₁ + y • Wt₂) := fun t x y => by
    rw [← h4a, Matrix.sub_mul, h2, Matrix.mul_assoc, hRQ, Matrix.mul_zero, sub_zero]
  -- (5) the kernel step
  obtain ⟨C₂, hC₁, hC₂⟩ := hker K m ε z0 m' ε' z0' hε hε' P₁ P₂ B₁ B₂ hRQ g hg Pc₁ Pc₂ Bd₁ Bd₂ hCD Zh₁ Zh₂ Wt₁ Wt₂
    h4
  -- (6) subtract `D (0 | C₂)`; the rest is `A₂ R°`
  obtain ⟨E₂, hE₂⟩ : ∃ E : Matrix (YI ε') (XI ε z0 ⊕ YI ε) K, E = Matrix.fromCols 0 C₂ := ⟨_, rfl⟩
  have hE₂Q : ∀ t x y : K, E₂ * QcircG ε z0 P₁ P₂ t x y = x • Wt₁ + y • Wt₂ := fun t x y => by
    rw [hE₂, QcircG, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add, hC₁, hC₂, ← Matrix.mul_smul,
      ← Matrix.mul_smul, ← Matrix.mul_add]
  have h6 : ∀ t x y : K, (x • Zh₁ + y • Zh₂ - DgG ε' z0' Bd₁ Bd₂ g t x y * E₂) * QcircG ε z0 P₁ P₂ t x y = 0 :=
      fun t x y => by
    rw [Matrix.sub_mul, h4, Matrix.mul_assoc, hE₂Q, sub_self]
  have hSl : ∀ t x y : K, t • -(DgG ε' z0' Bd₁ Bd₂ g 1 0 0 * E₂) + x • (Zh₁ - DgG ε' z0' Bd₁ Bd₂ g 0 1 0 * E₂) +
      y • (Zh₂ - DgG ε' z0' Bd₁ Bd₂ g 0 0 1 * E₂) = x • Zh₁ + y • Zh₂ - DgG ε' z0' Bd₁ Bd₂ g t x y * E₂ :=
      fun t x y => by
    rw [DgG_lin ε' z0' Bd₁ Bd₂ g t x y]
    simp only [Matrix.add_mul, Matrix.smul_mul]
    module
  obtain ⟨A₂, hA₂⟩ := claimA_left_gen hA hε P₁ P₂ B₁ B₂ hRQ
    ![-(DgG ε' z0' Bd₁ Bd₂ g 1 0 0 * E₂), Zh₁ - DgG ε' z0' Bd₁ Bd₂ g 0 1 0 * E₂,
      Zh₂ - DgG ε' z0' Bd₁ Bd₂ g 0 0 1 * E₂] fun t x y => by
      show (t • -(DgG ε' z0' Bd₁ Bd₂ g 1 0 0 * E₂) + x • (Zh₁ - DgG ε' z0' Bd₁ Bd₂ g 0 1 0 * E₂) +
        y • (Zh₂ - DgG ε' z0' Bd₁ Bd₂ g 0 0 1 * E₂)) * QcircG ε z0 P₁ P₂ t x y = 0
      rw [hSl]
      exact h6 t x y
  -- (7) unwinding
  refine ⟨Matrix.fromCols (W 0) C₂, A₂ + Zt.toCols₂, fun t x y => ?_⟩
  have e1 := h4a t x y
  have e2 : x • Zh₁ + y • Zh₂ - DgG ε' z0' Bd₁ Bd₂ g t x y * E₂ = A₂ * RcircG ε z0 B₁ B₂ t x y :=
    (hSl t x y).symm.trans (hA₂ t x y)
  have hcols : Matrix.fromCols (W 0) C₂ = E₁ + E₂ := by
    rw [hE₁, hE₂]
    ext i (j | j) <;> simp
  show t • Z₀ + x • Z₁ + y • Z₂ =
    DgG ε' z0' Bd₁ Bd₂ g t x y * Matrix.fromCols (W 0) C₂ + (A₂ + Zt.toCols₂) * RcircG ε z0 B₁ B₂ t x y
  rw [hcols, Matrix.mul_add, Matrix.add_mul, ← e2]
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at e1
  rw [e1]
  abel

end SyzGen
end KDV
