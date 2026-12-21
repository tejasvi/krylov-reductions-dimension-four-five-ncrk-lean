import KDV.SpecSyz
import Mathlib.Tactic.Module

/-!
# The decomposition `P = D W₁ + A₁ R°` (the decomposition step of the proof of Proposition 3.1)

Let `P = t Z₀ + x Z₁ + y Z₂` be linear with `C(g(t,x,y)) P Q°(t,x,y) = 0` identically, where `R° Q° = 0` and `C D = 0`.

1. Columnwise, Claim A (`stmt_claimA`, degree `2 → 1`) gives `P Q° = D W` with `W = t W₀ + x W₁' + y W₂'`
   (`claimA_quad`): the identity is first transported to `K[t, x, y]` (`K` is infinite), and the homogeneous
   linear entries of the quotient are linear forms.
2. `P̃ := P − D (W₀ | 0)` satisfies `P̃ Q° = D W̃(x, y)` with `W̃ = x (W₁' − W₀ P₁) + y (W₂' − W₀ P₂)`.
3. At `(t, x, y) = (1, 0, 0)` the right side vanishes, so the `t`-coefficient `Z̃₀` of `P̃` kills `Q°(1,0,0) = (I; 0)`:
   `Z̃₀ = (0 | Z_b)`.
4. `P̂ := P̃ − Z_b R°` is free of `t` (`R°(1,0,0) = (0 | I)`) and still `P̂ Q° = D W̃`, as `R° Q° = 0`.
5. The kernel step (`stmt_kernel`) gives `W̃ = C₂ (x I  y I)`.
6. `P♯ := P̂ − D (0 | C₂)` satisfies `P♯ Q° = 0`, so by Claim A for `(Q°ᵀ, R°ᵀ)` (degree `1 → 0`, `claimA_left`)
   `P♯ = A₂ R°` with `A₂` constant.

Hence `P = D (W₀ | C₂) + (A₂ + Z_b) R°`.
-/

namespace KDV
namespace Syz
namespace SEP

open Matrix

variable {K : Type} [Field K]

/-! ### Linear matrix functions and their polynomial versions -/

/-- `t M₀ + x M₁ + y M₂`. -/
def lin3 {m n : Type} (M : Fin 3 → Matrix m n K) (t x y : K) : Matrix m n K := t • M 0 + x • M 1 + y • M 2

/-- The matrix of linear forms `∑_j M_j X_j` over `K[t, x, y]`. -/
noncomputable def linP {m n : Type} (M : Fin 3 → Matrix m n K) : Matrix m n (MvPolynomial (Fin 3) K) :=
  Matrix.of fun a b => ∑ j, MvPolynomial.C (M j a b) * MvPolynomial.X j

theorem eval_linP {m n : Type} (M : Fin 3 → Matrix m n K) (v : Fin 3 → K) :
    (linP M).map (MvPolynomial.eval v) = lin3 M (v 0) (v 1) (v 2) := by
  ext a b
  simp [linP, lin3, Fin.sum_univ_three, mul_comm]

theorem linP_hom {m n : Type} (M : Fin 3 → Matrix m n K) (a : m) (b : n) : (linP M a b).IsHomogeneous 1 := by
  simp only [linP, Matrix.of_apply]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem map_rh_add {m n R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M N : Matrix m n R) :
    (M + N).map f = M.map f + N.map f := by
  ext
  simp

theorem map_rh_smul {m n R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) (M : Matrix m n R) :
    (a • M).map f = f a • M.map f := by
  ext
  simp

theorem map_rh_neg {m n R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix m n R) :
    (-M).map f = -M.map f := by
  ext
  simp

theorem map_rh_one {n R S : Type} [DecidableEq n] [CommRing R] [CommRing S] (f : R →+* S) :
    (1 : Matrix n n R).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

theorem map_rh_zero {m n R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (0 : Matrix m n R).map f = 0 := by
  ext
  simp

theorem map_eval_C {m n : Type} (v : Fin 3 → K) (P : Matrix m n K) :
    (P.map MvPolynomial.C).map (MvPolynomial.eval v) = P := by
  ext
  simp

theorem pc_apply (g : Matrix (Fin 3) (Fin 3) K) (t x y : K) (i : Fin 3) :
    pc g t x y i = g i 0 * t + g i 1 * x + g i 2 * y := by
  simp [pc, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem eval_lf (g : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) (i : Fin 3) :
    MvPolynomial.eval v (lf g i) = pc g (v 0) (v 1) (v 2) i := by
  simp [lf, pc_apply, Fin.sum_univ_three]

theorem eval_CP {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K)
    (v : Fin 3 → K) : (CP g P₁ P₂).map (MvPolynomial.eval v) =
      Ccirc P₁ P₂ (pc g (v 0) (v 1) (v 2) 0) (pc g (v 0) (v 1) (v 2) 1) (pc g (v 0) (v 1) (v 2) 2) := by
  simp only [CP, Ccirc, Matrix.fromCols_map, Matrix.fromRows_map, map_rh_add, map_rh_smul, map_rh_one, map_eval_C,
    eval_lf]

theorem eval_DP {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (B₁ B₂ : Matrix (Fin k) (Fin k) K) (v : Fin 3 → K) :
    (DP g B₁ B₂).map (MvPolynomial.eval v) =
      Dcirc B₁ B₂ (pc g (v 0) (v 1) (v 2) 0) (pc g (v 0) (v 1) (v 2) 1) (pc g (v 0) (v 1) (v 2) 2) := by
  simp only [DP, Dcirc, Matrix.fromRows_map, map_rh_neg, map_rh_add, map_rh_smul, map_rh_one, map_eval_C, eval_lf]

/-- Polynomial matrices over an infinite field agreeing at every point are equal. -/
theorem polyMat_ext [Infinite K] {m n : Type} {A B : Matrix m n (MvPolynomial (Fin 3) K)}
    (h : ∀ v : Fin 3 → K, A.map (MvPolynomial.eval v) = B.map (MvPolynomial.eval v)) : A = B := by
  exact Matrix.ext fun a b => MvPolynomial.funext fun v => congrFun (congrFun (h v) a) b

/-! ### Linearity and transposes of the terminal blocks -/

theorem Qcirc_lin {k : ℕ} (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (t x y : K) :
    Qcirc P₁ P₂ t x y = t • Qcirc P₁ P₂ 1 0 0 + x • Qcirc P₁ P₂ 0 1 0 + y • Qcirc P₁ P₂ 0 0 1 := by
  ext (i | i) (j | j) <;> simp [Qcirc]

theorem Rcirc_lin {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t x y : K) :
    Rcirc B₁ B₂ t x y = t • Rcirc B₁ B₂ 1 0 0 + x • Rcirc B₁ B₂ 0 1 0 + y • Rcirc B₁ B₂ 0 0 1 := by
  ext i ((j | j) | j) <;> simp [Rcirc]

theorem Dcirc_lin {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t x y : K) :
    Dcirc B₁ B₂ t x y = t • Dcirc B₁ B₂ 1 0 0 + x • Dcirc B₁ B₂ 0 1 0 + y • Dcirc B₁ B₂ 0 0 1 := by
  ext ((i | i) | i) j <;> simp [Dcirc]

theorem Ccirc_transpose {k : ℕ} (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (t x y : K) :
    Ccirc P₁ᵀ P₂ᵀ t x y = (Qcirc P₁ P₂ t x y)ᵀ := by
  simp only [Ccirc, Qcirc, Matrix.transpose_fromRows, Matrix.transpose_fromCols, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one]

theorem Dcirc_transpose {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t x y : K) :
    Dcirc B₁ᵀ B₂ᵀ t x y = (Rcirc B₁ B₂ t x y)ᵀ := by
  simp only [Dcirc, Rcirc, Matrix.transpose_fromCols, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_neg]

/-- `D(g(t, x, y))`. -/
def Dg {k' : ℕ} (Bd₁ Bd₂ : Matrix (Fin k') (Fin k') K) (g : Matrix (Fin 3) (Fin 3) K) (t x y : K) :
    Matrix ((Fin k' ⊕ Fin k') ⊕ Fin k') (Fin k') K :=
  Dcirc Bd₁ Bd₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2)

theorem Dg_lin {k' : ℕ} (Bd₁ Bd₂ : Matrix (Fin k') (Fin k') K) (g : Matrix (Fin 3) (Fin 3) K) (t x y : K) :
    Dg Bd₁ Bd₂ g t x y = t • Dg Bd₁ Bd₂ g 1 0 0 + x • Dg Bd₁ Bd₂ g 0 1 0 + y • Dg Bd₁ Bd₂ g 0 0 1 := by
  simp only [Dg]
  rw [Dcirc_lin Bd₁ Bd₂ (pc g t x y 0), Dcirc_lin Bd₁ Bd₂ (pc g 1 0 0 0), Dcirc_lin Bd₁ Bd₂ (pc g 0 1 0 0),
    Dcirc_lin Bd₁ Bd₂ (pc g 0 0 1 0)]
  simp only [pc_apply]
  module

/-! ### Claim A, transported to evaluations -/

/-- Columnwise Claim A: `C(g ·) X Y = 0` for linear `X`, `Y` gives `X Y = D(g ·) W` with `W` linear. -/
theorem claimA_quad (hA : stmt_claimA) [Infinite K] {k' : ℕ} {l n : Type} [Fintype l] [Fintype n] [DecidableEq l]
    [DecidableEq n] (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det)
    (Pc₁ Pc₂ : Matrix (Fin k' ⊕ Fin k') (Fin k' ⊕ Fin k') K) (Bd₁ Bd₂ : Matrix (Fin k') (Fin k') K)
    (hCD : ∀ t x y : K, Ccirc Pc₁ Pc₂ t x y * Dcirc Bd₁ Bd₂ t x y = 0)
    (X : Fin 3 → Matrix ((Fin k' ⊕ Fin k') ⊕ Fin k') l K) (Y : Fin 3 → Matrix l n K)
    (h : ∀ t x y : K, Ccirc Pc₁ Pc₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * (lin3 X t x y * lin3 Y t x y) = 0) :
    ∃ W : Fin 3 → Matrix (Fin k') n K, ∀ t x y : K,
      lin3 X t x y * lin3 Y t x y = Dg Bd₁ Bd₂ g t x y * lin3 W t x y := by
  have hev : ∀ v : Fin 3 → K, (linP X * linP Y).map (MvPolynomial.eval v) =
      lin3 X (v 0) (v 1) (v 2) * lin3 Y (v 0) (v 1) (v 2) := fun v => by
    rw [Matrix.map_mul, eval_linP, eval_linP]
  have hCDp : CP g Pc₁ Pc₂ * DP g Bd₁ Bd₂ = 0 := polyMat_ext fun v => by
    rw [Matrix.map_mul, eval_CP, eval_DP, hCD, map_rh_zero]
  have hz : CP g Pc₁ Pc₂ * (linP X * linP Y) = 0 := polyMat_ext fun v => by
    rw [Matrix.map_mul, eval_CP, hev, h, map_rh_zero]
  have hhom : ∀ b a, ((linP X * linP Y) a b).IsHomogeneous (1 + 1) := fun b a => by
    rw [Matrix.mul_apply]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => (linP_hom X a c).mul (linP_hom Y c b)
  have hzb : ∀ b, CP g Pc₁ Pc₂ *ᵥ (fun a => (linP X * linP Y) a b) = 0 := fun b => by
    funext i
    exact congrFun (congrFun hz i) b
  choose w hw hwz using fun b => hA K k' g hg Pc₁ Pc₂ Bd₁ Bd₂ hCDp 1 (fun a => (linP X * linP Y) a b) (hhom b) (hzb b)
  have hlin : ∀ b i, ∃ c : Fin 3 → K, ∑ j, c j • MvPolynomial.X j = w b i := fun b i => by
    have hm : w b i ∈ MvPolynomial.homogeneousSubmodule (Fin 3) K 1 := hw b i
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hm
    exact (Submodule.mem_span_range_iff_exists_fun K).mp hm
  choose c hc using hlin
  refine ⟨fun j => Matrix.of fun i b => c b i j, fun t x y => ?_⟩
  have hPr : linP X * linP Y = DP g Bd₁ Bd₂ * Matrix.of (fun i b => w b i) :=
    Matrix.ext fun a b => congrFun (hwz b) a
  have hW : (Matrix.of fun i b => w b i).map (MvPolynomial.eval ![t, x, y]) =
      lin3 (fun j => Matrix.of fun i b => c b i j) t x y := by
    ext i b
    simp [lin3, ← hc b i, Fin.sum_univ_three, mul_comm]
  have e := hev ![t, x, y]
  rw [hPr, Matrix.map_mul, eval_DP, hW] at e
  exact e.symm

/-- Rowwise Claim A for `(Q°ᵀ, R°ᵀ)`: `X Q° = 0` for linear `X` gives `X = A R°` with `A` constant. -/
theorem claimA_left (hA : stmt_claimA) [Infinite K] {k : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (B₁ B₂ : Matrix (Fin k) (Fin k) K)
    (hRQ : ∀ t x y : K, Rcirc B₁ B₂ t x y * Qcirc P₁ P₂ t x y = 0)
    (S : Fin 3 → Matrix m ((Fin k ⊕ Fin k) ⊕ Fin k) K) (h : ∀ t x y : K, lin3 S t x y * Qcirc P₁ P₂ t x y = 0) :
    ∃ A : Matrix m (Fin k) K, ∀ t x y : K, lin3 S t x y = A * Rcirc B₁ B₂ t x y := by
  have h1 : IsUnit (1 : Matrix (Fin 3) (Fin 3) K).det := by
    rw [Matrix.det_one]
    exact isUnit_one
  have hpc : ∀ (v : Fin 3 → K) (i : Fin 3), pc 1 (v 0) (v 1) (v 2) i = v i := fun v i => by
    fin_cases i <;> simp [pc_apply]
  have hT : CP 1 P₁ᵀ P₂ᵀ * DP 1 B₁ᵀ B₂ᵀ = 0 := polyMat_ext fun v => by
    rw [Matrix.map_mul, eval_CP, eval_DP, Ccirc_transpose, Dcirc_transpose, ← Matrix.transpose_mul, hRQ,
      Matrix.transpose_zero, map_rh_zero]
  have hz : CP 1 P₁ᵀ P₂ᵀ * (linP S)ᵀ = 0 := polyMat_ext fun v => by
    rw [Matrix.map_mul, eval_CP, hpc v 0, hpc v 1, hpc v 2, Ccirc_transpose, Matrix.transpose_map, eval_linP,
      ← Matrix.transpose_mul, h, Matrix.transpose_zero, map_rh_zero]
  have hza : ∀ a, CP 1 P₁ᵀ P₂ᵀ *ᵥ (fun c => linP S a c) = 0 := fun a => by
    funext i
    exact congrFun (congrFun hz i) a
  choose w hw hwz using fun a =>
    hA K k 1 h1 P₁ᵀ P₂ᵀ B₁ᵀ B₂ᵀ hT 0 (fun c => linP S a c) (fun c => linP_hom S a c) (hza a)
  have hconst : ∀ a i, w a i = MvPolynomial.C ((w a i).coeff 0) := fun a i =>
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hw a i).totalDegree_le)
  refine ⟨Matrix.of fun a i => (w a i).coeff 0, fun t x y => ?_⟩
  ext a c
  have e2 : ∀ i, MvPolynomial.eval ![t, x, y] (DP 1 B₁ᵀ B₂ᵀ c i) = Rcirc B₁ B₂ t x y i c := fun i => by
    have h' := congrFun (congrFun (eval_DP 1 B₁ᵀ B₂ᵀ ![t, x, y]) c) i
    rw [hpc, hpc, hpc, Dcirc_transpose] at h'
    exact h'
  calc lin3 S t x y a c = MvPolynomial.eval ![t, x, y] (linP S a c) :=
        (congrFun (congrFun (eval_linP S ![t, x, y]) a) c).symm
    _ = MvPolynomial.eval ![t, x, y] ((DP 1 B₁ᵀ B₂ᵀ *ᵥ w a) c) :=
        congrArg (MvPolynomial.eval ![t, x, y]) (congrFun (hwz a) c)
    _ = ∑ i, (Matrix.of fun a i => (w a i).coeff 0) a i * Rcirc B₁ B₂ t x y i c := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e2 i, hconst a i, MvPolynomial.eval_C, Matrix.of_apply, mul_comm]
    _ = (Matrix.of (fun a i => (w a i).coeff 0) * Rcirc B₁ B₂ t x y) a c := (Matrix.mul_apply).symm

end SEP

open SEP

/-- **The decomposition** from Claim A (`stmt_claimA`) and the kernel step (`stmt_kernel`). -/
theorem decomp_of (hA : stmt_claimA) (hC : stmt_kernel) : stmt_decomp := by
  intro K _ _ k k' P₁ P₂ B₁ B₂ hRQ g hg Pc₁ Pc₂ Bd₁ Bd₂ hCD Z₀ Z₁ Z₂ hP
  -- (1) `P Q° = D W`
  obtain ⟨W, hW⟩ := claimA_quad hA g hg Pc₁ Pc₂ Bd₁ Bd₂ hCD ![Z₀, Z₁, Z₂]
    ![Qcirc P₁ P₂ 1 0 0, Qcirc P₁ P₂ 0 1 0, Qcirc P₁ P₂ 0 0 1] fun t x y => by
      show Ccirc Pc₁ Pc₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * ((t • Z₀ + x • Z₁ + y • Z₂) *
        (t • Qcirc P₁ P₂ 1 0 0 + x • Qcirc P₁ P₂ 0 1 0 + y • Qcirc P₁ P₂ 0 0 1)) = 0
      rw [← Qcirc_lin, ← Matrix.mul_assoc]
      exact hP t x y
  have h1 : ∀ t x y : K, (t • Z₀ + x • Z₁ + y • Z₂) * Qcirc P₁ P₂ t x y =
      Dg Bd₁ Bd₂ g t x y * (t • W 0 + x • W 1 + y • W 2) := fun t x y => by
    rw [Qcirc_lin P₁ P₂ t x y]
    exact hW t x y
  -- (2) subtract `D (W₀ | 0)`
  obtain ⟨E₁, hE₁⟩ : ∃ E : Matrix (Fin k') ((Fin k ⊕ Fin k) ⊕ Fin k) K, E = Matrix.fromCols (W 0) 0 := ⟨_, rfl⟩
  obtain ⟨Wt₁, hWt₁⟩ : ∃ M : Matrix (Fin k') (Fin k ⊕ Fin k) K, M = W 1 - W 0 * P₁ := ⟨_, rfl⟩
  obtain ⟨Wt₂, hWt₂⟩ : ∃ M : Matrix (Fin k') (Fin k ⊕ Fin k) K, M = W 2 - W 0 * P₂ := ⟨_, rfl⟩
  have hE₁Q : ∀ t x y : K, E₁ * Qcirc P₁ P₂ t x y = W 0 * (t • 1 + x • P₁ + y • P₂) := fun t x y => by
    rw [hE₁, Qcirc, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
  have h2 : ∀ t x y : K, (t • Z₀ + x • Z₁ + y • Z₂ - Dg Bd₁ Bd₂ g t x y * E₁) * Qcirc P₁ P₂ t x y =
      Dg Bd₁ Bd₂ g t x y * (x • Wt₁ + y • Wt₂) := fun t x y => by
    rw [Matrix.sub_mul, h1, Matrix.mul_assoc, hE₁Q, ← Matrix.mul_sub, hWt₁, hWt₂]
    congr 1
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    module
  -- (3) the `t`-coefficient kills `(I; 0)`
  obtain ⟨Zt, hZt⟩ : ∃ M : Matrix ((Fin k' ⊕ Fin k') ⊕ Fin k') ((Fin k ⊕ Fin k) ⊕ Fin k) K,
      M = Z₀ - Dg Bd₁ Bd₂ g 1 0 0 * E₁ := ⟨_, rfl⟩
  have h3 : Zt.toCols₁ = 0 := by
    have e := h2 1 0 0
    simp only [one_smul, zero_smul, add_zero, Matrix.mul_zero] at e
    rw [← hZt, ← Matrix.fromCols_toCols Zt, Qcirc, Matrix.fromCols_mul_fromRows] at e
    simpa using e
  have hR100 : Rcirc B₁ B₂ 1 0 0 = Matrix.fromCols 0 1 := by
    simp [Rcirc]
  have hZ₀ : Z₀ = Dg Bd₁ Bd₂ g 1 0 0 * E₁ + Zt.toCols₂ * Rcirc B₁ B₂ 1 0 0 := by
    rw [hR100, Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one, ← h3, Matrix.fromCols_toCols, hZt]
    abel
  -- (4) subtract `Z_b R°`: `P̂ = x Ẑ₁ + y Ẑ₂`
  obtain ⟨Zh₁, hZh₁⟩ : ∃ M : Matrix ((Fin k' ⊕ Fin k') ⊕ Fin k') ((Fin k ⊕ Fin k) ⊕ Fin k) K,
      M = Z₁ - Dg Bd₁ Bd₂ g 0 1 0 * E₁ - Zt.toCols₂ * Rcirc B₁ B₂ 0 1 0 := ⟨_, rfl⟩
  obtain ⟨Zh₂, hZh₂⟩ : ∃ M : Matrix ((Fin k' ⊕ Fin k') ⊕ Fin k') ((Fin k ⊕ Fin k) ⊕ Fin k) K,
      M = Z₂ - Dg Bd₁ Bd₂ g 0 0 1 * E₁ - Zt.toCols₂ * Rcirc B₁ B₂ 0 0 1 := ⟨_, rfl⟩
  have h4a : ∀ t x y : K, t • Z₀ + x • Z₁ + y • Z₂ - Dg Bd₁ Bd₂ g t x y * E₁ - Zt.toCols₂ * Rcirc B₁ B₂ t x y =
      x • Zh₁ + y • Zh₂ := fun t x y => by
    rw [Dg_lin Bd₁ Bd₂ g t x y, Rcirc_lin B₁ B₂ t x y, hZ₀, hZh₁, hZh₂]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have h4 : ∀ t x y : K, (x • Zh₁ + y • Zh₂) * Qcirc P₁ P₂ t x y =
      Dg Bd₁ Bd₂ g t x y * (x • Wt₁ + y • Wt₂) := fun t x y => by
    rw [← h4a, Matrix.sub_mul, h2, Matrix.mul_assoc, hRQ, Matrix.mul_zero, sub_zero]
  -- (5) the kernel step
  obtain ⟨C₂, hC₁, hC₂⟩ := hC K k k' P₁ P₂ B₁ B₂ hRQ g hg Pc₁ Pc₂ Bd₁ Bd₂ hCD Zh₁ Zh₂ Wt₁ Wt₂ h4
  -- (6) subtract `D (0 | C₂)`; the rest is `A₂ R°`
  obtain ⟨E₂, hE₂⟩ : ∃ E : Matrix (Fin k') ((Fin k ⊕ Fin k) ⊕ Fin k) K, E = Matrix.fromCols 0 C₂ := ⟨_, rfl⟩
  have hE₂Q : ∀ t x y : K, E₂ * Qcirc P₁ P₂ t x y = x • Wt₁ + y • Wt₂ := fun t x y => by
    rw [hE₂, Qcirc, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add, hC₁, hC₂, ← Matrix.mul_smul,
      ← Matrix.mul_smul, ← Matrix.mul_add]
    congr 1
    ext i (j | j) <;> simp
  have h6 : ∀ t x y : K, (x • Zh₁ + y • Zh₂ - Dg Bd₁ Bd₂ g t x y * E₂) * Qcirc P₁ P₂ t x y = 0 := fun t x y => by
    rw [Matrix.sub_mul, h4, Matrix.mul_assoc, hE₂Q, sub_self]
  have hSl : ∀ t x y : K, t • -(Dg Bd₁ Bd₂ g 1 0 0 * E₂) + x • (Zh₁ - Dg Bd₁ Bd₂ g 0 1 0 * E₂) +
      y • (Zh₂ - Dg Bd₁ Bd₂ g 0 0 1 * E₂) = x • Zh₁ + y • Zh₂ - Dg Bd₁ Bd₂ g t x y * E₂ := fun t x y => by
    rw [Dg_lin Bd₁ Bd₂ g t x y]
    simp only [Matrix.add_mul, Matrix.smul_mul]
    module
  obtain ⟨A₂, hA₂⟩ := claimA_left hA P₁ P₂ B₁ B₂ hRQ
    ![-(Dg Bd₁ Bd₂ g 1 0 0 * E₂), Zh₁ - Dg Bd₁ Bd₂ g 0 1 0 * E₂, Zh₂ - Dg Bd₁ Bd₂ g 0 0 1 * E₂] fun t x y => by
      show (t • -(Dg Bd₁ Bd₂ g 1 0 0 * E₂) + x • (Zh₁ - Dg Bd₁ Bd₂ g 0 1 0 * E₂) +
        y • (Zh₂ - Dg Bd₁ Bd₂ g 0 0 1 * E₂)) * Qcirc P₁ P₂ t x y = 0
      rw [hSl]
      exact h6 t x y
  -- (7) unwinding
  refine ⟨Matrix.fromCols (W 0) C₂, A₂ + Zt.toCols₂, fun t x y => ?_⟩
  have e1 := h4a t x y
  have e2 : x • Zh₁ + y • Zh₂ - Dg Bd₁ Bd₂ g t x y * E₂ = A₂ * Rcirc B₁ B₂ t x y := (hSl t x y).symm.trans (hA₂ t x y)
  have hcols : Matrix.fromCols (W 0) C₂ = E₁ + E₂ := by
    rw [hE₁, hE₂]
    ext i (j | j) <;> simp
  show t • Z₀ + x • Z₁ + y • Z₂ = Dg Bd₁ Bd₂ g t x y * Matrix.fromCols (W 0) C₂ + (A₂ + Zt.toCols₂) * Rcirc B₁ B₂ t x y
  rw [hcols, Matrix.mul_add, Matrix.add_mul, ← e2]
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at e1
  rw [e1]
  abel

end Syz
end KDV
