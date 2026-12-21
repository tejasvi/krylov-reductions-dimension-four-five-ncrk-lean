import KDV.Spec4
import MLNC.Popcount
import MLNC.PopcountF
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Generic pencils over `K(x, y)`

For the Krylov loop we work over the generic field `K(x, y) = Frac K[x, y]` (`GF K`). A pair of constant matrices
`M₁, M₂` gives the generic pencil `x M₁ + y M₂` (`gen`), the image of the polynomial pencil `genP` over `K[x, y]`.

* `gen` is compatible with constant products, rows, blocks, reindexing and block diagonals; `gen M₁ M₂ = 0` forces
  `M₁ = M₂ = 0` (`gen_eq_zero`).
* A polynomial matrix vanishing at every point of `K²` vanishes (`eq_zero_of_eval`, `K` infinite).
* Specialization does not increase rank (`rank_eval_le`); a generic matrix of full column rank is injective
  (`eq_zero_of_mulVec_eq_zero`).
* The generic right-singular block `x Lx + y Ly` (`ε × (ε + 1)`) has a right inverse: its first `ε` columns form an
  upper triangular matrix with diagonal `x ≠ 0` (`exists_rightInv_L`); so does a block diagonal of such blocks.
* The base change `X ⊗ K(x, y)` of a constant subspace `X` (`bcSp`), described in adapted coordinates.
-/

namespace KDV
namespace Krylov

open Matrix Module MLNC

/-- The generic field `K(x, y)`. -/
abbrev GF (K : Type) [Field K] := FractionRing (MvPolynomial (Fin 2) K)

variable {K : Type} [Field K]

/-- The constants `K → K(x, y)`. -/
noncomputable def cst (K : Type) [Field K] : K →+* GF K :=
  (algebraMap (MvPolynomial (Fin 2) K) (GF K)).comp MvPolynomial.C

/-- The variable `x`. -/
noncomputable def xg (K : Type) [Field K] : GF K := algebraMap (MvPolynomial (Fin 2) K) (GF K) (MvPolynomial.X 0)

/-- The variable `y`. -/
noncomputable def yg (K : Type) [Field K] : GF K := algebraMap (MvPolynomial (Fin 2) K) (GF K) (MvPolynomial.X 1)

/-- The polynomial pencil `x M₁ + y M₂` over `K[x, y]`. -/
noncomputable def genP {m n : Type} (M₁ M₂ : Matrix m n K) : Matrix m n (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) • M₁.map MvPolynomial.C +
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) • M₂.map MvPolynomial.C

/-- The generic pencil `x M₁ + y M₂` over `K(x, y)`. -/
noncomputable def gen {m n : Type} (M₁ M₂ : Matrix m n K) : Matrix m n (GF K) :=
  xg K • M₁.map (cst K) + yg K • M₂.map (cst K)

theorem gen_eq_map {m n : Type} (M₁ M₂ : Matrix m n K) :
    gen M₁ M₂ = (genP M₁ M₂).map (algebraMap (MvPolynomial (Fin 2) K) (GF K)) := by
  ext i j
  simp [gen, genP, cst, xg, yg, Algebra.smul_def]

theorem eval_genP {m n : Type} (pt : Fin 2 → K) (M₁ M₂ : Matrix m n K) :
    (genP M₁ M₂).map (MvPolynomial.eval pt) = pt 0 • M₁ + pt 1 • M₂ := by
  ext i j
  simp [genP, mul_comm]

/-! ### Compatibilities -/

theorem gen_mul_left {l m n : Type} [Fintype m] (A : Matrix l m K) (M₁ M₂ : Matrix m n K) :
    gen (A * M₁) (A * M₂) = A.map (cst K) * gen M₁ M₂ := by
  simp only [gen, Matrix.map_mul, Matrix.mul_add, Matrix.mul_smul]

theorem gen_mul_right {m n o : Type} [Fintype n] (M₁ M₂ : Matrix m n K) (B : Matrix n o K) :
    gen (M₁ * B) (M₂ * B) = gen M₁ M₂ * B.map (cst K) := by
  simp only [gen, Matrix.map_mul, Matrix.add_mul, Matrix.smul_mul]

theorem gen_zero {m n : Type} : gen (0 : Matrix m n K) 0 = 0 := by
  simp [gen]

theorem gen_fromRows {m₁ m₂ n : Type} (A₁ B₁ : Matrix m₁ n K) (A₂ B₂ : Matrix m₂ n K) :
    gen (Matrix.fromRows A₁ A₂) (Matrix.fromRows B₁ B₂) = Matrix.fromRows (gen A₁ B₁) (gen A₂ B₂) := by
  ext (i | i) j <;> simp [gen]

theorem gen_fromBlocks {m₁ m₂ n₁ n₂ : Type} (A₁ B₁ : Matrix m₁ n₁ K) (C₁ D₁ : Matrix m₁ n₂ K)
    (A₂ B₂ : Matrix m₂ n₁ K) (C₂ D₂ : Matrix m₂ n₂ K) :
    gen (Matrix.fromBlocks A₁ C₁ A₂ C₂) (Matrix.fromBlocks B₁ D₁ B₂ D₂) =
      Matrix.fromBlocks (gen A₁ B₁) (gen C₁ D₁) (gen A₂ B₂) (gen C₂ D₂) := by
  ext (i | i) (j | j) <;> simp [gen]

theorem gen_submatrix {m n m' n' : Type} (M₁ M₂ : Matrix m n K) (f : m' → m) (g : n' → n) :
    gen (M₁.submatrix f g) (M₂.submatrix f g) = (gen M₁ M₂).submatrix f g := by
  ext i j
  simp [gen]

theorem gen_blockDiagonal' {o : Type} {m' n' : o → Type} [DecidableEq o] (M₁ M₂ : ∀ i, Matrix (m' i) (n' i) K) :
    gen (Matrix.blockDiagonal' M₁) (Matrix.blockDiagonal' M₂) =
      Matrix.blockDiagonal' fun i => gen (M₁ i) (M₂ i) := by
  ext ⟨k, i⟩ ⟨k', j⟩
  by_cases h : k = k'
  · subst h
    simp [gen]
  · simp [gen, Matrix.blockDiagonal'_apply_ne _ _ _ h]

theorem gen_eq_zero {m n : Type} {M₁ M₂ : Matrix m n K} (h : gen M₁ M₂ = 0) : M₁ = 0 ∧ M₂ = 0 := by
  have hP : genP M₁ M₂ = 0 := by
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (congrFun h i) j
    rw [gen_eq_map] at h1
    exact (IsFractionRing.injective (MvPolynomial (Fin 2) K) (GF K)) (by simpa using h1)
  have e1 := eval_genP ![1, 0] M₁ M₂
  have e2 := eval_genP ![0, 1] M₁ M₂
  rw [hP] at e1 e2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero, zero_add] at e1 e2
  exact ⟨e1.symm, e2.symm⟩

/-! ### Polynomial identities and ranks -/

theorem eq_zero_of_eval [Infinite K] {m n : Type} (Z : Matrix m n (MvPolynomial (Fin 2) K))
    (h : ∀ pt : Fin 2 → K, Z.map (MvPolynomial.eval pt) = 0) : Z = 0 := by
  refine Matrix.ext fun i j => ?_
  refine MvPolynomial.funext (R := K) (σ := Fin 2) fun pt => ?_
  have := congrFun (congrFun (h pt) i) j
  simpa using this

/-- **Specialization does not increase rank.** -/
theorem rank_eval_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (pt : Fin 2 → K)
    (M₁ M₂ : Matrix m n K) : (pt 0 • M₁ + pt 1 • M₂).rank ≤ (gen M₁ M₂).rank := by
  rw [← eval_genP, gen_eq_map]
  exact Popcount.rank_map_le (MvPolynomial.eval pt) _

theorem eq_zero_of_mulVec_eq_zero {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n] (G : Matrix m n F)
    (h : Fintype.card n ≤ G.rank) {v : n → F} (hv : G *ᵥ v = 0) : v = 0 := by
  have k1 := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at k1
  have e : G.rank = finrank F (LinearMap.range G.mulVecLin) := rfl
  have hker : finrank F (LinearMap.ker G.mulVecLin) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at hker
  have hmem : v ∈ LinearMap.ker G.mulVecLin := hv
  rwa [hker, Submodule.mem_bot] at hmem

/-! ### Right-singular blocks -/

theorem xg_ne_zero : xg K ≠ 0 := by
  unfold xg
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact MvPolynomial.X_ne_zero 0

/-- **The generic block `x Lx + y Ly` has a right inverse.** -/
theorem exists_rightInv_L (ε : ℕ) :
    ∃ H : Matrix (Fin (ε + 1)) (Fin ε) (GF K), gen (LBx ε (K := K)) (LBy ε (K := K)) * H = 1 := by
  let T : Matrix (Fin ε) (Fin ε) (GF K) := (gen (LBx ε (K := K)) (LBy ε (K := K))).submatrix id Fin.castSucc
  have hT : T.IsUpperTriangular := by
    intro i j hij
    simp only [T, gen, LBx, LBy, Matrix.submatrix_apply, id, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Fin.val_castSucc]
    have h1 : ¬ (j.val = i.val) := by
      have : j.val < i.val := hij
      omega
    have h2 : ¬ (j.val = i.val + 1) := by
      have : j.val < i.val := hij
      omega
    simp [h1, h2]
  have hdet : T.det = xg K ^ ε := by
    rw [Matrix.det_of_isUpperTriangular hT]
    simp [T, gen, LBx, LBy]
  have hu : IsUnit T.det := by
    rw [hdet]
    exact (isUnit_iff_ne_zero.mpr xg_ne_zero).pow ε
  refine ⟨Matrix.of fun j i => if h : j.val < ε then T⁻¹ ⟨j.val, h⟩ i else 0, ?_⟩
  have hTT := Matrix.mul_nonsing_inv T hu
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_irrefl, dite_false,
    mul_zero, add_zero]
  rw [← hTT, Matrix.mul_apply]
  rfl

theorem exists_rightInv_blockL {k : ℕ} (ε : Fin k → ℕ) :
    ∃ H : Matrix (Σ i, Fin (ε i + 1)) (Σ i, Fin (ε i)) (GF K),
      Matrix.blockDiagonal' (fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))) * H = 1 := by
  choose H hH using fun i => exists_rightInv_L (K := K) (ε i)
  refine ⟨Matrix.blockDiagonal' H, ?_⟩
  rw [← Matrix.blockDiagonal'_mul]
  simp only [hH]
  exact Matrix.blockDiagonal'_one

/-! ### Base change of constant subspaces -/

/-- `X ⊗ K(x, y)` for a constant subspace `X ⊆ K^n`. -/
noncomputable def bcSp {n : Type} (X : Submodule K (n → K)) : Submodule (GF K) (n → GF K) :=
  Submodule.span (GF K) ((fun v : n → K => fun i => cst K (v i)) '' X)

theorem cst_mulVec {m n : Type} [Fintype n] (M : Matrix m n K) (v : n → K) :
    M.map (cst K) *ᵥ (fun i => cst K (v i)) = fun i => cst K ((M *ᵥ v) i) := by
  funext i
  rw [RingHom.map_mulVec]
  rfl

theorem mem_bcSp_of {n : Type} {X : Submodule K (n → K)} (v : n → K) (hv : v ∈ X) :
    (fun i => cst K (v i)) ∈ bcSp X :=
  Submodule.subset_span ⟨v, hv, rfl⟩

/-- In adapted coordinates `(E₁, E₂, T₁, T₂)` of `X`, members `w` of `X ⊗ K(x, y)` satisfy `T₂ w = 0` and
`E₁ T₁ w = w`. -/
theorem bcSp_coords {n p p' : Type} [Fintype n] [DecidableEq n] [Fintype p] [Fintype p'] {X : Submodule K (n → K)}
    {E₁ : Matrix n p K} {E₂ : Matrix n p' K} {T₁ : Matrix p n K} {T₂ : Matrix p' n K}
    (hE : E₁ * T₁ + E₂ * T₂ = 1) (hV : ∀ v ∈ X, T₂ *ᵥ v = 0) {w : n → GF K} (hw : w ∈ bcSp X) :
    T₂.map (cst K) *ᵥ w = 0 ∧ E₁.map (cst K) *ᵥ (T₁.map (cst K) *ᵥ w) = w := by
  have h0 : T₂.map (cst K) *ᵥ w = 0 := by
    have hle : bcSp X ≤ LinearMap.ker (T₂.map (cst K)).mulVecLin := by
      unfold bcSp
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      show T₂.map (cst K) *ᵥ (fun i => cst K (v i)) = 0
      rw [cst_mulVec, hV v hv]
      funext i
      simp
    exact hle hw
  refine ⟨h0, ?_⟩
  have hE' : E₁.map (cst K) * T₁.map (cst K) + E₂.map (cst K) * T₂.map (cst K) = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), hE,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h := congrArg (· *ᵥ w) hE'
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, add_zero,
    Matrix.one_mulVec] at h
  exact h

end Krylov
end KDV
