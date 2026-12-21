import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Linear forms in three variables: three algebraic facts

Linear forms in `p = (t, x, y)` are written `a ⬝ᵥ p` for coefficient vectors `a ∈ K³`, and vectors of linear forms
`R p` for coefficient matrices `R`.

* `quad_left_ker`: if `pᵀ A p = 0` for all `p`, then `A` is alternating and has a nonzero left kernel vector `c`
  (for `A = [[0, a, b], [−a, 0, d], [−b, −d, 0]]`, `c = (d, −b, a)`); hence (`left_ker_of_quad`) if `R` is
  invertible and `(R p) · (V p) = 0` for all `p`, then `cᵀ V = 0` for some `c ≠ 0`: three independent linear forms
  `R p` force `V p = Alt₃(R p) c'`, whose entries satisfy a linear relation.
* `lin_mul_eq_zero`: a product of two linear forms vanishing at every point has a zero factor (a vector space is
  not the union of two proper subspaces). Hence (`rank_one_case`) `(ℓ · p) c` against `R p` forces `cᵀ R = 0`.
* `ufd_deg1`: for independent linear forms `x', y'` and linear forms `a, b` with `x' b = y' a` identically,
  `a = c x'` and `b = c y'` for a constant `c` (evaluate the polarization at a dual pair `e, f` of `x', y'`).
-/

namespace KDV.R9Alg

open Matrix

variable {K : Type} [Field K]

/-! ### Alternating forms -/

theorem mulVec_single_apply (A : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    (A *ᵥ Pi.single j (1 : K)) i = A i j := by
  simp only [Matrix.mulVec, dotProduct_single, mul_one]

theorem quad_alt (A : Matrix (Fin 3) (Fin 3) K) (h : ∀ q : Fin 3 → K, q ⬝ᵥ (A *ᵥ q) = 0) :
    (∀ i, A i i = 0) ∧ ∀ i j, A i j + A j i = 0 := by
  have hd : ∀ i, A i i = 0 := by
    intro i
    have := h (Pi.single i 1)
    rwa [single_dotProduct, mulVec_single_apply, one_mul] at this
  refine ⟨hd, fun i j => ?_⟩
  have := h (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_apply, one_mul,
    hd] at this
  linear_combination this

/-- An alternating `3 × 3` form has a nonzero left kernel vector. -/
theorem quad_left_ker (A : Matrix (Fin 3) (Fin 3) K) (h : ∀ q : Fin 3 → K, q ⬝ᵥ (A *ᵥ q) = 0) :
    ∃ c : Fin 3 → K, c ≠ 0 ∧ c ᵥ* A = 0 := by
  obtain ⟨hd, ho⟩ := quad_alt A h
  by_cases hA : A 1 2 = 0 ∧ A 0 2 = 0 ∧ A 0 1 = 0
  · obtain ⟨h12, h02, h01⟩ := hA
    have h21 : A 2 1 = 0 := by linear_combination ho 1 2 - h12
    have h20 : A 2 0 = 0 := by linear_combination ho 0 2 - h02
    have h10 : A 1 0 = 0 := by linear_combination ho 0 1 - h01
    refine ⟨![1, 0, 0], fun hc => by simpa using congrFun hc 0, ?_⟩
    funext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hd, h01, h02, h12, h10, h20, h21]
  · refine ⟨![A 1 2, -A 0 2, A 0 1], fun hc => hA ?_, ?_⟩
    · have e0 := congrFun hc 0
      have e1 := congrFun hc 1
      have e2 := congrFun hc 2
      simp at e0 e1 e2
      exact ⟨e0, e1, e2⟩
    · have h10 : A 1 0 = -A 0 1 := by linear_combination ho 0 1
      have h20 : A 2 0 = -A 0 2 := by linear_combination ho 0 2
      have h21 : A 2 1 = -A 1 2 := by linear_combination ho 1 2
      funext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hd, h10, h20, h21] <;> ring

/-- **Three independent linear forms**: if `R` is invertible and `(R p) · (V p) = 0` for all `p`, the entries of
`V p` satisfy a nonzero constant linear relation. -/
theorem left_ker_of_quad (R V : Matrix (Fin 3) (Fin 3) K) (hR : IsUnit R.det)
    (h : ∀ p : Fin 3 → K, (R *ᵥ p) ⬝ᵥ (V *ᵥ p) = 0) : ∃ c : Fin 3 → K, c ≠ 0 ∧ c ᵥ* V = 0 := by
  have hA : ∀ q : Fin 3 → K, q ⬝ᵥ ((V * R⁻¹) *ᵥ q) = 0 := by
    intro q
    have := h (R⁻¹ *ᵥ q)
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR, Matrix.one_mulVec, Matrix.mulVec_mulVec] at this
  obtain ⟨c, hc, hcA⟩ := quad_left_ker _ hA
  refine ⟨c, hc, ?_⟩
  have e : V = V * R⁻¹ * R := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one]
  rw [e, ← Matrix.vecMul_vecMul, hcA, Matrix.zero_vecMul]

/-! ### Products of linear forms -/

theorem exists_dot_ne (ℓ : Fin 3 → K) (hℓ : ℓ ≠ 0) : ∃ p : Fin 3 → K, ℓ ⬝ᵥ p ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hℓ
  exact ⟨Pi.single i 1, by simpa [dotProduct_single] using hi⟩

/-- A product of two linear forms vanishing everywhere has a zero factor. -/
theorem lin_mul_eq_zero (ℓ m : Fin 3 → K) (h : ∀ p : Fin 3 → K, (ℓ ⬝ᵥ p) * (m ⬝ᵥ p) = 0) : ℓ = 0 ∨ m = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hℓ, hm⟩ := hne
  obtain ⟨p₁, hp₁⟩ := exists_dot_ne ℓ hℓ
  obtain ⟨p₂, hp₂⟩ := exists_dot_ne m hm
  have hm1 : m ⬝ᵥ p₁ = 0 := (mul_eq_zero.mp (h p₁)).resolve_left hp₁
  have hl2 : ℓ ⬝ᵥ p₂ = 0 := (mul_eq_zero.mp (h p₂)).resolve_right hp₂
  have h3 := h (p₁ + p₂)
  rw [dotProduct_add, dotProduct_add, hm1, hl2, add_zero, zero_add] at h3
  exact (mul_ne_zero hp₁ hp₂) h3

/-- **Rank one**: if `(ℓ · p)((cᵀ R) · p) = 0` for all `p` and `ℓ ≠ 0`, then `cᵀ R = 0`. -/
theorem rank_one_case (ℓ c : Fin 3 → K) (R : Matrix (Fin 3) (Fin 3) K) (hℓ : ℓ ≠ 0)
    (h : ∀ p : Fin 3 → K, (R *ᵥ p) ⬝ᵥ ((ℓ ⬝ᵥ p) • c) = 0) : c ᵥ* R = 0 := by
  refine (lin_mul_eq_zero ℓ (c ᵥ* R) fun p => ?_).resolve_left hℓ
  have := h p
  rw [dotProduct_smul, smul_eq_mul] at this
  rw [← Matrix.dotProduct_mulVec, dotProduct_comm c]
  exact this

/-! ### The degree-one divisibility step -/

/-- A dual pair `e, f` of two independent linear forms `x', y'`. -/
theorem exists_dual (x' y' : Fin 3 → K) (hli : LinearIndependent K ![x', y']) :
    ∃ e f : Fin 3 → K, x' ⬝ᵥ e = 1 ∧ y' ⬝ᵥ e = 0 ∧ x' ⬝ᵥ f = 0 ∧ y' ⬝ᵥ f = 1 := by
  let M : Matrix (Fin 2) (Fin 3) K := Matrix.of ![x', y']
  have hrank : M.rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have h1 := finrank_span_eq_card hli
    rw [Fintype.card_fin] at h1
    exact h1
  have htop : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrank)
  obtain ⟨e, he⟩ : ![(1 : K), 0] ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ : ![(0 : K), 1] ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
  have he0 := congrFun he 0
  have he1 := congrFun he 1
  have hf0 := congrFun hf 0
  have hf1 := congrFun hf 1
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, M, Matrix.of_apply] at he0 he1 hf0 hf1
  exact ⟨e, f, by simpa using he0, by simpa using he1, by simpa using hf0, by simpa using hf1⟩

/-- **Degree-one divisibility**: `x' b = y' a` identically, with `x', y'` independent, gives `a = c x'`,
`b = c y'`. -/
theorem ufd_deg1 (x' y' a b : Fin 3 → K) (hli : LinearIndependent K ![x', y'])
    (h : ∀ p : Fin 3 → K, (x' ⬝ᵥ p) * (b ⬝ᵥ p) = (y' ⬝ᵥ p) * (a ⬝ᵥ p)) :
    ∃ c : K, a = c • x' ∧ b = c • y' := by
  obtain ⟨e, f, hxe, hye, hxf, hyf⟩ := exists_dual x' y' hli
  have hBe : b ⬝ᵥ e = 0 := by
    have := h e
    rw [hxe, hye, one_mul, zero_mul] at this
    exact this
  have hAf : a ⬝ᵥ f = 0 := by
    have := h f
    rw [hxf, hyf, one_mul, zero_mul] at this
    exact this.symm
  have hBf : b ⬝ᵥ f = a ⬝ᵥ e := by
    have := h (e + f)
    simp only [dotProduct_add, hxe, hye, hxf, hyf, hBe, hAf] at this
    linear_combination this
  refine ⟨a ⬝ᵥ e, ?_, ?_⟩
  · funext j
    have h1 := h (f + Pi.single j 1)
    have h2 := h (Pi.single j 1)
    simp only [dotProduct_add, dotProduct_single, mul_one, hxf, hyf, hAf, hBf] at h1 h2
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination -h1 + h2
  · funext j
    have h1 := h (e + Pi.single j 1)
    have h2 := h (Pi.single j 1)
    simp only [dotProduct_add, dotProduct_single, mul_one, hxe, hye, hBe] at h1 h2
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination h1 - h2

end KDV.R9Alg
