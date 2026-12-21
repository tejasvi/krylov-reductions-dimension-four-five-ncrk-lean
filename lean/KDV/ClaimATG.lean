import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Exactness of `C(T) D(T) = 0` over `A[T]`, general shapes

Let `A` be a commutative ring and `J : Mat_{ι₁ × ι₂}(A)` injective. Over `A[T]` let `C(T) = (T + P | J)` and
`D(T) = (−J; T + B)` for constant matrices `P`, `B` over `A`, with `C(T) D(T) = 0`. Then every `z` with
`C(T) z = 0` is `D(T) w` (`exact_T'`).

By induction on a bound `N` for the `T`-degree of `z` (`exact_T`): the `T^{N+1}`-coefficient of `C z = 0` gives
`z_{N,1} = 0` for the top coefficient `z_N = (z_{N,1}, z_{N,2})`. Then `z − D (T^{N−1} z_{N,2})` has degree `< N`
and lies in `ker C`. For `N = 0` the coefficients give `z_{0,1} = 0` and `J z_{0,2} = 0`, so `z = 0`.
-/

namespace KDV.ClaimATG

open Matrix Polynomial

variable {A : Type} [CommRing A] {ι₁ ι₂ : Type}

/-- `C(T) = (T + P | J)`. -/
noncomputable def CT [DecidableEq ι₁] (Pm : Matrix ι₁ ι₁ A) (J : Matrix ι₁ ι₂ A) : Matrix ι₁ (ι₁ ⊕ ι₂) A[X] :=
  Matrix.fromCols ((X : A[X]) • (1 : Matrix ι₁ ι₁ A[X]) + Pm.map C) (J.map C)

/-- `D(T) = (−J; T + B)`. -/
noncomputable def DT [DecidableEq ι₂] (Bm : Matrix ι₂ ι₂ A) (J : Matrix ι₁ ι₂ A) : Matrix (ι₁ ⊕ ι₂) ι₂ A[X] :=
  Matrix.fromRows (-J.map C) ((X : A[X]) • (1 : Matrix ι₂ ι₂ A[X]) + Bm.map C)

/-- The vector of `T^j`-coefficients. -/
def cv {n : Type} (j : ℕ) (v : n → A[X]) : n → A := fun l => (v l).coeff j

section cv

variable {n : Type}

theorem cv_zero (j : ℕ) : cv j (0 : n → A[X]) = 0 := by
  funext l
  simp [cv]

theorem cv_add (j : ℕ) (v w : n → A[X]) : cv j (v + w) = cv j v + cv j w := by
  funext l
  simp [cv]

theorem cv_sub (j : ℕ) (v w : n → A[X]) : cv j (v - w) = cv j v - cv j w := by
  funext l
  simp [cv]

theorem cv_neg (j : ℕ) (v : n → A[X]) : cv j (-v) = -cv j v := by
  funext l
  simp [cv]

theorem cv_sumElim {n' : Type} (j : ℕ) (v : n → A[X]) (w : n' → A[X]) :
    cv j (Sum.elim v w) = Sum.elim (cv j v) (cv j w) := by
  funext l
  cases l <;> rfl

theorem cv_mapC_mulVec {m : Type} [Fintype n] (M : Matrix m n A) (v : n → A[X]) (j : ℕ) :
    cv j (M.map C *ᵥ v) = M *ᵥ cv j v := by
  funext i
  simp [cv, Matrix.mulVec, dotProduct, Polynomial.coeff_C_mul]

variable [Fintype n] [DecidableEq n]

theorem cv_XB_succ (Bm : Matrix n n A) (v : n → A[X]) (j : ℕ) :
    cv (j + 1) (((X : A[X]) • (1 : Matrix n n A[X]) + Bm.map C) *ᵥ v) = cv j v + Bm *ᵥ cv (j + 1) v := by
  rw [Matrix.add_mulVec, cv_add, cv_mapC_mulVec]
  congr 1
  funext i
  simp [cv, Matrix.smul_mulVec, Polynomial.coeff_X_mul]

theorem cv_XB_zero (Bm : Matrix n n A) (v : n → A[X]) :
    cv 0 (((X : A[X]) • (1 : Matrix n n A[X]) + Bm.map C) *ᵥ v) = Bm *ᵥ cv 0 v := by
  rw [Matrix.add_mulVec, cv_add, cv_mapC_mulVec]
  have h : cv 0 (((X : A[X]) • (1 : Matrix n n A[X])) *ᵥ v) = 0 := by
    funext i
    simp [cv, Matrix.smul_mulVec]
  rw [h, zero_add]

end cv

theorem CT_mulVec [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] (Pm : Matrix ι₁ ι₁ A) (J : Matrix ι₁ ι₂ A)
    (z : ι₁ ⊕ ι₂ → A[X]) :
    CT Pm J *ᵥ z = ((X : A[X]) • (1 : Matrix ι₁ ι₁ A[X]) + Pm.map C) *ᵥ (z ∘ Sum.inl) + J.map C *ᵥ (z ∘ Sum.inr) := by
  rw [CT, Matrix.fromCols_mulVec]

theorem DT_mulVec [Fintype ι₂] [DecidableEq ι₂] (Bm : Matrix ι₂ ι₂ A) (J : Matrix ι₁ ι₂ A) (w : ι₂ → A[X]) :
    DT Bm J *ᵥ w = Sum.elim (-(J.map C *ᵥ w)) (((X : A[X]) • (1 : Matrix ι₂ ι₂ A[X]) + Bm.map C) *ᵥ w) := by
  rw [DT, Matrix.fromRows_mulVec, Matrix.neg_mulVec]

theorem cv_CT_succ [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] (Pm : Matrix ι₁ ι₁ A) (J : Matrix ι₁ ι₂ A)
    (z : ι₁ ⊕ ι₂ → A[X]) (j : ℕ) :
    cv (j + 1) (CT Pm J *ᵥ z) =
      cv j z ∘ Sum.inl + Pm *ᵥ (cv (j + 1) z ∘ Sum.inl) + J *ᵥ (cv (j + 1) z ∘ Sum.inr) := by
  rw [CT_mulVec, cv_add, cv_XB_succ, cv_mapC_mulVec]
  rfl

theorem cv_CT_zero [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] (Pm : Matrix ι₁ ι₁ A) (J : Matrix ι₁ ι₂ A)
    (z : ι₁ ⊕ ι₂ → A[X]) :
    cv 0 (CT Pm J *ᵥ z) = Pm *ᵥ (cv 0 z ∘ Sum.inl) + J *ᵥ (cv 0 z ∘ Sum.inr) := by
  rw [CT_mulVec, cv_add, cv_XB_zero, cv_mapC_mulVec]
  rfl

theorem cv_DT_succ [Fintype ι₂] [DecidableEq ι₂] (Bm : Matrix ι₂ ι₂ A) (J : Matrix ι₁ ι₂ A) (w : ι₂ → A[X])
    (j : ℕ) :
    cv (j + 1) (DT Bm J *ᵥ w) = Sum.elim (-(J *ᵥ cv (j + 1) w)) (cv j w + Bm *ᵥ cv (j + 1) w) := by
  rw [DT_mulVec, cv_sumElim, cv_neg, cv_mapC_mulVec, cv_XB_succ]

/-- **Exactness** for `z` of `T`-degree `≤ N`. -/
theorem exact_T [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {J : Matrix ι₁ ι₂ A}
    (hJ : ∀ c, J *ᵥ c = 0 → c = 0) {Pm : Matrix ι₁ ι₁ A}
    {Bm : Matrix ι₂ ι₂ A} (hCD : CT Pm J * DT Bm J = 0) (N : ℕ) :
    ∀ z : ι₁ ⊕ ι₂ → A[X], (∀ n, N < n → cv n z = 0) → CT Pm J *ᵥ z = 0 → ∃ w, z = DT Bm J *ᵥ w := by
  induction N with
  | zero =>
    intro z hz hCz
    have h1 := congrArg (cv (0 + 1)) hCz
    rw [cv_CT_succ, hz (0 + 1) (by omega), cv_zero, Pi.zero_comp, Pi.zero_comp, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero, add_zero] at h1
    have h0 := congrArg (cv 0) hCz
    rw [cv_CT_zero, h1, Matrix.mulVec_zero, zero_add, cv_zero] at h0
    have h2 := hJ _ h0
    refine ⟨0, ?_⟩
    rw [Matrix.mulVec_zero]
    funext i
    ext n
    simp only [Pi.zero_apply, Polynomial.coeff_zero]
    cases n with
    | zero =>
      cases i with
      | inl i => exact congrFun h1 i
      | inr i => exact congrFun h2 i
    | succ n => exact congrFun (hz (n + 1) (by omega)) i
  | succ N ih =>
    intro z hz hCz
    have htop := congrArg (cv (N + 1 + 1)) hCz
    rw [cv_CT_succ, hz (N + 1 + 1) (by omega), cv_zero, Pi.zero_comp, Pi.zero_comp, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero, add_zero] at htop
    set v : ι₂ → A := cv (N + 1) z ∘ Sum.inr with hv
    set u : ι₂ → A[X] := fun i => Polynomial.monomial N (v i) with hu
    have hcu : ∀ n, cv n u = if n = N then v else 0 := by
      intro n
      funext i
      by_cases h : n = N
      · rw [h]
        simp [cv, hu]
      · simp [cv, hu, Polynomial.coeff_monomial, h, Ne.symm h]
    have hCz' : CT Pm J *ᵥ (z - DT Bm J *ᵥ u) = 0 := by
      rw [Matrix.mulVec_sub, hCz, Matrix.mulVec_mulVec, hCD, Matrix.zero_mulVec, sub_zero]
    have hz' : ∀ n, N < n → cv n (z - DT Bm J *ᵥ u) = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm1 : m + 1 ≠ N := by omega
      rw [cv_sub, cv_DT_succ, hcu (m + 1), hcu m, ite_eq_right hm1]
      simp only [Matrix.mulVec_zero, add_zero, neg_zero]
      by_cases hm : m = N
      · rw [hm, ite_eq_left rfl]
        funext i
        cases i with
        | inl i =>
          have h5 := congrFun htop i
          simp only [Function.comp_apply, Pi.zero_apply] at h5
          simp [h5]
        | inr i => simp [hv]
      · rw [ite_eq_right hm, hz (m + 1) (by omega)]
        funext i
        cases i <;> simp
    obtain ⟨w', hw'⟩ := ih _ hz' hCz'
    refine ⟨w' + u, ?_⟩
    rw [Matrix.mulVec_add, ← hw', sub_add_cancel]

/-- **Exactness**: `ker C(T) = im D(T)` over `A[T]`. -/
theorem exact_T' [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {J : Matrix ι₁ ι₂ A}
    (hJ : ∀ c, J *ᵥ c = 0 → c = 0) {Pm : Matrix ι₁ ι₁ A}
    {Bm : Matrix ι₂ ι₂ A} (hCD : CT Pm J * DT Bm J = 0) (z : ι₁ ⊕ ι₂ → A[X]) (hCz : CT Pm J *ᵥ z = 0) :
    ∃ w, z = DT Bm J *ᵥ w := by
  refine exact_T hJ hCD (Finset.univ.sup fun i => (z i).natDegree) z (fun n hn => ?_) hCz
  funext i
  have hi : (z i).natDegree ≤ Finset.univ.sup fun i => (z i).natDegree :=
    Finset.le_sup (f := fun i => (z i).natDegree) (Finset.mem_univ i)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end KDV.ClaimATG
