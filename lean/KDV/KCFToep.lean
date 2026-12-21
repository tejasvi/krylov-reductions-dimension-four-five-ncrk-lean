import KDV.SpecK
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The block-Toeplitz matrix of a pencil: kernel equations, strict equivalence, shifts

For `v : Fin (d + 1) × Fin s → K` let `v_j = v(j, ·)` and let `cf v : ℕ → K^s` be the coefficient sequence
`j ↦ v_j`, extended by zero for `j > d`. Then:

* `toep_mulVec_eq_zero_iff`: `toep d M₁ M₂ v = 0` iff `M₁ v₀ = 0`, `M₂ v_j + M₁ v_{j+1} = 0` (`j < d`) and
  `M₂ v_d = 0`; equivalently (`toep_mulVec_eq_zero_iff_cf`) `M₁ v₀ = 0` and `M₂ v_j + M₁ v_{j+1} = 0` for all
  `j ∈ ℕ`, in terms of `cf v`;
* `toep_eq_kron`, `toep_mul_equiv`: `toep d M₁ M₂ = S₀ ⊗ M₁ + S₁ ⊗ M₂` for the shift matrices `S₀, S₁`, so
  `toep d (U M₁ V) (U M₂ V) = (1 ⊗ U) toep d M₁ M₂ (1 ⊗ V)`; for invertible `U` the kernel of the left side is the
  preimage of the kernel of `toep d M₁ M₂` under `1 ⊗ V` (`toep_equiv_eq_zero_iff`), and for invertible `U, V`
  the vanishing of the kernel in degree `d` is invariant (`ker_zero_iff`, `min_iff`);
* shifts: the kernel condition depends only on the coefficient sequence (`toep_iff_of_cf_eq`), so appending a zero
  coefficient (`shiftX`, multiplication by `x`) or prepending one (`shiftY`, multiplication by `y`) preserves it,
  and so does dropping a zero trailing (`dropLast`) or leading (`dropFirst`) coefficient;
* for a nonzero kernel vector of minimal degree `ε`, the coefficients `v_ε` and `v₀` are nonzero
  (`cf_deg_ne_zero`, `cf_zero_ne_zero`).
-/

namespace KDV.KCFToep

open Matrix Module
open scoped Kronecker

variable {K : Type} [Field K] {m s : ℕ}

/-! ### Coefficient sequences -/

/-- The coefficient sequence `j ↦ v_j` of `v`, extended by zero beyond the degree. -/
def cf {d : ℕ} (v : Fin (d + 1) × Fin s → K) (j : ℕ) : Fin s → K :=
  fun b => if h : j < d + 1 then v (⟨j, h⟩, b) else 0

theorem cf_fin {d : ℕ} (v : Fin (d + 1) × Fin s → K) (j : Fin (d + 1)) : cf v j = fun b => v (j, b) := by
  funext b
  simp [cf, j.isLt]

theorem cf_castSucc {d : ℕ} (v : Fin (d + 1) × Fin s → K) (j : Fin d) :
    cf v j = fun b => v (j.castSucc, b) := by
  rw [← Fin.val_castSucc j, cf_fin]

theorem cf_succ {d : ℕ} (v : Fin (d + 1) × Fin s → K) (j : Fin d) :
    cf v ((j : ℕ) + 1) = fun b => v (j.succ, b) := by
  rw [← Fin.val_succ j, cf_fin]

theorem cf_ge {d : ℕ} (v : Fin (d + 1) × Fin s → K) {j : ℕ} (hj : d + 1 ≤ j) : cf v j = 0 := by
  funext b
  have h : ¬ j < d + 1 := by omega
  simp [cf, h]

theorem cf_zero {d : ℕ} (j : ℕ) : cf (0 : Fin (d + 1) × Fin s → K) j = 0 := by
  funext b
  simp [cf]

/-- A coefficient vector is determined by its coefficient sequence. -/
theorem ext_cf {d : ℕ} {v w : Fin (d + 1) × Fin s → K} (h : ∀ j : ℕ, cf v j = cf w j) : v = w := by
  funext ⟨j, b⟩
  have := congrFun (h j) b
  simp only [cf_fin] at this
  exact this

theorem eq_zero_iff_cf {d : ℕ} (v : Fin (d + 1) × Fin s → K) : v = 0 ↔ ∀ j : ℕ, cf v j = 0 := by
  constructor
  · rintro rfl j
    exact cf_zero j
  · intro h
    exact ext_cf fun j => by rw [h j, cf_zero]

/-- The coefficient sequence of the vector with coefficients `f 0, …, f d`, when `f` vanishes beyond `d`. -/
theorem cf_ofSeq {d : ℕ} (f : ℕ → Fin s → K) (hf : ∀ j, d + 1 ≤ j → f j = 0) (j : ℕ) :
    cf (fun p : Fin (d + 1) × Fin s => f p.1 p.2) j = f j := by
  funext b
  by_cases h : j < d + 1
  · simp [cf, h]
  · simp [cf, h, hf j (by omega)]

/-! ### The kernel equations -/

theorem toep_mulVec_apply {d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (d + 1) × Fin s → K)
    (i : Fin (d + 2)) (a : Fin m) :
    (toep d M₁ M₂ *ᵥ v) (i, a) = ∑ j : Fin (d + 1), (if (i : ℕ) = j then (M₁ *ᵥ cf v j) a
      else if (i : ℕ) = j + 1 then (M₂ *ᵥ cf v j) a else 0) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cf_fin]
  simp only [toep, Matrix.of_apply]
  split_ifs <;> simp

theorem sum_ite_val {n : ℕ} (k : ℕ) (f : ℕ → K) (hf : ∀ j, n ≤ j → f j = 0) :
    (∑ j : Fin n, if k = (j : ℕ) then f j else 0) = f k := by
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have h : k ≠ (j : ℕ) := fun e => hj (Fin.ext e.symm)
      simp [h]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hf k (by omega)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : k ≠ (j : ℕ) := by
      have := j.isLt
      omega
    simp [h]

/-- Row block `0` of `toep d M₁ M₂ v` is `M₁ v₀`. -/
theorem toep_mulVec_zero {d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (d + 1) × Fin s → K) (a : Fin m) :
    (toep d M₁ M₂ *ᵥ v) (0, a) = (M₁ *ᵥ cf v 0) a := by
  have h0 : ((0 : Fin (d + 2)) : ℕ) = 0 := by simp
  rw [toep_mulVec_apply, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp
  · intro j _
    have h1 : ¬ ((0 : Fin (d + 2)) : ℕ) = ((j.succ : Fin (d + 1)) : ℕ) := by
      rw [h0, Fin.val_succ]
      omega
    have h2 : ¬ ((0 : Fin (d + 2)) : ℕ) = ((j.succ : Fin (d + 1)) : ℕ) + 1 := by
      rw [h0, Fin.val_succ]
      omega
    simp only [h1, h2, ↓reduceIte]

/-- Row block `k + 1` of `toep d M₁ M₂ v` is `M₂ v_k + M₁ v_{k+1}`. -/
theorem toep_mulVec_succ {d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (d + 1) × Fin s → K)
    (k : Fin (d + 1)) (a : Fin m) :
    (toep d M₁ M₂ *ᵥ v) (k.succ, a) = (M₂ *ᵥ cf v k) a + (M₁ *ᵥ cf v ((k : ℕ) + 1)) a := by
  rw [toep_mulVec_apply]
  have e : ∀ j : Fin (d + 1), (if ((k.succ : Fin (d + 2)) : ℕ) = j then (M₁ *ᵥ cf v j) a
      else if ((k.succ : Fin (d + 2)) : ℕ) = j + 1 then (M₂ *ᵥ cf v j) a else 0) =
      (if (k : ℕ) = j then (M₂ *ᵥ cf v j) a else 0) +
        (if (k : ℕ) + 1 = j then (M₁ *ᵥ cf v j) a else 0) := by
    intro j
    rw [Fin.val_succ]
    split_ifs <;> first | omega | simp
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib,
    sum_ite_val (k : ℕ) (fun j => (M₂ *ᵥ cf v j) a) ?_, sum_ite_val ((k : ℕ) + 1) (fun j => (M₁ *ᵥ cf v j) a) ?_]
  · intro j hj
    simp only [cf_ge v hj, Matrix.mulVec_zero, Pi.zero_apply]
  · intro j hj
    simp only [cf_ge v hj, Matrix.mulVec_zero, Pi.zero_apply]

/-- **Kernel equations** in terms of the coefficient sequence: `M₁ v₀ = 0` and `M₂ v_j + M₁ v_{j+1} = 0`
for all `j`. -/
theorem toep_mulVec_eq_zero_iff_cf {d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (d + 1) × Fin s → K) :
    toep d M₁ M₂ *ᵥ v = 0 ↔ M₁ *ᵥ cf v 0 = 0 ∧ ∀ j : ℕ, M₂ *ᵥ cf v j + M₁ *ᵥ cf v (j + 1) = 0 := by
  constructor
  · intro h
    refine ⟨funext fun a => ?_, fun j => ?_⟩
    · have := congrFun h (0, a)
      rw [toep_mulVec_zero] at this
      exact this
    · by_cases hj : j < d + 1
      · funext a
        have := congrFun h ((⟨j, hj⟩ : Fin (d + 1)).succ, a)
        rw [toep_mulVec_succ] at this
        simpa using this
      · rw [cf_ge v (j := j) (by omega), cf_ge v (j := j + 1) (by omega), Matrix.mulVec_zero,
          Matrix.mulVec_zero, add_zero]
  · rintro ⟨h0, hs⟩
    funext ⟨i, a⟩
    have hi2 := i.isLt
    by_cases hi : (i : ℕ) = 0
    · have hi' : i = 0 := Fin.ext (by rw [hi]; simp)
      subst hi'
      simp only [toep_mulVec_zero, h0, Pi.zero_apply]
    · have hi' : i = (⟨(i : ℕ) - 1, by omega⟩ : Fin (d + 1)).succ :=
        Fin.ext (by rw [Fin.val_succ]; show (i : ℕ) = (i : ℕ) - 1 + 1; omega)
      rw [hi']
      have := congrFun (hs ((i : ℕ) - 1)) a
      simp only [Pi.add_apply, Pi.zero_apply] at this
      simp only [toep_mulVec_succ, Pi.zero_apply]
      exact this

/-- **Kernel equations**: `toep d M₁ M₂ v = 0` iff `M₁ v₀ = 0`, `M₂ v_j + M₁ v_{j+1} = 0` for `j < d` and
`M₂ v_d = 0`. -/
theorem toep_mulVec_eq_zero_iff {d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (d + 1) × Fin s → K) :
    toep d M₁ M₂ *ᵥ v = 0 ↔ (M₁ *ᵥ fun b => v (0, b)) = 0 ∧
      (∀ j : Fin d, (M₂ *ᵥ fun b => v (j.castSucc, b)) + (M₁ *ᵥ fun b => v (j.succ, b)) = 0) ∧
      (M₂ *ᵥ fun b => v (Fin.last d, b)) = 0 := by
  have e0 : cf v 0 = fun b => v (0, b) := by
    funext b
    simp [cf]
  have el : cf v d = fun b => v (Fin.last d, b) := by
    have e := cf_fin v (Fin.last d)
    rw [Fin.val_last] at e
    exact e
  rw [toep_mulVec_eq_zero_iff_cf, e0]
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨h0, fun j => ?_, ?_⟩
    · have := hs j
      rw [cf_castSucc, cf_succ] at this
      exact this
    · have := hs d
      rw [el, cf_ge v (j := d + 1) le_rfl, Matrix.mulVec_zero, add_zero] at this
      exact this
  · rintro ⟨h0, hs, hl⟩
    refine ⟨h0, fun j => ?_⟩
    rcases Nat.lt_trichotomy j d with hj | rfl | hj
    · show M₂ *ᵥ cf v ((⟨j, hj⟩ : Fin d) : ℕ) + M₁ *ᵥ cf v (((⟨j, hj⟩ : Fin d) : ℕ) + 1) = 0
      rw [cf_castSucc, cf_succ]
      exact hs ⟨j, hj⟩
    · rw [el, cf_ge v (j := j + 1) le_rfl, Matrix.mulVec_zero, add_zero]
      exact hl
    · rw [cf_ge v (j := j) (by omega), cf_ge v (j := j + 1) (by omega), Matrix.mulVec_zero,
        Matrix.mulVec_zero, add_zero]

/-! ### Strict equivalence -/

/-- The shift matrix `S₀` (`(S₀)_{ij} = [i = j]`). -/
def sh₀ (K : Type) [Field K] (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 1)) K :=
  Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

/-- The shift matrix `S₁` (`(S₁)_{ij} = [i = j + 1]`). -/
def sh₁ (K : Type) [Field K] (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 1)) K :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then 1 else 0

theorem toep_eq_kron (d : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin s) K) :
    toep d M₁ M₂ = sh₀ K d ⊗ₖ M₁ + sh₁ K d ⊗ₖ M₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [toep, sh₀, sh₁, Matrix.of_apply, Matrix.add_apply, Matrix.kronecker_apply]
  split_ifs <;> first | omega | simp

/-- `toep d (U M₁ V) (U M₂ V) = (1 ⊗ U) toep d M₁ M₂ (1 ⊗ V)`. -/
theorem toep_mul_equiv {m' s' : ℕ} (U : Matrix (Fin m') (Fin m) K) (V : Matrix (Fin s) (Fin s') K) (d : ℕ)
    (M₁ M₂ : Matrix (Fin m) (Fin s) K) :
    toep d (U * M₁ * V) (U * M₂ * V) = ((1 : Matrix (Fin (d + 2)) (Fin (d + 2)) K) ⊗ₖ U) * toep d M₁ M₂ *
      ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ⊗ₖ V) := by
  rw [toep_eq_kron, toep_eq_kron, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

theorem toep_mulVec_equiv {d m' s' : ℕ} (U : Matrix (Fin m') (Fin m) K) (V : Matrix (Fin s) (Fin s') K)
    (M₁ M₂ : Matrix (Fin m) (Fin s) K) (w : Fin (d + 1) × Fin s' → K) :
    toep d (U * M₁ * V) (U * M₂ * V) *ᵥ w = ((1 : Matrix (Fin (d + 2)) (Fin (d + 2)) K) ⊗ₖ U) *ᵥ
      (toep d M₁ M₂ *ᵥ (((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ⊗ₖ V) *ᵥ w)) := by
  rw [toep_mul_equiv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The coefficients of `(1 ⊗ V) w` are the `V w_j`. -/
theorem one_kron_mulVec_apply {n p q : Type} [Fintype n] [Fintype q] [DecidableEq n] (V : Matrix p q K)
    (w : n × q → K) (j : n) (b : p) :
    (((1 : Matrix n n K) ⊗ₖ V) *ᵥ w) (j, b) = (V *ᵥ fun c => w (j, c)) b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

theorem cf_one_kron_mulVec {d s' : ℕ} (V : Matrix (Fin s) (Fin s') K) (w : Fin (d + 1) × Fin s' → K) (j : ℕ) :
    cf (((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ⊗ₖ V) *ᵥ w) j = V *ᵥ cf w j := by
  by_cases h : j < d + 1
  · obtain ⟨j', rfl⟩ : ∃ j' : Fin (d + 1), (j' : ℕ) = j := ⟨⟨j, h⟩, rfl⟩
    rw [cf_fin, cf_fin]
    funext b
    exact one_kron_mulVec_apply V w j' b
  · rw [cf_ge (((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ⊗ₖ V) *ᵥ w) (j := j) (by omega),
      cf_ge w (j := j) (by omega), Matrix.mulVec_zero]

theorem mulVec_eq_zero_of_left_inv {p q : Type} [Fintype p] [Fintype q] [DecidableEq q] {M : Matrix p q K}
    {L : Matrix q p K} (hL : L * M = 1) {x : q → K} (h : M *ᵥ x = 0) : x = 0 := by
  rw [← Matrix.one_mulVec x, ← hL, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem one_kron_inv_mul {n p : Type} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] (U : Matrix p p K)
    (hU : IsUnit U.det) : ((1 : Matrix n n K) ⊗ₖ U⁻¹) * ((1 : Matrix n n K) ⊗ₖ U) = 1 := by
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ hU, one_kronecker_one]

theorem one_kron_mul_inv {n p : Type} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] (U : Matrix p p K)
    (hU : IsUnit U.det) : ((1 : Matrix n n K) ⊗ₖ U) * ((1 : Matrix n n K) ⊗ₖ U⁻¹) = 1 := by
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hU, one_kronecker_one]

/-- For invertible `U`, `w` is a kernel vector of `toep d (U M₁ V) (U M₂ V)` iff `(1 ⊗ V) w` is one of
`toep d M₁ M₂`. -/
theorem toep_equiv_eq_zero_iff {d s' : ℕ} (U : Matrix (Fin m) (Fin m) K) (hU : IsUnit U.det)
    (V : Matrix (Fin s) (Fin s') K) (M₁ M₂ : Matrix (Fin m) (Fin s) K) (w : Fin (d + 1) × Fin s' → K) :
    toep d (U * M₁ * V) (U * M₂ * V) *ᵥ w = 0 ↔
      toep d M₁ M₂ *ᵥ (((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ⊗ₖ V) *ᵥ w) = 0 := by
  rw [toep_mulVec_equiv]
  constructor
  · intro h
    exact mulVec_eq_zero_of_left_inv (one_kron_inv_mul U hU) h
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- For invertible `U, V`, `toep d` has zero kernel for `(U M₁ V, U M₂ V)` iff it has for `(M₁, M₂)`. -/
theorem ker_zero_iff (U : Matrix (Fin m) (Fin m) K) (hU : IsUnit U.det) (V : Matrix (Fin s) (Fin s) K)
    (hV : IsUnit V.det) (M₁ M₂ : Matrix (Fin m) (Fin s) K) (d : ℕ) :
    (∀ w : Fin (d + 1) × Fin s → K, toep d (U * M₁ * V) (U * M₂ * V) *ᵥ w = 0 → w = 0) ↔
      (∀ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 → w = 0) := by
  constructor
  · intro H w hw
    have h1 : ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ⊗ₖ V) *ᵥ
        (((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ⊗ₖ V⁻¹) *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, one_kron_mul_inv V hV, Matrix.one_mulVec]
    have h2 := H (((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ⊗ₖ V⁻¹) *ᵥ w)
      ((toep_equiv_eq_zero_iff U hU V M₁ M₂ _).mpr (by rw [h1]; exact hw))
    rw [← h1, h2, Matrix.mulVec_zero]
  · intro H w hw
    exact mulVec_eq_zero_of_left_inv (one_kron_inv_mul V hV) (H _ ((toep_equiv_eq_zero_iff U hU V M₁ M₂ w).mp hw))

/-- Minimality of the degree is invariant under strict equivalence. -/
theorem min_iff (U : Matrix (Fin m) (Fin m) K) (hU : IsUnit U.det) (V : Matrix (Fin s) (Fin s) K)
    (hV : IsUnit V.det) (M₁ M₂ : Matrix (Fin m) (Fin s) K) (ε : ℕ) :
    (∀ d < ε, ∀ w : Fin (d + 1) × Fin s → K, toep d (U * M₁ * V) (U * M₂ * V) *ᵥ w = 0 → w = 0) ↔
      (∀ d < ε, ∀ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 → w = 0) :=
  ⟨fun h d hd => (ker_zero_iff U hU V hV M₁ M₂ d).mp (h d hd),
    fun h d hd => (ker_zero_iff U hU V hV M₁ M₂ d).mpr (h d hd)⟩

/-! ### Shifts -/

/-- The kernel condition depends only on the coefficient sequence. -/
theorem toep_iff_of_cf_eq {d d' : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (d + 1) × Fin s → K)
    (v' : Fin (d' + 1) × Fin s → K) (h : ∀ j : ℕ, cf v j = cf v' j) :
    toep d M₁ M₂ *ᵥ v = 0 ↔ toep d' M₁ M₂ *ᵥ v' = 0 := by
  rw [toep_mulVec_eq_zero_iff_cf, toep_mulVec_eq_zero_iff_cf]
  simp only [h]

/-- Appending a zero coefficient (multiplication by `x`). -/
def shiftX {d : ℕ} (v : Fin (d + 1) × Fin s → K) : Fin (d + 2) × Fin s → K := fun p => cf v p.1 p.2

theorem cf_shiftX {d : ℕ} (v : Fin (d + 1) × Fin s → K) (j : ℕ) : cf (shiftX v) j = cf v j :=
  cf_ofSeq (cf v) (fun _ hj => cf_ge v (by omega)) j

theorem toep_shiftX_iff {d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (d + 1) × Fin s → K) :
    toep (d + 1) M₁ M₂ *ᵥ shiftX v = 0 ↔ toep d M₁ M₂ *ᵥ v = 0 :=
  toep_iff_of_cf_eq M₁ M₂ _ _ (cf_shiftX v)

theorem shiftX_eq_zero_iff {d : ℕ} (v : Fin (d + 1) × Fin s → K) : shiftX v = 0 ↔ v = 0 := by
  rw [eq_zero_iff_cf, eq_zero_iff_cf]
  simp only [cf_shiftX]

/-- The coefficient sequence `0, v₀, v₁, …`. -/
def seqY {d : ℕ} (v : Fin (d + 1) × Fin s → K) : ℕ → Fin s → K
  | 0 => 0
  | j + 1 => cf v j

/-- Prepending a zero coefficient (multiplication by `y`). -/
def shiftY {d : ℕ} (v : Fin (d + 1) × Fin s → K) : Fin (d + 2) × Fin s → K := fun p => seqY v p.1 p.2

theorem cf_shiftY {d : ℕ} (v : Fin (d + 1) × Fin s → K) (j : ℕ) : cf (shiftY v) j = seqY v j := by
  refine cf_ofSeq (seqY v) (fun j hj => ?_) j
  cases j with
  | zero => omega
  | succ j => exact cf_ge v (by omega)

theorem toep_shiftY_iff {d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (d + 1) × Fin s → K) :
    toep (d + 1) M₁ M₂ *ᵥ shiftY v = 0 ↔ toep d M₁ M₂ *ᵥ v = 0 := by
  rw [toep_mulVec_eq_zero_iff_cf, toep_mulVec_eq_zero_iff_cf]
  simp only [cf_shiftY]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, fun j => h (j + 1)⟩
    have := h 0
    change M₂ *ᵥ (0 : Fin s → K) + M₁ *ᵥ cf v 0 = 0 at this
    rwa [Matrix.mulVec_zero, zero_add] at this
  · rintro ⟨h0, h⟩
    refine ⟨Matrix.mulVec_zero M₁, fun j => ?_⟩
    cases j with
    | zero =>
      show M₂ *ᵥ (0 : Fin s → K) + M₁ *ᵥ cf v 0 = 0
      rw [Matrix.mulVec_zero, zero_add]
      exact h0
    | succ j => exact h j

theorem shiftY_eq_zero_iff {d : ℕ} (v : Fin (d + 1) × Fin s → K) : shiftY v = 0 ↔ v = 0 := by
  rw [eq_zero_iff_cf, eq_zero_iff_cf]
  simp only [cf_shiftY]
  constructor
  · intro h j
    exact h (j + 1)
  · intro h j
    cases j with
    | zero => rfl
    | succ j => exact h j

/-- Dropping the last coefficient. -/
def dropLast {d : ℕ} (w : Fin (d + 2) × Fin s → K) : Fin (d + 1) × Fin s → K := fun p => w (p.1.castSucc, p.2)

theorem cf_dropLast {d : ℕ} (w : Fin (d + 2) × Fin s → K) (hw : cf w (d + 1) = 0) (j : ℕ) :
    cf (dropLast w) j = cf w j := by
  by_cases h : j < d + 1
  · have h' : j < d + 2 := by omega
    funext b
    simp only [cf, dropLast, h, h', ↓reduceDIte]
    rfl
  · rw [cf_ge (dropLast w) (j := j) (by omega)]
    by_cases h2 : j = d + 1
    · subst h2
      exact hw.symm
    · rw [cf_ge w (j := j) (by omega)]

/-- Dropping a zero trailing coefficient preserves the kernel condition. -/
theorem toep_dropLast_iff {d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (w : Fin (d + 2) × Fin s → K)
    (hw : cf w (d + 1) = 0) : toep d M₁ M₂ *ᵥ dropLast w = 0 ↔ toep (d + 1) M₁ M₂ *ᵥ w = 0 :=
  toep_iff_of_cf_eq M₁ M₂ _ _ (cf_dropLast w hw)

theorem dropLast_eq_zero_iff {d : ℕ} (w : Fin (d + 2) × Fin s → K) (hw : cf w (d + 1) = 0) :
    dropLast w = 0 ↔ w = 0 := by
  rw [eq_zero_iff_cf, eq_zero_iff_cf]
  simp only [cf_dropLast w hw]

/-- Dropping the first coefficient. -/
def dropFirst {d : ℕ} (w : Fin (d + 2) × Fin s → K) : Fin (d + 1) × Fin s → K := fun p => w (p.1.succ, p.2)

theorem cf_dropFirst {d : ℕ} (w : Fin (d + 2) × Fin s → K) (j : ℕ) : cf (dropFirst w) j = cf w (j + 1) := by
  by_cases h : j < d + 1
  · have h' : j + 1 < d + 2 := by omega
    funext b
    simp only [cf, dropFirst, h, h', ↓reduceDIte]
    rfl
  · rw [cf_ge (dropFirst w) (j := j) (by omega), cf_ge w (j := j + 1) (by omega)]

/-- Dropping a zero leading coefficient preserves the kernel condition. -/
theorem toep_dropFirst_iff {d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (w : Fin (d + 2) × Fin s → K)
    (hw : cf w 0 = 0) : toep d M₁ M₂ *ᵥ dropFirst w = 0 ↔ toep (d + 1) M₁ M₂ *ᵥ w = 0 := by
  have hc : ∀ j : ℕ, cf (shiftY (dropFirst w)) j = cf w j := by
    intro j
    rw [cf_shiftY]
    cases j with
    | zero => exact hw.symm
    | succ k => exact cf_dropFirst w k
  exact (toep_shiftY_iff M₁ M₂ (dropFirst w)).symm.trans (toep_iff_of_cf_eq M₁ M₂ _ _ hc)

theorem dropFirst_eq_zero_iff {d : ℕ} (w : Fin (d + 2) × Fin s → K) (hw : cf w 0 = 0) :
    dropFirst w = 0 ↔ w = 0 := by
  rw [eq_zero_iff_cf, eq_zero_iff_cf]
  simp only [cf_dropFirst]
  constructor
  · intro h j
    cases j with
    | zero => exact hw
    | succ j => exact h j
  · intro h j
    exact h (j + 1)

/-! ### Minimal degree -/

/-- The top coefficient `v_ε` of a nonzero kernel vector of minimal degree `ε` is nonzero. -/
theorem cf_deg_ne_zero {ε : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (ε + 1) × Fin s → K)
    (hv : toep ε M₁ M₂ *ᵥ v = 0) (hne : v ≠ 0)
    (hmin : ∀ d < ε, ∀ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 → w = 0) : cf v ε ≠ 0 := by
  intro h
  apply hne
  cases ε with
  | zero =>
    rw [eq_zero_iff_cf]
    intro j
    cases j with
    | zero => exact h
    | succ j => exact cf_ge v (by omega)
  | succ e =>
    have h1 := hmin e (Nat.lt_succ_self e) (dropLast v) ((toep_dropLast_iff M₁ M₂ v h).mpr hv)
    exact (dropLast_eq_zero_iff v h).mp h1

/-- The bottom coefficient `v₀` of a nonzero kernel vector of minimal degree `ε` is nonzero. -/
theorem cf_zero_ne_zero {ε : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (ε + 1) × Fin s → K)
    (hv : toep ε M₁ M₂ *ᵥ v = 0) (hne : v ≠ 0)
    (hmin : ∀ d < ε, ∀ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 → w = 0) : cf v 0 ≠ 0 := by
  intro h
  apply hne
  cases ε with
  | zero =>
    rw [eq_zero_iff_cf]
    intro j
    cases j with
    | zero => exact h
    | succ j => exact cf_ge v (by omega)
  | succ e =>
    have h1 := hmin e (Nat.lt_succ_self e) (dropFirst v) ((toep_dropFirst_iff M₁ M₂ v h).mpr hv)
    exact (dropFirst_eq_zero_iff v h).mp h1

end KDV.KCFToep
