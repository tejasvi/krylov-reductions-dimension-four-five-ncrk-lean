import KDV.SpecR9
import KDV.R9AlgA
import KDV.ClaimA

/-!
# Linear forms of the `r = 9` data

A linear form `t a₀ + x a₁ + y a₂` is `L3 a t x y`; the entry `(i, j)` of `Syz.SEP.lin3 M` is `L3 (cf M i j)`
(`lin3_apply`). This file collects:

* the coefficient forms of the facts of `R9AlgA` (`lmul3`, `ufd3`, `span3`, `cancel3`): a product of linear forms
  vanishing identically has a zero factor; `x' b = y' a` gives `a = c x'`, `b = c y'`; a linear form vanishing on
  `x' = y' = 0` lies in `span(x', y')`; and `r X_k = f D_k` for all `k`, with `r ≠ 0` and two independent `D_k`,
  gives `X = a D` (if `r, f` are independent, every `D_k` would be a multiple of `r`);
* the coefficients of `R°` and `D(g ·)` (`Ro_apply`, `Dp_apply`): two independent entries each (`roC_li`, `dpC_li`),
  and no common zero except the origin (`Ro_zero`, `Dp_zero`);
* Claim A on the left of `Q°` in degree `2` (`claimA_left_quad`): `X Y Q° = 0` for linear `X`, `Y` gives
  `X Y = F R°` with `F` linear (`Syz.SEP.claimA_quad` for the transposed data `Q°ᵀ = C`, `R°ᵀ = D`);
* conjugation by a change of basis of `B₂` (`lin3_mul_right`, `lin3_mul_left`).
-/

namespace KDV.R9Alg

open Matrix

variable {K : Type} [Field K]

/-! ### Linear forms -/

/-- The linear form `t a₀ + x a₁ + y a₂`. -/
def L3 (a : Fin 3 → K) (t x y : K) : K := t * a 0 + x * a 1 + y * a 2

/-- The coefficient vector of the entry `(i, j)` of `t M₀ + x M₁ + y M₂`. -/
def cf {m n : Type} (M : Fin 3 → Matrix m n K) (i : m) (j : n) : Fin 3 → K := fun v => M v i j

theorem lin3_apply {m n : Type} (M : Fin 3 → Matrix m n K) (t x y : K) (i : m) (j : n) :
    Syz.SEP.lin3 M t x y i j = L3 (cf M i j) t x y := by
  simp [Syz.SEP.lin3, L3, cf]

theorem L3_at (a p : Fin 3 → K) : L3 a (p 0) (p 1) (p 2) = a ⬝ᵥ p := by
  simp [L3, dotProduct, Fin.sum_univ_three]
  ring

theorem L3_add (a b : Fin 3 → K) (t x y : K) : L3 (a + b) t x y = L3 a t x y + L3 b t x y := by
  simp [L3]
  ring

theorem L3_smul (c : K) (a : Fin 3 → K) (t x y : K) : L3 (c • a) t x y = c * L3 a t x y := by
  simp [L3]
  ring

theorem L3_neg (a : Fin 3 → K) (t x y : K) : L3 (-a) t x y = -L3 a t x y := by
  simp [L3]
  ring

theorem L3_zero (t x y : K) : L3 (0 : Fin 3 → K) t x y = 0 := by
  simp [L3]

theorem L3_inj {a b : Fin 3 → K} (h : ∀ t x y : K, L3 a t x y = L3 b t x y) : a = b := by
  funext i
  fin_cases i
  · simpa [L3] using h 1 0 0
  · simpa [L3] using h 0 1 0
  · simpa [L3] using h 0 0 1

theorem lmul3 (ℓ m : Fin 3 → K) (h : ∀ t x y : K, L3 ℓ t x y * L3 m t x y = 0) : ℓ = 0 ∨ m = 0 :=
  lin_mul_eq_zero ℓ m fun p => by
    have := h (p 0) (p 1) (p 2)
    rwa [L3_at, L3_at] at this

theorem ufd3 (x' y' a b : Fin 3 → K) (hli : LinearIndependent K ![x', y'])
    (h : ∀ t x y : K, L3 x' t x y * L3 b t x y = L3 y' t x y * L3 a t x y) :
    ∃ c : K, a = c • x' ∧ b = c • y' :=
  ufd_deg1 x' y' a b hli fun p => by
    have := h (p 0) (p 1) (p 2)
    rwa [L3_at, L3_at, L3_at, L3_at] at this

/-- A linear form vanishing on `x' = y' = 0` lies in `span(x', y')`. -/
theorem span3 (x' y' w : Fin 3 → K) (hli : LinearIndependent K ![x', y'])
    (h : ∀ t x y : K, L3 x' t x y = 0 → L3 y' t x y = 0 → L3 w t x y = 0) :
    ∃ β₁ β₂ : K, w = β₁ • x' + β₂ • y' := by
  obtain ⟨e, f, hxe, hye, hxf, hyf⟩ := exists_dual x' y' hli
  have hq : ∀ q : Fin 3 → K, w ⬝ᵥ q = (x' ⬝ᵥ q) * (w ⬝ᵥ e) + (y' ⬝ᵥ q) * (w ⬝ᵥ f) := by
    intro q
    set q' := q - (x' ⬝ᵥ q) • e - (y' ⬝ᵥ q) • f with hq'
    have hx : x' ⬝ᵥ q' = 0 := by
      simp only [hq', dotProduct_sub, dotProduct_smul, smul_eq_mul, hxe, hxf]
      ring
    have hy : y' ⬝ᵥ q' = 0 := by
      simp only [hq', dotProduct_sub, dotProduct_smul, smul_eq_mul, hye, hyf]
      ring
    have hw := h (q' 0) (q' 1) (q' 2) (by rw [L3_at]; exact hx) (by rw [L3_at]; exact hy)
    rw [L3_at] at hw
    simp only [hq', dotProduct_sub, dotProduct_smul, smul_eq_mul] at hw
    linear_combination hw
  refine ⟨w ⬝ᵥ e, w ⬝ᵥ f, funext fun j => ?_⟩
  have := hq (Pi.single j 1)
  simp only [dotProduct_single, mul_one] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [this]
  ring

/-- **Cancellation**: `r X_k = f D_k` for all `k`, with `r ≠ 0` and `D_{k₁}, D_{k₂}` independent, gives
`X = a D`. -/
theorem cancel3 {ι : Type} (r f : Fin 3 → K) (X D : ι → Fin 3 → K) (hr : r ≠ 0) (k₁ k₂ : ι)
    (hD : LinearIndependent K ![D k₁, D k₂])
    (h : ∀ (k : ι) (t x y : K), L3 r t x y * L3 (X k) t x y = L3 f t x y * L3 (D k) t x y) :
    ∃ a : K, ∀ k, X k = a • D k := by
  by_cases hrf : LinearIndependent K ![r, f]
  · exfalso
    obtain ⟨c₁, hc₁, -⟩ := ufd3 r f (D k₁) (X k₁) hrf (h k₁)
    obtain ⟨c₂, hc₂, -⟩ := ufd3 r f (D k₂) (X k₂) hrf (h k₂)
    have h0 := LinearIndependent.pair_iff.mp hD c₂ (-c₁) (by rw [hc₁, hc₂]; module)
    have hz : D k₁ = 0 := by rw [hc₁, neg_eq_zero.mp h0.2, zero_smul]
    exact hD.ne_zero 0 (by simpa using hz)
  · have hne : ∃ s t : K, s • r + t • f = 0 ∧ ¬(s = 0 ∧ t = 0) := by
      by_contra hc
      push Not at hc
      exact hrf (LinearIndependent.pair_iff.mpr fun s t hst => hc s t hst)
    obtain ⟨s, t, hst, hnz⟩ := hne
    have ht : t ≠ 0 := by
      intro ht
      subst ht
      rw [zero_smul, add_zero] at hst
      rcases smul_eq_zero.mp hst with hs | hs
      · exact hnz ⟨hs, rfl⟩
      · exact hr hs
    refine ⟨-s / t, fun k => ?_⟩
    have hf : f = (-s / t) • r := by
      rw [div_eq_mul_inv, mul_comm, ← smul_smul]
      have : t • f = -(s • r) := by linear_combination hst
      rw [neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
    have hk : ∀ tt x y : K, L3 r tt x y * L3 (X k - (-s / t) • D k) tt x y = 0 := by
      intro tt x y
      have := h k tt x y
      rw [hf, L3_smul] at this
      rw [sub_eq_add_neg, L3_add, L3_neg, L3_smul]
      linear_combination this
    rcases lmul3 r _ hk with h1 | h1
    · exact absurd h1 hr
    · exact sub_eq_zero.mp h1

/-! ### `R°` and `D(g ·)` -/

section Blocks

variable (d : R9.R9Data K)

/-- The coefficient vectors of the entries of `R° = (−x, −y, t + x B₁ + y B₂)`. -/
def roC : R9.S3 → Fin 3 → K :=
  Sum.elim (Sum.elim (fun _ => ![0, -1, 0]) (fun _ => ![0, 0, -1])) (fun _ => ![1, d.B₁ 0 0, d.B₂ 0 0])

/-- The coefficient vectors of the entries of `D(g (t, x, y)) = (−x', −y', t' + x' B₁' + y' B₂')`. -/
def dpC : R9.S3 → Fin 3 → K :=
  Sum.elim (Sum.elim (fun _ => -(fun v => d.g 1 v)) (fun _ => -(fun v => d.g 2 v)))
    (fun _ => (fun v => d.g 0 v) + d.Bd₁ 0 0 • (fun v => d.g 1 v) + d.Bd₂ 0 0 • (fun v => d.g 2 v))

theorem Ro_apply (t x y : K) (k : R9.S3) : d.Ro t x y 0 k = L3 (roC d k) t x y := by
  rcases k with (k | k) | k <;> fin_cases k <;> simp [R9.R9Data.Ro, Syz.Rcirc, roC, L3]

theorem Dp_apply (t x y : K) (i : R9.S3) : d.Dp t x y i 0 = L3 (dpC d i) t x y := by
  rcases i with (i | i) | i <;> fin_cases i <;> simp [R9.R9Data.Dp, Syz.Dcirc, dpC, L3, Syz.SEP.pc_apply] <;> ring

theorem roC_li : LinearIndependent K ![roC d (Sum.inl (Sum.inl 0)), roC d (Sum.inl (Sum.inr 0))] := by
  refine LinearIndependent.pair_iff.mpr fun s t h => ?_
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [roC] at h1 h2
  exact ⟨h1, h2⟩

theorem dpC_li (hg : IsUnit d.g.det) :
    LinearIndependent K ![dpC d (Sum.inl (Sum.inl 0)), dpC d (Sum.inl (Sum.inr 0))] := by
  refine LinearIndependent.pair_iff.mpr fun s t h => ?_
  have hv : ![0, -s, -t] ᵥ* d.g = 0 := by
    funext j
    have := congrFun h j
    simp [dpC] at this
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    linear_combination this
  have hz : (![0, -s, -t] : Fin 3 → K) = 0 := by
    have := congrArg (fun v => v ᵥ* d.g⁻¹) hv
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hg, Matrix.vecMul_one, Matrix.zero_vecMul] at this
    exact this
  have e1 := congrFun hz 1
  have e2 := congrFun hz 2
  simp at e1 e2
  exact ⟨e1, e2⟩

theorem Ro_zero (t x y : K) (h : ∀ k, d.Ro t x y 0 k = 0) : t = 0 ∧ x = 0 ∧ y = 0 := by
  have h1 := h (Sum.inl (Sum.inl 0))
  have h2 := h (Sum.inl (Sum.inr 0))
  have h3 := h (Sum.inr 0)
  rw [Ro_apply] at h1 h2 h3
  simp [roC, L3] at h1 h2 h3
  subst h1 h2
  simpa using h3

theorem Dp_zero (hg : IsUnit d.g.det) (t x y : K) (h : ∀ i, d.Dp t x y i 0 = 0) : t = 0 ∧ x = 0 ∧ y = 0 := by
  have h1 := h (Sum.inl (Sum.inl 0))
  have h2 := h (Sum.inl (Sum.inr 0))
  have h3 := h (Sum.inr 0)
  simp only [R9.R9Data.Dp, Syz.Dcirc] at h1 h2 h3
  simp at h1 h2 h3
  rw [h1, h2] at h3
  simp at h3
  have hpc : Syz.pc d.g t x y = 0 := by
    funext i
    fin_cases i
    · exact h3
    · exact h1
    · exact h2
  have hv : (![t, x, y] : Fin 3 → K) = 0 := by
    have := congrArg (fun v => d.g⁻¹ *ᵥ v) hpc
    simp only [Syz.pc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  exact ⟨by simpa using congrFun hv 0, by simpa using congrFun hv 1, by simpa using congrFun hv 2⟩

end Blocks

/-! ### Claim A on the left of `Q°` in degree `2` -/

theorem lin3_transpose {m n : Type} (M : Fin 3 → Matrix m n K) (t x y : K) :
    (Syz.SEP.lin3 M t x y)ᵀ = Syz.SEP.lin3 (fun v => (M v)ᵀ) t x y := by
  simp [Syz.SEP.lin3, Matrix.transpose_add, Matrix.transpose_smul]

theorem lin3_mul_right {m n o : Type} [Fintype n] (M : Fin 3 → Matrix m n K) (A : Matrix n o K) (t x y : K) :
    Syz.SEP.lin3 M t x y * A = Syz.SEP.lin3 (fun v => M v * A) t x y := by
  simp [Syz.SEP.lin3, Matrix.add_mul, Matrix.smul_mul]

theorem lin3_mul_left {l m n : Type} [Fintype m] (A : Matrix l m K) (M : Fin 3 → Matrix m n K) (t x y : K) :
    A * Syz.SEP.lin3 M t x y = Syz.SEP.lin3 (fun v => A * M v) t x y := by
  simp [Syz.SEP.lin3, Matrix.mul_add, Matrix.mul_smul]

theorem pc_one (t x y : K) (i : Fin 3) : Syz.pc (1 : Matrix (Fin 3) (Fin 3) K) t x y i = ![t, x, y] i := by
  simp [Syz.pc]

/-- **Claim A on the left of `Q°` in degree `2`**: `X Y Q° = 0` gives `X Y = F R°` with `F` linear. -/
theorem claimA_left_quad [Infinite K] (d : R9.R9Data K) (hRQ : ∀ t x y : K, Syz.Rcirc d.B₁ d.B₂ t x y *
    Syz.Qcirc d.P₁ d.P₂ t x y = 0) {n : Type} [Fintype n] [DecidableEq n] (X : Fin 3 → Matrix (Fin 1) n K)
    (Y : Fin 3 → Matrix n R9.S3 K)
    (h : ∀ t x y : K, Syz.SEP.lin3 X t x y * Syz.SEP.lin3 Y t x y * d.Qo t x y = 0) :
    ∃ F : Fin 3 → Matrix (Fin 1) (Fin 1) K, ∀ t x y : K,
      Syz.SEP.lin3 X t x y * Syz.SEP.lin3 Y t x y = Syz.SEP.lin3 F t x y * d.Ro t x y := by
  have h1 : IsUnit (1 : Matrix (Fin 3) (Fin 3) K).det := by
    rw [Matrix.det_one]
    exact isUnit_one
  have hCD : ∀ t x y : K, Syz.Ccirc d.P₁ᵀ d.P₂ᵀ t x y * Syz.Dcirc d.B₁ᵀ d.B₂ᵀ t x y = 0 := fun t x y => by
    rw [Syz.SEP.Ccirc_transpose, Syz.SEP.Dcirc_transpose, ← Matrix.transpose_mul, hRQ, Matrix.transpose_zero]
  have hpc : ∀ t x y : K, Syz.pc (1 : Matrix (Fin 3) (Fin 3) K) t x y 0 = t ∧
      Syz.pc (1 : Matrix (Fin 3) (Fin 3) K) t x y 1 = x ∧ Syz.pc (1 : Matrix (Fin 3) (Fin 3) K) t x y 2 = y :=
    fun t x y => ⟨by rw [pc_one]; rfl, by rw [pc_one]; rfl, by rw [pc_one]; rfl⟩
  obtain ⟨W, hW⟩ := Syz.SEP.claimA_quad ClaimA.claimA (k' := 1) (1 : Matrix (Fin 3) (Fin 3) K) h1
    d.P₁ᵀ d.P₂ᵀ d.B₁ᵀ d.B₂ᵀ hCD (fun v => (Y v)ᵀ) (fun v => (X v)ᵀ) (fun t x y => by
      obtain ⟨e0, e1, e2⟩ := hpc t x y
      rw [e0, e1, e2, Syz.SEP.Ccirc_transpose, ← lin3_transpose, ← lin3_transpose, ← Matrix.transpose_mul,
        ← Matrix.transpose_mul]
      have := h t x y
      rw [R9.R9Data.Qo] at this
      rw [this, Matrix.transpose_zero])
  refine ⟨fun v => (W v)ᵀ, fun t x y => ?_⟩
  have := congrArg Matrix.transpose (hW t x y)
  obtain ⟨e0, e1, e2⟩ := hpc t x y
  rw [← lin3_transpose, ← lin3_transpose, ← Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Syz.SEP.Dg, e0, e1, e2, Syz.SEP.Dcirc_transpose, Matrix.transpose_transpose, lin3_transpose] at this
  rw [this]
  rfl

end KDV.R9Alg
