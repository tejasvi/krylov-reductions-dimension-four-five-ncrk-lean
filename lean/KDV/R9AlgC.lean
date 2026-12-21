import KDV.R9AlgB

/-!
# The four clearing steps of the `r = 9` case analysis

After a change of basis `G` of `B₂` (`r_top ↦ r_top G⁻¹`, `v₅ ↦ G v₅`, `P̃_{B₂,S₁} ↦ G P̃_{B₂,S₁}`,
`P̃_{B₃,B₂} ↦ P̃_{B₃,B₂} G⁻¹`), the relations keep their form (`rel_rPQ_conj`, `rel_CPv_conj`). In normalized shapes:

* `build67` (`r_top = (r₄, 0, 0)`, `(G v₅)₀ = 0`): `r₄ X Q° = 0` for the row `X` of `G P̃_{B₂,S₁}`; Claim A in degree
  `2` gives `r₄ X = f R°`, and cancellation (`cancel3`) gives `X = a R°`;
* `build76` (`r_top₀ = 0`, `v₅ = (v₄, 0, 0)`): `C p̃₄ v₄ = 0`, so `p̃₄ v₄ = D w` and `p̃₄ = b₀ D`;
* `build85` (`v₅ = (0, −y', x')`, `r_top = (r₄, λx', λy')`, `λ ≠ 0`): `C (x' p̃₆ − y' p̃₅) = 0`, so
  `x' p̃₆ − y' p̃₅ = D w`; `w` vanishes on `x' = y' = 0` (`D` has no zero there but the origin), so
  `w = β₁ x' + β₂ y'`, and the degree-one step gives `p̃₅ = −β₂ D + c x'`, `p̃₆ = β₁ D + c y'`;
* `build58` (`r_top = (0, x', y')`, `v₅ = (v₄, μy', −μx')`, `μ ≠ 0`): `(x' X₁ + y' X₂) Q° = 0`, so
  `x' X₁ + y' X₂ = f R°` with `f = α₁ x' + α₂ y'`, and `X₁ = α₁ R° + c y'`, `X₂ = α₂ R° − c x'`.
-/

namespace KDV.R9Alg

open Matrix

variable {K : Type} [Field K]

section Conj

variable (d : R9.R9Data K) (G Gi : Matrix (Fin 3) (Fin 3) K)

theorem rel_rPQ_conj (hrel : d.Rel) (hGi : Gi * G = 1) (t x y : K) :
    Syz.SEP.lin3 (fun v => d.rt v * Gi) t x y * Syz.SEP.lin3 (fun v => G * d.P21 v) t x y * d.Qo t x y = 0 := by
  rw [← lin3_mul_right, ← lin3_mul_left, Matrix.mul_assoc (Syz.SEP.lin3 d.rt t x y), ← Matrix.mul_assoc Gi, hGi,
    Matrix.one_mul]
  exact hrel.rel_rPQ t x y

theorem rel_CPv_conj (hrel : d.Rel) (hGi : Gi * G = 1) (t x y : K) :
    Syz.Ccirc d.Pc₁ d.Pc₂ (Syz.pc d.g t x y 0) (Syz.pc d.g t x y 1) (Syz.pc d.g t x y 2) *
      (Syz.SEP.lin3 (fun v => d.P32 v * Gi) t x y * Syz.SEP.lin3 (fun v => G * d.v5 v) t x y) = 0 := by
  rw [← lin3_mul_right, ← lin3_mul_left, Matrix.mul_assoc (Syz.SEP.lin3 d.P32 t x y), ← Matrix.mul_assoc Gi, hGi,
    Matrix.one_mul, ← Matrix.mul_assoc]
  exact hrel.rel_CPv t x y

theorem Dg_eq (t x y : K) : Syz.SEP.Dg d.Bd₁ d.Bd₂ d.g t x y = d.Dp t x y := rfl

/-- `r_top G⁻¹ ≠ 0`: if its entries `1, 2` vanish, its entry `0` does not. -/
theorem rt_coeff_ne (hrel : d.Rel) (hGi : Gi * G = 1) (hr1 : cf (fun v => d.rt v * Gi) 0 1 = 0)
    (hr2 : cf (fun v => d.rt v * Gi) 0 2 = 0) : cf (fun v => d.rt v * Gi) 0 0 ≠ 0 := by
  intro h0
  apply hrel.rt_ne
  funext v
  have hz : d.rt v * Gi = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    · exact congrFun h0 v
    · exact congrFun hr1 v
    · exact congrFun hr2 v
  have e : d.rt v * Gi * G = d.rt v := by rw [Matrix.mul_assoc, hGi, Matrix.mul_one]
  rw [← e, hz, Matrix.zero_mul]
  rfl

/-- `G v₅ ≠ 0`: if its entries `1, 2` vanish, its entry `0` does not. -/
theorem v5_coeff_ne (hrel : d.Rel) (hGi : Gi * G = 1) (hv1 : cf (fun v => G * d.v5 v) 1 0 = 0)
    (hv2 : cf (fun v => G * d.v5 v) 2 0 = 0) : cf (fun v => G * d.v5 v) 0 0 ≠ 0 := by
  intro h0
  apply hrel.v5_ne
  funext v
  have hz : G * d.v5 v = 0 := by
    ext i j
    fin_cases j
    fin_cases i
    · exact congrFun h0 v
    · exact congrFun hv1 v
    · exact congrFun hv2 v
  have e : Gi * (G * d.v5 v) = d.v5 v := by rw [← Matrix.mul_assoc, hGi, Matrix.one_mul]
  rw [← e, hz, Matrix.mul_zero]
  rfl

end Conj

/-! ### The builders -/

theorem mul_apply3 {m n : Type} (A : Matrix m (Fin 3) K) (B : Matrix (Fin 3) n K) (i : m) (k : n) :
    (A * B) i k = A i 0 * B 0 k + A i 1 * B 1 k + A i 2 * B 2 k := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem mul_apply1 {m n : Type} (A : Matrix m (Fin 1) K) (B : Matrix (Fin 1) n K) (i : m) (k : n) :
    (A * B) i k = A i 0 * B 0 k := by
  simp [Matrix.mul_apply]

theorem fin3_ne0 (j : Fin 3) (hj : j ≠ 0) : j = 1 ∨ j = 2 := by
  fin_cases j
  · exact absurd rfl hj
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **`(6, 7)`**: `r_top G⁻¹ = (r₄, 0, 0)` and `(G v₅)₀ = 0` give row `0` of `G P̃_{B₂,S₁}` equal to `a R°`. -/
theorem build67 [Infinite K] (d : R9.R9Data K) (hrel : d.Rel) (G Gi : Matrix (Fin 3) (Fin 3) K)
    (hGi : Gi * G = 1) (hr1 : cf (fun v => d.rt v * Gi) 0 1 = 0) (hr2 : cf (fun v => d.rt v * Gi) 0 2 = 0) :
    ∃ a : K, ∀ (t x y : K) (k : R9.S3), (G * Syz.SEP.lin3 d.P21 t x y) 0 k = a * d.Ro t x y 0 k := by
  have hr := rt_coeff_ne d G Gi hrel hGi hr1 hr2
  obtain ⟨F, hF⟩ := claimA_left_quad d hrel.hRQ (fun v => d.rt v * Gi) (fun v => G * d.P21 v)
    (rel_rPQ_conj d G Gi hrel hGi)
  obtain ⟨a, ha⟩ := cancel3 (cf (fun v => d.rt v * Gi) 0 0) (cf F 0 0) (fun k => cf (fun v => G * d.P21 v) 0 k)
    (roC d) hr (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0)) (roC_li d) fun k t x y => by
      have h := congrFun (congrFun (hF t x y) 0) k
      simp only [mul_apply3, mul_apply1, lin3_apply, Ro_apply, hr1, hr2, L3_zero, zero_mul, add_zero] at h
      exact h
  refine ⟨a, fun t x y k => ?_⟩
  rw [lin3_mul_left, lin3_apply, ha k, L3_smul, Ro_apply]

/-- **`(7, 6)`**: `G v₅ = (v₄, 0, 0)` gives column `0` of `P̃_{B₃,B₂} G⁻¹` equal to `D b₀`. -/
theorem build76 [Infinite K] (d : R9.R9Data K) (hrel : d.Rel) (G Gi : Matrix (Fin 3) (Fin 3) K)
    (hGi : Gi * G = 1) (hv1 : cf (fun v => G * d.v5 v) 1 0 = 0) (hv2 : cf (fun v => G * d.v5 v) 2 0 = 0) :
    ∃ b₀ : K, ∀ (t x y : K) (i : R9.S3), (Syz.SEP.lin3 d.P32 t x y * Gi) i 0 = d.Dp t x y i 0 * b₀ := by
  have hv := v5_coeff_ne d G Gi hrel hGi hv1 hv2
  obtain ⟨W, hW⟩ := Syz.SEP.claimA_quad ClaimA.claimA d.g hrel.hg d.Pc₁ d.Pc₂ d.Bd₁ d.Bd₂ hrel.hCD
    (fun v => d.P32 v * Gi) (fun v => G * d.v5 v) (rel_CPv_conj d G Gi hrel hGi)
  obtain ⟨b₀, hb⟩ := cancel3 (cf (fun v => G * d.v5 v) 0 0) (cf W 0 0)
    (fun i => cf (fun v => d.P32 v * Gi) i 0) (dpC d) hv (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0))
    (dpC_li d hrel.hg) fun i t x y => by
      have h := congrFun (congrFun (hW t x y) i) 0
      simp only [mul_apply3, mul_apply1, Dg_eq, lin3_apply, Dp_apply, hv1, hv2, L3_zero, mul_zero,
        add_zero] at h
      linear_combination h
  refine ⟨b₀, fun t x y i => ?_⟩
  rw [lin3_mul_right, lin3_apply, hb i, L3_smul, Dp_apply, mul_comm]

/-- **`(8, 5)`**: `G v₅ = (0, −y', x')` and `r_top G⁻¹ = (r₄, λx', λy')`, `λ ≠ 0`, give columns `1, 2` of
`P̃_{B₃,B₂} G⁻¹` equal to `D b_j + c (r_top G⁻¹)_j`. -/
theorem build85 [Infinite K] (d : R9.R9Data K) (hrel : d.Rel) (G Gi : Matrix (Fin 3) (Fin 3) K)
    (hGi : Gi * G = 1) (x' y' : Fin 3 → K) (hli : LinearIndependent K ![x', y'])
    (hv0 : cf (fun v => G * d.v5 v) 0 0 = 0) (hv1 : cf (fun v => G * d.v5 v) 1 0 = -y')
    (hv2 : cf (fun v => G * d.v5 v) 2 0 = x') (lam : K) (hlam : lam ≠ 0)
    (hr1 : cf (fun v => d.rt v * Gi) 0 1 = lam • x') (hr2 : cf (fun v => d.rt v * Gi) 0 2 = lam • y') :
    ∃ (b : Fin 3 → K) (c : R9.S3 → K), ∀ (t x y : K) (i : R9.S3) (j : Fin 3), j ≠ 0 →
      (Syz.SEP.lin3 d.P32 t x y * Gi) i j = d.Dp t x y i 0 * b j + c i * (Syz.SEP.lin3 d.rt t x y * Gi) 0 j := by
  obtain ⟨W, hW⟩ := Syz.SEP.claimA_quad ClaimA.claimA d.g hrel.hg d.Pc₁ d.Pc₂ d.Bd₁ d.Bd₂ hrel.hCD
    (fun v => d.P32 v * Gi) (fun v => G * d.v5 v) (rel_CPv_conj d G Gi hrel hGi)
  have key : ∀ (i : R9.S3) (t x y : K),
      L3 x' t x y * L3 (cf (fun v => d.P32 v * Gi) i 2) t x y -
        L3 y' t x y * L3 (cf (fun v => d.P32 v * Gi) i 1) t x y =
      L3 (dpC d i) t x y * L3 (cf W 0 0) t x y := by
    intro i t x y
    have h := congrFun (congrFun (hW t x y) i) 0
    simp only [mul_apply3, mul_apply1, Dg_eq, lin3_apply, Dp_apply, hv0, hv1, hv2, L3_zero, L3_neg, mul_zero,
      zero_add] at h
    linear_combination h
  obtain ⟨β₁, β₂, hw⟩ := span3 x' y' (cf W 0 0) hli fun t x y hx hy => by
    by_contra hne
    have hD : ∀ i, d.Dp t x y i 0 = 0 := fun i => by
      have := key i t x y
      rw [hx, hy, zero_mul, zero_mul, sub_zero, eq_comm] at this
      rw [Dp_apply]
      exact (mul_eq_zero.mp this).resolve_right hne
    obtain ⟨rfl, rfl, rfl⟩ := Dp_zero d hrel.hg t x y hD
    exact hne (by simp [L3])
  have hc : ∀ i, ∃ c : K, cf (fun v => d.P32 v * Gi) i 1 + β₂ • dpC d i = c • x' ∧
      cf (fun v => d.P32 v * Gi) i 2 - β₁ • dpC d i = c • y' := fun i =>
    ufd3 x' y' _ _ hli fun t x y => by
      have := key i t x y
      rw [hw, L3_add, L3_smul, L3_smul] at this
      rw [L3_add, sub_eq_add_neg, L3_add, L3_neg, L3_smul, L3_smul]
      linear_combination this
  choose c hc using hc
  refine ⟨![0, -β₂, β₁], fun i => c i / lam, fun t x y i j hj => ?_⟩
  rw [lin3_mul_right, lin3_mul_right, lin3_apply, lin3_apply, Dp_apply]
  rcases fin3_ne0 j hj with rfl | rfl
  · have e : cf (fun v => d.P32 v * Gi) i 1 = c i • x' - β₂ • dpC d i := by rw [← (hc i).1]; abel
    rw [e, hr1, sub_eq_add_neg, L3_add, L3_neg, L3_smul, L3_smul, L3_smul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring
  · have e : cf (fun v => d.P32 v * Gi) i 2 = c i • y' + β₁ • dpC d i := by rw [← (hc i).2]; abel
    rw [e, hr2, L3_add, L3_smul, L3_smul, L3_smul]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring

/-- **`(5, 8)`**: `r_top G⁻¹ = (0, x', y')` and `G v₅ = (v₄, μy', −μx')`, `μ ≠ 0`, give rows `1, 2` of
`G P̃_{B₂,S₁}` equal to `a_j R° − (G v₅)_j c`. -/
theorem build58 [Infinite K] (d : R9.R9Data K) (hrel : d.Rel) (G Gi : Matrix (Fin 3) (Fin 3) K)
    (hGi : Gi * G = 1) (x' y' : Fin 3 → K) (hli : LinearIndependent K ![x', y'])
    (hr0 : cf (fun v => d.rt v * Gi) 0 0 = 0) (hr1 : cf (fun v => d.rt v * Gi) 0 1 = x')
    (hr2 : cf (fun v => d.rt v * Gi) 0 2 = y') (mu : K) (hmu : mu ≠ 0)
    (hv1 : cf (fun v => G * d.v5 v) 1 0 = mu • y') (hv2 : cf (fun v => G * d.v5 v) 2 0 = -(mu • x')) :
    ∃ (a : Fin 3 → K) (c : R9.S3 → K), ∀ (t x y : K) (j : Fin 3) (k : R9.S3), j ≠ 0 →
      (G * Syz.SEP.lin3 d.P21 t x y) j k = a j * d.Ro t x y 0 k - (G * Syz.SEP.lin3 d.v5 t x y) j 0 * c k := by
  obtain ⟨F, hF⟩ := claimA_left_quad d hrel.hRQ (fun v => d.rt v * Gi) (fun v => G * d.P21 v)
    (rel_rPQ_conj d G Gi hrel hGi)
  have key : ∀ (k : R9.S3) (t x y : K),
      L3 x' t x y * L3 (cf (fun v => G * d.P21 v) 1 k) t x y +
        L3 y' t x y * L3 (cf (fun v => G * d.P21 v) 2 k) t x y =
      L3 (cf F 0 0) t x y * L3 (roC d k) t x y := by
    intro k t x y
    have h := congrFun (congrFun (hF t x y) 0) k
    simp only [mul_apply3, mul_apply1, lin3_apply, Ro_apply, hr0, hr1, hr2, L3_zero, zero_mul, zero_add] at h
    exact h
  obtain ⟨α₁, α₂, hf⟩ := span3 x' y' (cf F 0 0) hli fun t x y hx hy => by
    by_contra hne
    have hR : ∀ k, d.Ro t x y 0 k = 0 := fun k => by
      have := key k t x y
      rw [hx, hy, zero_mul, zero_mul, add_zero, eq_comm] at this
      rw [Ro_apply]
      exact (mul_eq_zero.mp this).resolve_left hne
    obtain ⟨rfl, rfl, rfl⟩ := Ro_zero d t x y hR
    exact hne (by simp [L3])
  have hc : ∀ k, ∃ c : K, -(cf (fun v => G * d.P21 v) 2 k - α₂ • roC d k) = c • x' ∧
      cf (fun v => G * d.P21 v) 1 k - α₁ • roC d k = c • y' := fun k =>
    ufd3 x' y' _ _ hli fun t x y => by
      have := key k t x y
      rw [hf, L3_add, L3_smul, L3_smul] at this
      rw [L3_neg, sub_eq_add_neg, sub_eq_add_neg, L3_add, L3_add, L3_neg, L3_neg, L3_smul, L3_smul]
      linear_combination this
  choose c hc using hc
  refine ⟨![0, α₁, α₂], fun k => -c k / mu, fun t x y j k hj => ?_⟩
  rw [lin3_mul_left, lin3_mul_left, lin3_apply, lin3_apply, Ro_apply]
  rcases fin3_ne0 j hj with rfl | rfl
  · have e : cf (fun v => G * d.P21 v) 1 k = α₁ • roC d k + c k • y' := by rw [← (hc k).2]; abel
    rw [e, hv1, L3_add, L3_smul, L3_smul, L3_smul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring
  · have e : cf (fun v => G * d.P21 v) 2 k = α₂ • roC d k - c k • x' := by
      have h1 := (hc k).1
      rw [← h1]
      abel
    rw [e, hv2, sub_eq_add_neg, L3_add, L3_neg, L3_neg, L3_smul, L3_smul, L3_smul]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring

end KDV.R9Alg
