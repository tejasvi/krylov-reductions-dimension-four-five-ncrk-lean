import KDV.SpecSyz
import KDV.ClaimAT

/-!
# Claim A of Proposition 3.1: exactness over `K[t, x, y]`

Let `g` be invertible, `ℓ_i = lf g i` the primed coordinates, and `C = CP g P₁ P₂`, `D = DP g B₁ B₂` with
`C D = 0`. The substitution `X_i ↦ lf g⁻¹ i` followed by `K[X₀, X₁, X₂] ≅ K[X₁, X₂][X₀]` (`finSuccEquiv`) is a ring
isomorphism `Ψ` with `Ψ(ℓ₀) = T`, `Ψ(ℓ₁) = x`, `Ψ(ℓ₂) = y` (`Ψ_lf₀`–`Ψ_lf₂`); it maps `C, D` to the matrices
`C(T), D(T)` of `ClaimAT` (`CP_map`, `DP_map`), so `ker C = im D` (`exists_poly`). If `z ∈ ker C` is homogeneous
of degree `d + 1` and `z = D w`, then `z = D w_d` for the degree-`d` component `w_d` of `w`, since the entries of
`D` are homogeneous of degree `1` (`hc_mulVec`, `DP_hom`).
-/

namespace KDV.ClaimA

open Matrix MvPolynomial

variable {K : Type} [Field K]

/-! ### Linear changes of coordinates -/

theorem aeval_lf (h g : Matrix (Fin 3) (Fin 3) K) (i : Fin 3) :
    MvPolynomial.aeval (Syz.lf h) (Syz.lf g i) = Syz.lf (g * h) i := by
  simp only [Syz.lf, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem lf_one (i : Fin 3) : Syz.lf (1 : Matrix (Fin 3) (Fin 3) K) i = X i := by
  simp [Syz.lf, Matrix.one_apply]

theorem lf_hom (g : Matrix (Fin 3) (Fin 3) K) (i : Fin 3) : (Syz.lf g i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

/-- The ring isomorphism `K[X₀, X₁, X₂] ≅ K[X₁, X₂][T]` with `lf g 0 ↦ T`, `lf g 1 ↦ X₁`, `lf g 2 ↦ X₂`. -/
noncomputable def Ψ (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) :
    MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  (AlgEquiv.ofAlgHom (MvPolynomial.aeval (Syz.lf g⁻¹)) (MvPolynomial.aeval (Syz.lf g))
    (MvPolynomial.algHom_ext fun i => by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
      rw [aeval_lf, Matrix.mul_nonsing_inv _ hg, lf_one])
    (MvPolynomial.algHom_ext fun i => by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
      rw [aeval_lf, Matrix.nonsing_inv_mul _ hg, lf_one])).trans (MvPolynomial.finSuccEquiv K 2)

/-- `Ψ` as a ring homomorphism. -/
noncomputable def Ψr (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) :
    MvPolynomial (Fin 3) K →+* Polynomial (MvPolynomial (Fin 2) K) :=
  (Ψ g hg).toRingEquiv.toRingHom

section Psi

variable (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det)

theorem Ψr_apply (p : MvPolynomial (Fin 3) K) : Ψr g hg p = Ψ g hg p := rfl

theorem Ψ_lf (i : Fin 3) : Ψr g hg (Syz.lf g i) = MvPolynomial.finSuccEquiv K 2 (X i) := by
  show MvPolynomial.finSuccEquiv K 2 (MvPolynomial.aeval (Syz.lf g⁻¹) (Syz.lf g i)) = _
  rw [aeval_lf, Matrix.mul_nonsing_inv _ hg, lf_one]

theorem Ψ_lf₀ : Ψr g hg (Syz.lf g 0) = Polynomial.X := by
  rw [Ψ_lf, MvPolynomial.finSuccEquiv_X_zero]

theorem Ψ_lf₁ : Ψr g hg (Syz.lf g 1) = Polynomial.C (X 0) := by
  rw [Ψ_lf, show (1 : Fin 3) = (0 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]

theorem Ψ_lf₂ : Ψr g hg (Syz.lf g 2) = Polynomial.C (X 1) := by
  rw [Ψ_lf, show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]

theorem Ψ_C (c : K) : Ψr g hg (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  have e : (MvPolynomial.C c : MvPolynomial (Fin 3) K) = algebraMap K _ c := by rw [MvPolynomial.algebraMap_eq]
  rw [Ψr_apply, e, AlgEquiv.commutes, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

end Psi

theorem map_one_apply {R S : Type} [Semiring R] [Semiring S] {n : Type} [DecidableEq n] (f : R →+* S) (i j : n) :
    f ((1 : Matrix n n R) i j) = (1 : Matrix n n S) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-! ### The matrices `C` and `D` in the coordinates `(T, x, y)` -/

/-- `P(x, y) = x P₁ + y P₂` over `K[x, y]`. -/
noncomputable def Pxy {n : Type} (P₁ P₂ : Matrix n n K) : Matrix n n (MvPolynomial (Fin 2) K) :=
  (X 0 : MvPolynomial (Fin 2) K) • P₁.map MvPolynomial.C + (X 1 : MvPolynomial (Fin 2) K) • P₂.map MvPolynomial.C

theorem CP_map {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det)
    (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) :
    (Syz.CP g P₁ P₂).map (Ψr g hg) = ClaimAT.CT (Pxy P₁ P₂) (X 0) (X 1) := by
  refine Matrix.ext fun i j => ?_
  rcases j with j | j
  · simp [Syz.CP, ClaimAT.CT, Pxy, Ψ_lf₀, Ψ_lf₁, Ψ_lf₂, Ψ_C, map_one_apply, add_assoc]
  · rcases i with i | i
    · simp [Syz.CP, ClaimAT.CT, ClaimAT.J, Ψ_lf₁, map_one_apply]
    · simp [Syz.CP, ClaimAT.CT, ClaimAT.J, Ψ_lf₂, map_one_apply]

theorem DP_map {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) (B₁ B₂ : Matrix (Fin k) (Fin k) K) :
    (Syz.DP g B₁ B₂).map (Ψr g hg) = ClaimAT.DT (Pxy B₁ B₂) (X 0) (X 1) := by
  refine Matrix.ext fun i j => ?_
  rcases i with (i | i) | i
  · simp [Syz.DP, ClaimAT.DT, ClaimAT.J, Ψ_lf₁, map_one_apply]
  · simp [Syz.DP, ClaimAT.DT, ClaimAT.J, Ψ_lf₂, map_one_apply]
  · simp [Syz.DP, ClaimAT.DT, Pxy, Ψ_lf₀, Ψ_lf₁, Ψ_lf₂, Ψ_C, map_one_apply, add_assoc]

theorem CT_DT_eq_zero {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det)
    (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (B₁ B₂ : Matrix (Fin k) (Fin k) K)
    (hCD : Syz.CP g P₁ P₂ * Syz.DP g B₁ B₂ = 0) :
    ClaimAT.CT (Pxy P₁ P₂) (X 0 : MvPolynomial (Fin 2) K) (X 1) * ClaimAT.DT (Pxy B₁ B₂) (X 0) (X 1) = 0 := by
  rw [← CP_map g hg, ← DP_map g hg, ← Matrix.map_mul, hCD, Matrix.map_zero _ (map_zero _)]

theorem CT_mulVec_map {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det)
    (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (z : (Fin k ⊕ Fin k) ⊕ Fin k → MvPolynomial (Fin 3) K)
    (hz : Syz.CP g P₁ P₂ *ᵥ z = 0) :
    ClaimAT.CT (Pxy P₁ P₂) (X 0 : MvPolynomial (Fin 2) K) (X 1) *ᵥ (fun j => Ψr g hg (z j)) = 0 := by
  funext i
  have h := congrArg (Ψr g hg) (congrFun hz i)
  rw [RingHom.map_mulVec, CP_map g hg, Pi.zero_apply, map_zero] at h
  rw [Pi.zero_apply, ← h]
  rfl

theorem DP_mulVec_map {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) (B₁ B₂ : Matrix (Fin k) (Fin k) K)
    (w : Fin k → MvPolynomial (Fin 3) K) (i : (Fin k ⊕ Fin k) ⊕ Fin k) :
    Ψr g hg ((Syz.DP g B₁ B₂ *ᵥ w) i) =
      (ClaimAT.DT (Pxy B₁ B₂) (X 0 : MvPolynomial (Fin 2) K) (X 1) *ᵥ fun j => Ψr g hg (w j)) i := by
  rw [RingHom.map_mulVec, DP_map g hg]
  rfl

/-- **Exactness** over `K[t, x, y]`: `C z = 0 → z = D w`. -/
theorem exists_poly {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det)
    (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (B₁ B₂ : Matrix (Fin k) (Fin k) K)
    (hCD : Syz.CP g P₁ P₂ * Syz.DP g B₁ B₂ = 0) (z : (Fin k ⊕ Fin k) ⊕ Fin k → MvPolynomial (Fin 3) K)
    (hz : Syz.CP g P₁ P₂ *ᵥ z = 0) : ∃ w, z = Syz.DP g B₁ B₂ *ᵥ w := by
  obtain ⟨w', hw'⟩ := ClaimAT.exact_T' (MvPolynomial.X_ne_zero 0) (CT_DT_eq_zero g hg P₁ P₂ B₁ B₂ hCD) _
    (CT_mulVec_map g hg P₁ P₂ z hz)
  refine ⟨fun j => (Ψ g hg).symm (w' j), ?_⟩
  funext i
  apply (Ψ g hg).injective
  rw [← Ψr_apply, ← Ψr_apply, DP_mulVec_map]
  have e : (fun j => Ψr g hg ((Ψ g hg).symm (w' j))) = w' := by
    funext j
    rw [Ψr_apply, AlgEquiv.apply_symm_apply]
  rw [e, ← hw']

/-! ### Homogeneous components -/

theorem hc_mul {σ : Type} (h p : MvPolynomial σ K) (hh : h.IsHomogeneous 1) (d : ℕ) :
    homogeneousComponent (d + 1) (h * p) = h * homogeneousComponent d p := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [Finset.mul_sum, map_sum]
  have e : ∀ m ∈ Finset.range (p.totalDegree + 1), homogeneousComponent (d + 1) (h * homogeneousComponent m p) =
      if m = d then h * homogeneousComponent d p else 0 := by
    intro m _
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (hh.mul (homogeneousComponent_isHomogeneous m p)))]
    by_cases hm : m = d
    · rw [hm, ite_eq_left (by omega), ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right hm]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · rw [homogeneousComponent_eq_zero d p (by simp at hd; omega), mul_zero]

theorem hc_mulVec {σ m n : Type} [Fintype n] (M : Matrix m n (MvPolynomial σ K))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) (w : n → MvPolynomial σ K) (d : ℕ) (i : m) :
    homogeneousComponent (d + 1) ((M *ᵥ w) i) = (M *ᵥ fun j => homogeneousComponent d (w j)) i := by
  simp only [Matrix.mulVec, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => hc_mul _ _ (hM i j) d

theorem one_hom {σ n : Type} [DecidableEq n] (i j : n) :
    ((1 : Matrix n n (MvPolynomial σ K)) i j).IsHomogeneous 0 := by
  rw [Matrix.one_apply]
  split_ifs
  · exact isHomogeneous_one _ _
  · exact isHomogeneous_zero _ _ 0

theorem DP_hom {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (B₁ B₂ : Matrix (Fin k) (Fin k) K) (i : (Fin k ⊕ Fin k) ⊕ Fin k)
    (j : Fin k) : ((Syz.DP g B₁ B₂) i j).IsHomogeneous 1 := by
  rcases i with (i | i) | i
  · simp only [Syz.DP, Matrix.fromRows_apply_inl, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((lf_hom g 1).mul (one_hom i j)).neg
  · simp only [Syz.DP, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact ((lf_hom g 2).mul (one_hom i j)).neg
  · simp only [Syz.DP, Matrix.fromRows_apply_inr, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    exact (((lf_hom g 0).mul (one_hom i j)).add ((lf_hom g 1).mul (isHomogeneous_C _ _))).add
      ((lf_hom g 2).mul (isHomogeneous_C _ _))

/-- **Claim A** (`stmt_claimA`). -/
theorem claimA : Syz.stmt_claimA := by
  intro K _ k g hg P₁ P₂ B₁ B₂ hCD d z hz hCz
  obtain ⟨w₀, hw₀⟩ := exists_poly g hg P₁ P₂ B₁ B₂ hCD z hCz
  refine ⟨fun j => homogeneousComponent d (w₀ j), fun j => homogeneousComponent_isHomogeneous d _, ?_⟩
  funext i
  rw [← hc_mulVec (Syz.DP g B₁ B₂) (DP_hom g B₁ B₂) w₀ d i, ← hw₀, homogeneousComponent_eq_self (hz i)]

end KDV.ClaimA
