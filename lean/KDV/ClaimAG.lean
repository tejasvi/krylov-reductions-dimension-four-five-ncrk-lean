import KDV.SpecSyzGen
import KDV.ClaimA
import KDV.ClaimATG
import KDV.StageF

/-!
# Claim A of Proposition 3.1 in general form

Let `C = CPG g ε z₀ P₁ P₂`, `D = DPG g ε z₀ B₁ B₂` over `K[t, x, y]` with `C D = 0`, `g` invertible. The ring
isomorphism `Ψ : K[X₀, X₁, X₂] ≅ K[X₁, X₂][T]` of `ClaimA` (`lf g 0 ↦ T`, `lf g 1 ↦ x`, `lf g 2 ↦ y`) maps `C, D`
to `C(T) = (T + P | J)`, `D(T) = (−J; T + B)` of `ClaimATG` with `J = L(x, y)ᵀ` (`CPG_map`, `DPG_map`). `J` is
injective over `K[x, y]`: `c L(x, y) = 0` gives `c = c L H = 0` over `K(x, y)` for a right inverse `H` of the padded
`L` (`Jxy_inj`, `StageF.hL_pad`). So `ker C = im D` (`exists_poly_gen`), and the degree drop follows from the
homogeneity of the entries of `D` (`DPG_hom`).
-/

namespace KDV.ClaimAG

open Matrix MvPolynomial KDV.ClaimA

variable {K : Type} [Field K]

/-- `J = L(x, y)ᵀ` over `K[x, y]`. -/
noncomputable def Jxy {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) :
    Matrix (SyzGen.XI ε z0) (SyzGen.YI ε) (MvPolynomial (Fin 2) K) :=
  (Krylov.genP (Krylov.LpadX (K := K) ε z0) (Krylov.LpadY (K := K) ε z0))ᵀ

/-- `L(x, y)ᵀ` is injective over `K[x, y]`. -/
theorem Jxy_inj {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (c : SyzGen.YI ε → MvPolynomial (Fin 2) K)
    (h : Jxy ε z0 *ᵥ c = 0) : c = 0 := by
  obtain ⟨H, hH⟩ := StageF.hL_pad (K := K) ε z0
  have h1 : c ᵥ* Krylov.genP (Krylov.LpadX (K := K) ε z0) (Krylov.LpadY (K := K) ε z0) = 0 := by
    rw [← Matrix.mulVec_transpose]
    exact h
  have h2 : (algebraMap (MvPolynomial (Fin 2) K) (Krylov.GF K) ∘ c) ᵥ*
      Krylov.gen (Krylov.LpadX (K := K) ε z0) (Krylov.LpadY (K := K) ε z0) = 0 := by
    rw [Krylov.gen_eq_map]
    funext j
    rw [← RingHom.map_vecMul, h1, Pi.zero_apply, map_zero, Pi.zero_apply]
  have h3 : algebraMap (MvPolynomial (Fin 2) K) (Krylov.GF K) ∘ c = 0 := by
    have := congrArg (fun v => v ᵥ* H) h2
    simp only [Matrix.vecMul_vecMul, hH, Matrix.vecMul_one, Matrix.zero_vecMul] at this
    exact this
  funext j
  have := congrFun h3 j
  exact IsFractionRing.injective (MvPolynomial (Fin 2) K) (Krylov.GF K) (by simpa using this)

theorem CPG_map {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) (ε : Fin m → ℕ) (z0 : ℕ)
    (P₁ P₂ : Matrix (SyzGen.XI ε z0) (SyzGen.XI ε z0) K) :
    (SyzGen.CPG g ε z0 P₁ P₂).map (Ψr g hg) = ClaimATG.CT (Pxy P₁ P₂) (Jxy ε z0) := by
  refine Matrix.ext fun i j => ?_
  rcases j with j | j
  · simp [SyzGen.CPG, ClaimATG.CT, Pxy, Ψ_lf₀, Ψ_lf₁, Ψ_lf₂, Ψ_C, map_one_apply, add_assoc]
  · simp [SyzGen.CPG, ClaimATG.CT, Jxy, Krylov.genP, Ψ_lf₁, Ψ_lf₂, Ψ_C]

theorem DPG_map {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) (ε : Fin m → ℕ) (z0 : ℕ)
    (B₁ B₂ : Matrix (SyzGen.YI ε) (SyzGen.YI ε) K) :
    (SyzGen.DPG g ε z0 B₁ B₂).map (Ψr g hg) = ClaimATG.DT (Pxy B₁ B₂) (Jxy ε z0) := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i
  · simp [SyzGen.DPG, ClaimATG.DT, Jxy, Krylov.genP, Ψ_lf₁, Ψ_lf₂, Ψ_C]
  · simp [SyzGen.DPG, ClaimATG.DT, Pxy, Ψ_lf₀, Ψ_lf₁, Ψ_lf₂, Ψ_C, map_one_apply, add_assoc]

theorem CT_DT_eq_zero {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) (ε : Fin m → ℕ) (z0 : ℕ)
    (P₁ P₂ : Matrix (SyzGen.XI ε z0) (SyzGen.XI ε z0) K) (B₁ B₂ : Matrix (SyzGen.YI ε) (SyzGen.YI ε) K)
    (hCD : SyzGen.CPG g ε z0 P₁ P₂ * SyzGen.DPG g ε z0 B₁ B₂ = 0) :
    ClaimATG.CT (Pxy P₁ P₂) (Jxy ε z0) * ClaimATG.DT (Pxy B₁ B₂) (Jxy (K := K) ε z0) = 0 := by
  rw [← CPG_map g hg, ← DPG_map g hg, ← Matrix.map_mul, hCD, Matrix.map_zero _ (map_zero _)]

theorem CT_mulVec_map {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) (ε : Fin m → ℕ) (z0 : ℕ)
    (P₁ P₂ : Matrix (SyzGen.XI ε z0) (SyzGen.XI ε z0) K)
    (z : SyzGen.XI ε z0 ⊕ SyzGen.YI ε → MvPolynomial (Fin 3) K) (hz : SyzGen.CPG g ε z0 P₁ P₂ *ᵥ z = 0) :
    ClaimATG.CT (Pxy P₁ P₂) (Jxy ε z0) *ᵥ (fun j => Ψr g hg (z j)) = 0 := by
  funext i
  have h := congrArg (Ψr g hg) (congrFun hz i)
  rw [RingHom.map_mulVec, CPG_map g hg, Pi.zero_apply, map_zero] at h
  rw [Pi.zero_apply, ← h]
  rfl

theorem DP_mulVec_map {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) (ε : Fin m → ℕ) (z0 : ℕ)
    (B₁ B₂ : Matrix (SyzGen.YI ε) (SyzGen.YI ε) K) (w : SyzGen.YI ε → MvPolynomial (Fin 3) K)
    (i : SyzGen.XI ε z0 ⊕ SyzGen.YI ε) :
    Ψr g hg ((SyzGen.DPG g ε z0 B₁ B₂ *ᵥ w) i) =
      (ClaimATG.DT (Pxy B₁ B₂) (Jxy ε z0) *ᵥ fun j => Ψr g hg (w j)) i := by
  rw [RingHom.map_mulVec, DPG_map g hg]
  rfl

/-- **Exactness** over `K[t, x, y]`: `C z = 0 → z = D w`. -/
theorem exists_poly_gen {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (hg : IsUnit g.det) (ε : Fin m → ℕ) (z0 : ℕ)
    (P₁ P₂ : Matrix (SyzGen.XI ε z0) (SyzGen.XI ε z0) K) (B₁ B₂ : Matrix (SyzGen.YI ε) (SyzGen.YI ε) K)
    (hCD : SyzGen.CPG g ε z0 P₁ P₂ * SyzGen.DPG g ε z0 B₁ B₂ = 0)
    (z : SyzGen.XI ε z0 ⊕ SyzGen.YI ε → MvPolynomial (Fin 3) K) (hz : SyzGen.CPG g ε z0 P₁ P₂ *ᵥ z = 0) :
    ∃ w, z = SyzGen.DPG g ε z0 B₁ B₂ *ᵥ w := by
  obtain ⟨w', hw'⟩ := ClaimATG.exact_T' (Jxy_inj ε z0) (CT_DT_eq_zero g hg ε z0 P₁ P₂ B₁ B₂ hCD) _
    (CT_mulVec_map g hg ε z0 P₁ P₂ z hz)
  refine ⟨fun j => (Ψ g hg).symm (w' j), ?_⟩
  funext i
  apply (Ψ g hg).injective
  rw [← Ψr_apply, ← Ψr_apply, DP_mulVec_map]
  have e : (fun j => Ψr g hg ((Ψ g hg).symm (w' j))) = w' := by
    funext j
    rw [Ψr_apply, AlgEquiv.apply_symm_apply]
  rw [e, ← hw']

theorem DPG_hom {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (ε : Fin m → ℕ) (z0 : ℕ)
    (B₁ B₂ : Matrix (SyzGen.YI ε) (SyzGen.YI ε) K) (i : SyzGen.XI ε z0 ⊕ SyzGen.YI ε) (j : SyzGen.YI ε) :
    ((SyzGen.DPG g ε z0 B₁ B₂) i j).IsHomogeneous 1 := by
  rcases i with i | i
  · simp only [SyzGen.DPG, Matrix.fromRows_apply_inl, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.transpose_apply, smul_eq_mul]
    exact (((lf_hom g 1).mul (isHomogeneous_C _ _)).add ((lf_hom g 2).mul (isHomogeneous_C _ _))).neg
  · simp only [SyzGen.DPG, Matrix.fromRows_apply_inr, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    exact (((lf_hom g 0).mul (one_hom i j)).add ((lf_hom g 1).mul (isHomogeneous_C _ _))).add
      ((lf_hom g 2).mul (isHomogeneous_C _ _))

/-- **Claim A** in general form (`stmt_claimA_gen`). -/
theorem claimA_gen : SyzGen.stmt_claimA_gen := by
  intro K _ m ε z0 _ g hg P₁ P₂ B₁ B₂ hCD d z hz hCz
  obtain ⟨w₀, hw₀⟩ := exists_poly_gen g hg ε z0 P₁ P₂ B₁ B₂ hCD z hCz
  refine ⟨fun j => homogeneousComponent d (w₀ j), fun j => homogeneousComponent_isHomogeneous d _, ?_⟩
  funext i
  rw [← hc_mulVec (SyzGen.DPG g ε z0 B₁ B₂) (DPG_hom g ε z0 B₁ B₂) w₀ d i, ← hw₀,
    homogeneousComponent_eq_self (hz i)]

end KDV.ClaimAG
