import KDV.TCoef

/-!
# Coefficient extraction and spans for general index types

Versions of `TCoef.tcoef`, `TCoef.colspan_le`, `TCoef.finrank_sup_map_ge` and `TCoef.drow_ge` for arbitrary finite
index types (the terminal Krylov configuration is indexed by `Σ`- and `⊕`-types):

* `tcoefG`: if `(t A₀ + x A₁ + y A₂)(t + x P₁ + y P₂) + (t B₀ + x B₁ + y B₂)(x L_x + y L_y) = 0` identically and
  `x L_x + y L_y` has a right inverse over `K(x, y)`, then `A₀ = 0`, `A₁ = −B₀ L_x`, `A₂ = −B₀ L_y` and
  `v B₀ = 0 ⇒ v B₁ = v B₂ = 0`;
* `colspanG`: the column spaces of `(t A₀ + x A₁ + y A₂ | t B₀ + x B₁ + y B₂)` span a space of dimension `≤ rank B₀`;
* `drowG`: their row spaces span a space of dimension `≥ 3 rank B₀ + c − 2|o|` when the covectors
  `u₁ L_x + u₂ L_y` span a space of dimension `≥ c`.
-/

namespace KDV.StageF

open Matrix Module MLNC KDV.Krylov

variable {K : Type} [Field K]

/-! ### Coefficient extraction and spans for general index types -/

section General

variable {m n o : Type} [Fintype m] [Fintype n] [Fintype o]

theorem eq_zero_of_mul_LG [Infinite K] [DecidableEq o] {l : Type} {Lx Ly : Matrix o n K}
    (hL : ∃ H : Matrix n o (GF K), gen Lx Ly * H = 1) {M₁ M₂ : Matrix l o K}
    (h : ∀ x y : K, (x • M₁ + y • M₂) * (x • Lx + y • Ly) = 0) : M₁ = 0 ∧ M₂ = 0 := by
  obtain ⟨H, hH⟩ := hL
  apply gen_eq_zero
  have h0 := TCoef.gen_mul_eq_zero M₁ M₂ Lx Ly h
  calc gen M₁ M₂ = gen M₁ M₂ * (gen Lx Ly * H) := by rw [hH, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]

/-- **Coefficient extraction** for general index types. -/
theorem tcoefG [Infinite K] [DecidableEq n] [DecidableEq o] {A₀ A₁ A₂ : Matrix m n K} {B₀ B₁ B₂ : Matrix m o K}
    {P₁ P₂ : Matrix n n K}
    {Lx Ly : Matrix o n K} (hL : ∃ H : Matrix n o (GF K), gen Lx Ly * H = 1)
    (h : ∀ t x y : K, (t • A₀ + x • A₁ + y • A₂) * (t • (1 : Matrix n n K) + x • P₁ + y • P₂) +
      (t • B₀ + x • B₁ + y • B₂) * (x • Lx + y • Ly) = 0) :
    A₀ = 0 ∧ A₁ = -(B₀ * Lx) ∧ A₂ = -(B₀ * Ly) ∧ ∀ v : m → K, v ᵥ* B₀ = 0 → v ᵥ* B₁ = 0 ∧ v ᵥ* B₂ = 0 := by
  have hA₀ : A₀ = 0 := by simpa using h 1 0 0
  have hA₁ : A₁ = -(B₀ * Lx) := by
    have e1 : A₁ * (1 + P₁) + (B₀ + B₁) * Lx = 0 := by simpa [hA₀] using h 1 1 0
    have e0 : A₁ * P₁ + B₁ * Lx = 0 := by simpa [hA₀] using h 0 1 0
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul] at e1
    rw [eq_neg_iff_add_eq_zero]
    calc A₁ + B₀ * Lx = (A₁ + A₁ * P₁ + (B₀ * Lx + B₁ * Lx)) - (A₁ * P₁ + B₁ * Lx) := by abel
      _ = 0 := by rw [e1, e0, sub_zero]
  have hA₂ : A₂ = -(B₀ * Ly) := by
    have e1 : A₂ * (1 + P₂) + (B₀ + B₂) * Ly = 0 := by simpa [hA₀] using h 1 0 1
    have e0 : A₂ * P₂ + B₂ * Ly = 0 := by simpa [hA₀] using h 0 0 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul] at e1
    rw [eq_neg_iff_add_eq_zero]
    calc A₂ + B₀ * Ly = (A₂ + A₂ * P₂ + (B₀ * Ly + B₂ * Ly)) - (A₂ * P₂ + B₂ * Ly) := by abel
      _ = 0 := by rw [e1, e0, sub_zero]
  refine ⟨hA₀, hA₁, hA₂, fun v hv => ?_⟩
  let Vm : Matrix (Fin 1) m K := Matrix.of fun _ => v
  have hVB : ∀ B : Matrix m o K, Vm * B = Matrix.of fun _ => v ᵥ* B := fun B => by
    ext i j
    rfl
  have hVB₀ : Vm * B₀ = 0 := by
    rw [hVB, hv]
    ext i j
    rfl
  have hG : ∀ x y : K, (x • A₁ + y • A₂) * (x • P₁ + y • P₂) + (x • B₁ + y • B₂) * (x • Lx + y • Ly) = 0 :=
    fun x y => by simpa using h 0 x y
  have hVA : ∀ x y : K, Vm * (x • A₁ + y • A₂) = 0 := by
    intro x y
    have e : x • A₁ + y • A₂ = -(B₀ * (x • Lx + y • Ly)) := by
      rw [hA₁, hA₂, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, smul_neg, smul_neg, neg_add]
    rw [e, Matrix.mul_neg, ← Matrix.mul_assoc, hVB₀, Matrix.zero_mul, neg_zero]
  have key : ∀ x y : K, (x • (Vm * B₁) + y • (Vm * B₂)) * (x • Lx + y • Ly) = 0 := by
    intro x y
    have e : x • (Vm * B₁) + y • (Vm * B₂) = Vm * (x • B₁ + y • B₂) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    have h2 : Vm * ((x • A₁ + y • A₂) * (x • P₁ + y • P₂) + (x • B₁ + y • B₂) * (x • Lx + y • Ly)) = 0 := by
      rw [hG x y, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hVA, Matrix.zero_mul, zero_add] at h2
    rw [e, Matrix.mul_assoc]
    exact h2
  obtain ⟨h1, h2⟩ := eq_zero_of_mul_LG hL key
  rw [hVB] at h1 h2
  exact ⟨funext fun j => congrFun (congrFun h1 0) j, funext fun j => congrFun (congrFun h2 0) j⟩

/-- The column spaces of `(t A₀ + x A₁ + y A₂ | t B₀ + x B₁ + y B₂)` span a space of dimension `≤ rank B₀`. -/
theorem colspanG [DecidableEq m] {A₀ A₁ A₂ : Matrix m n K} {B₀ B₁ B₂ : Matrix m o K} {Lx Ly : Matrix o n K}
    (hA₀ : A₀ = 0) (hA₁ : A₁ = -(B₀ * Lx)) (hA₂ : A₂ = -(B₀ * Ly))
    (hB : ∀ v : m → K, v ᵥ* B₀ = 0 → v ᵥ* B₁ = 0 ∧ v ᵥ* B₂ = 0) :
    finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range (Matrix.fromCols (t • A₀ + x • A₁ + y • A₂) (t • B₀ + x • B₁ + y • B₂)).mulVecLin)) ≤ B₀.rank := by
  have hle : Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range (Matrix.fromCols (t • A₀ + x • A₁ + y • A₂) (t • B₀ + x • B₁ + y • B₂)).mulVecLin) ≤
      Span1.perp (LinearMap.ker B₀ᵀ.mulVecLin) := by
    rw [Submodule.span_le]
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_range] at hw
    obtain ⟨t, x, y, u, rfl⟩ := hw
    rw [SetLike.mem_coe, Span1.mem_perp]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hv
    obtain ⟨h1, h2⟩ := hB v hv
    have hRA : t • A₀ + x • A₁ + y • A₂ = -(B₀ * (x • Lx + y • Ly)) := by
      rw [hA₀, hA₁, hA₂, smul_zero, zero_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, smul_neg,
        smul_neg, neg_add]
    have hvA : v ᵥ* (t • A₀ + x • A₁ + y • A₂) = 0 := by
      rw [hRA, Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul, neg_zero]
    have hvB : v ᵥ* (t • B₀ + x • B₁ + y • B₂) = 0 := by
      rw [Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_smul, hv, h1,
        h2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]
    show (Matrix.fromCols (t • A₀ + x • A₁ + y • A₂) (t • B₀ + x • B₁ + y • B₂) *ᵥ u) ⬝ᵥ v = 0
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_fromCols, hvA, hvB, Sum.elim_zero_zero,
      zero_dotProduct]
  have h1 := Submodule.finrank_mono hle
  have h2 := Span1.finrank_perp (LinearMap.ker B₀ᵀ.mulVecLin)
  have h3 := LinearMap.finrank_range_add_finrank_ker B₀ᵀ.mulVecLin
  have h4 : finrank K (LinearMap.range B₀ᵀ.mulVecLin) = B₀.rank := Matrix.rank_transpose B₀
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

/-- `dim (V L_x + V L_y) ≥ dim (K^o L_x + K^o L_y) − 2 codim V`. -/
theorem finrank_sup_map_geG {N : Type} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (fx fy : (o → K) →ₗ[K] N) (V : Submodule K (o → K)) :
    finrank K (LinearMap.range fx ⊔ LinearMap.range fy : Submodule K N) ≤
      finrank K (V.map fx ⊔ V.map fy : Submodule K N) + 2 * (Fintype.card o - finrank K V) := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl V
  have hx : LinearMap.range fx = V.map fx ⊔ T.map fx := by
    rw [← Submodule.map_sup, hT.sup_eq_top, Submodule.map_top]
  have hy : LinearMap.range fy = V.map fy ⊔ T.map fy := by
    rw [← Submodule.map_sup, hT.sup_eq_top, Submodule.map_top]
  have hle : LinearMap.range fx ⊔ LinearMap.range fy ≤ (V.map fx ⊔ V.map fy) ⊔ (T.map fx ⊔ T.map fy) := by
    rw [hx, hy]
    exact sup_le (sup_le_sup le_sup_left le_sup_left) (sup_le_sup le_sup_right le_sup_right)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (V.map fx ⊔ V.map fy) (T.map fx ⊔ T.map fy)
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (T.map fx) (T.map fy)
  have h4 := Submodule.finrank_map_le fx T
  have h5 := Submodule.finrank_map_le fy T
  have h6 := Submodule.finrank_add_eq_of_isCompl hT
  rw [Module.finrank_fintype_fun_eq_card] at h6
  omega

/-- **Row spans**: `d_row(t A₀ + x A₁ + y A₂ | t B₀ + x B₁ + y B₂) ≥ 3 rank B₀ + c − 2 |o|`. -/
theorem drowG [DecidableEq o] (Lx Ly : Matrix o n K) {c : ℕ}
    (hΦ : c ≤ finrank K (LinearMap.range (Lx.vecMulLinear.coprod Ly.vecMulLinear)))
    {A₀ A₁ A₂ : Matrix m n K} {B₀ B₁ B₂ : Matrix m o K}
    (hA₀ : A₀ = 0) (hA₁ : A₁ = -(B₀ * Lx)) (hA₂ : A₂ = -(B₀ * Ly)) :
    3 * B₀.rank + c ≤ finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range (Matrix.fromCols (t • A₀ + x • A₁ + y • A₂) (t • B₀ + x • B₁ + y • B₂))ᵀ.mulVecLin)) +
        2 * Fintype.card o := by
  set U := Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range (Matrix.fromCols (t • A₀ + x • A₁ + y • A₂) (t • B₀ + x • B₁ + y • B₂))ᵀ.mulVecLin) with hU
  have hmemU : ∀ t x y : K, ∀ v : m → K,
      v ᵥ* Matrix.fromCols (t • A₀ + x • A₁ + y • A₂) (t • B₀ + x • B₁ + y • B₂) ∈ U := by
    intro t x y v
    rw [← Matrix.mulVec_transpose]
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, v, rfl⟩⟩⟩)
  let π₁ : (n ⊕ o → K) →ₗ[K] (n → K) := LinearMap.funLeft K K Sum.inl
  let V : Submodule K (o → K) := LinearMap.range B₀ᵀ.mulVecLin
  have hV : finrank K V = B₀.rank := Matrix.rank_transpose B₀
  have hVr : B₀.rank ≤ Fintype.card o := Matrix.rank_le_card_width B₀
  have himg : (V.map Lx.vecMulLinear ⊔ V.map Ly.vecMulLinear : Submodule K (n → K)) ≤ U.map π₁ := by
    refine sup_le (Submodule.map_le_iff_le_comap.mpr fun w hw => ?_)
      (Submodule.map_le_iff_le_comap.mpr fun w hw => ?_)
    · obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
      refine Submodule.mem_map.mpr ⟨_, hmemU 0 (-1) 0 v, ?_⟩
      show (v ᵥ* Matrix.fromCols _ _) ∘ Sum.inl = (B₀ᵀ *ᵥ v) ᵥ* Lx
      rw [Matrix.vecMul_fromCols, Sum.elim_comp_inl, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, hA₀, hA₁,
        smul_zero, zero_add, zero_smul, add_zero, neg_one_smul, neg_neg]
    · obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
      refine Submodule.mem_map.mpr ⟨_, hmemU 0 0 (-1) v, ?_⟩
      show (v ᵥ* Matrix.fromCols _ _) ∘ Sum.inl = (B₀ᵀ *ᵥ v) ᵥ* Ly
      rw [Matrix.vecMul_fromCols, Sum.elim_comp_inl, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, hA₀, hA₂,
        smul_zero, zero_add, zero_smul, zero_add, neg_one_smul, neg_neg]
  let ι₂ : (o → K) →ₗ[K] (n ⊕ o → K) :=
    (LinearEquiv.sumArrowLequivProdArrow n o K K).symm.toLinearMap ∘ₗ LinearMap.inr K _ _
  have hι₂ : ∀ b, ι₂ b = Sum.elim (0 : n → K) b := fun b => by
    funext z
    rcases z with z | z <;> rfl
  have hι₂inj : Function.Injective ι₂ := by
    intro a a' h
    have := congrArg (fun f => f ∘ Sum.inr) ((hι₂ a).symm.trans (h.trans (hι₂ a')))
    simpa using this
  have hker : V.map ι₂ ≤ U ⊓ LinearMap.ker π₁ := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hb
    refine ⟨?_, ?_⟩
    · have h := hmemU 1 0 0 v
      rw [Matrix.vecMul_fromCols, hA₀] at h
      simp only [one_smul, zero_smul, add_zero, Matrix.vecMul_zero] at h
      rw [hι₂, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      exact h
    · show π₁ (ι₂ (B₀ᵀ.mulVecLin v)) = 0
      rw [hι₂]
      rfl
  have h1 : c ≤ finrank K (V.map Lx.vecMulLinear ⊔ V.map Ly.vecMulLinear : Submodule K (n → K)) +
      2 * (Fintype.card o - finrank K V) := by
    rw [LinearMap.range_coprod] at hΦ
    exact hΦ.trans (finrank_sup_map_geG _ _ V)
  have h2 := Submodule.finrank_mono himg
  have h3 := Residual.finrank_map_add_inf_ker_le π₁ U
  have h4 := Submodule.finrank_mono hker
  have h5 : finrank K (V.map ι₂) = finrank K V :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ι₂ hι₂inj V)).symm
  omega

end General

end KDV.StageF
