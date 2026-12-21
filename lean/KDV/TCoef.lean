import KDV.KrylovGen
import KDV.Span1
import KDV.ResidualCol
import KDV.LBlock

/-!
# Coefficient extraction and row spans for the Krylov stages

*Coefficient extraction* (`tcoef`). Over an infinite field, let
`(t A₀ + x A₁ + y A₂)(t I + x P₁ + y P₂) + (t B₀ + x B₁ + y B₂)(x L_x + y L_y) = 0` identically, where the pencil
`x L_x + y L_y` has a right inverse over `K(x, y)`. Then `A₀ = 0` (at `(1, 0, 0)`), `A₁ = −B₀ L_x` and
`A₂ = −B₀ L_y` (the `t¹`-coefficients, from `(1, 1, 0) − (0, 1, 0)` and `(1, 0, 1) − (0, 0, 1)`), and every row
vector `v` with `v B₀ = 0` has `v B₁ = v B₂ = 0`. Indeed `v (x B₁ + y B₂)(x L_x + y L_y) = 0` identically, so over
`K(x, y)` the row `v (x B₁ + y B₂)` is killed by a matrix with a right inverse. Hence all column spaces of
`(t A₀ + x A₁ + y A₂ | t B₀ + x B₁ + y B₂)` lie in the annihilator of the left kernel of `B₀`, of dimension
`rank B₀` (`colspan_le`).

*Row spans* (`drow_ge`). If `(u₁, u₂) ↦ u₁ L_x + u₂ L_y` has an image of dimension `≥ c` and `V ⊆ K^{r₁}` has
codimension `e`, then `V L_x + V L_y` has dimension `≥ c − 2e` (`finrank_sup_map_ge`). For the padded `L`-form the
image is the space of covectors vanishing on the `z₀` zero columns, of dimension `r₁ + k` (`finrank_range_padded`).
With `V` = the row space of `B₀`, the rows of `t A₀ + x A₁ + y A₂ = −B₀(x L_x + y L_y)` span `V L_x + V L_y`, and the
rows of `(0 | B₀)` lie in the kernel of the projection to the first block, so
`d_row(t A₀ + x A₁ + y A₂ | t B₀ + x B₁ + y B₂) ≥ 3 rank B₀ + c − 2 r₁`.
-/

namespace KDV.TCoef

open Matrix Module MLNC KDV.Krylov

variable {K : Type} [Field K]

/-! ### Generic right inverses -/

theorem gen_mul_eq_zero [Infinite K] {l m n : Type} [Fintype m] (M₁ M₂ : Matrix l m K) (N₁ N₂ : Matrix m n K)
    (h : ∀ x y : K, (x • M₁ + y • M₂) * (x • N₁ + y • N₂) = 0) : gen M₁ M₂ * gen N₁ N₂ = 0 := by
  have hP : genP M₁ M₂ * genP N₁ N₂ = 0 := by
    apply eq_zero_of_eval
    intro pt
    rw [Matrix.map_mul, eval_genP, eval_genP]
    exact h (pt 0) (pt 1)
  rw [gen_eq_map, gen_eq_map, ← Matrix.map_mul, hP]
  ext i j
  simp

/-- If `x L_x + y L_y` has a right inverse over `K(x, y)` and `(x M₁ + y M₂)(x L_x + y L_y) = 0` for all `x, y`, then
`M₁ = M₂ = 0`. -/
theorem eq_zero_of_mul_L [Infinite K] {l : Type} {r₁ s : ℕ} {Lx Ly : Matrix (Fin r₁) (Fin s) K}
    (hL : ∃ H : Matrix (Fin s) (Fin r₁) (GF K), gen Lx Ly * H = 1) {M₁ M₂ : Matrix l (Fin r₁) K}
    (h : ∀ x y : K, (x • M₁ + y • M₂) * (x • Lx + y • Ly) = 0) : M₁ = 0 ∧ M₂ = 0 := by
  obtain ⟨H, hH⟩ := hL
  apply gen_eq_zero
  have h0 := gen_mul_eq_zero M₁ M₂ Lx Ly h
  calc gen M₁ M₂ = gen M₁ M₂ * (gen Lx Ly * H) := by rw [hH, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]

/-! ### D1: coefficient extraction -/

section TCoef

variable {m s r₁ : ℕ} {A₀ A₁ A₂ : Matrix (Fin m) (Fin s) K} {B₀ B₁ B₂ : Matrix (Fin m) (Fin r₁) K}
  {P₁ P₂ : Matrix (Fin s) (Fin s) K} {Lx Ly : Matrix (Fin r₁) (Fin s) K}

/-- **Coefficient extraction** (Lemma 2.2(3), Lemma 2.3(1)). -/
theorem tcoef [Infinite K] (hL : ∃ H : Matrix (Fin s) (Fin r₁) (GF K), gen Lx Ly * H = 1)
    (h : ∀ t x y : K, (t • A₀ + x • A₁ + y • A₂) * (t • (1 : Matrix (Fin s) (Fin s) K) + x • P₁ + y • P₂) +
      (t • B₀ + x • B₁ + y • B₂) * (x • Lx + y • Ly) = 0) :
    A₀ = 0 ∧ A₁ = -(B₀ * Lx) ∧ A₂ = -(B₀ * Ly) ∧ ∀ v : Fin m → K, v ᵥ* B₀ = 0 → v ᵥ* B₁ = 0 ∧ v ᵥ* B₂ = 0 := by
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
  let Vm : Matrix (Fin 1) (Fin m) K := Matrix.of fun _ => v
  have hVB : ∀ B : Matrix (Fin m) (Fin r₁) K, Vm * B = Matrix.of fun _ => v ᵥ* B := fun B => by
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
  obtain ⟨h1, h2⟩ := eq_zero_of_mul_L hL key
  rw [hVB] at h1 h2
  exact ⟨funext fun j => congrFun (congrFun h1 0) j, funext fun j => congrFun (congrFun h2 0) j⟩

/-- All column spaces of `(t A₀ + x A₁ + y A₂ | t B₀ + x B₁ + y B₂)` span a space of dimension `≤ rank B₀`. -/
theorem colspan_le (hA₀ : A₀ = 0) (hA₁ : A₁ = -(B₀ * Lx)) (hA₂ : A₂ = -(B₀ * Ly))
    (hB : ∀ v : Fin m → K, v ᵥ* B₀ = 0 → v ᵥ* B₁ = 0 ∧ v ᵥ* B₂ = 0) :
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

end TCoef

/-! ### D2: row spans -/

/-- `dim (V L_x + V L_y) ≥ dim (K^n L_x + K^n L_y) − 2 codim V`. -/
theorem finrank_sup_map_ge {n : ℕ} {N : Type} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (fx fy : (Fin n → K) →ₗ[K] N) (V : Submodule K (Fin n → K)) :
    finrank K (LinearMap.range fx ⊔ LinearMap.range fy : Submodule K N) ≤
      finrank K (V.map fx ⊔ V.map fy : Submodule K N) + 2 * (n - finrank K V) := by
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
  rw [Module.finrank_fin_fun] at h6
  omega

/-- **D2, first half** (Lemma 2.3(3)): for `V ⊆ K^{r₁}`, `dim (V L_x + V L_y) + 2 codim V ≥ c` when the covectors
`u₁ L_x + u₂ L_y` span a space of dimension `≥ c`. -/
theorem rowspan_L {r₁ : ℕ} {n : Type} [Fintype n] (Lx Ly : Matrix (Fin r₁) n K) {c : ℕ}
    (hΦ : c ≤ finrank K (LinearMap.range (Lx.vecMulLinear.coprod Ly.vecMulLinear))) (V : Submodule K (Fin r₁ → K)) :
    c ≤ finrank K (V.map Lx.vecMulLinear ⊔ V.map Ly.vecMulLinear : Submodule K (n → K)) +
      2 * (r₁ - finrank K V) := by
  rw [LinearMap.range_coprod] at hΦ
  exact hΦ.trans (finrank_sup_map_ge _ _ V)

section Padded

variable {k : ℕ} (ε : Fin k → ℕ) (zr z0 : ℕ)

theorem finrank_colPart : finrank K (LBlock.colPart (K := K) ε z0) = ∑ i, (ε i + 1) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.funLeft K K (Sum.inr : Fin z0 → (Σ i, Fin (ε i + 1)) ⊕ Fin z0))
  have htop : LinearMap.range (LinearMap.funLeft K K (Sum.inr : Fin z0 → (Σ i, Fin (ε i + 1)) ⊕ Fin z0)) = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.funLeft_surjective_of_injective _ _ _ Sum.inr_injective)
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] at h1
  simp only [Fintype.card_fin] at h1
  have e : finrank K (LBlock.colPart (K := K) ε z0) =
      finrank K (LinearMap.ker (LinearMap.funLeft K K (Sum.inr : Fin z0 → (Σ i, Fin (ε i + 1)) ⊕ Fin z0))) := rfl
  omega

/-- For the padded `L`-form the covectors `u₁ L_x + u₂ L_y` span the covectors vanishing on the zero columns, of
dimension `r₁ + k = ∑ (ε i + 1)` (all `ε i ≥ 1`). -/
theorem finrank_range_padded (hε : ∀ i, 1 ≤ ε i) :
    finrank K (LinearMap.range
      ((fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).vecMulLinear.coprod
        (fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).vecMulLinear)) =
      ∑ i, (ε i + 1) := by
  have e : LinearMap.range
      ((fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).vecMulLinear.coprod
        (fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).vecMulLinear) =
      LBlock.colPart ε z0 := by
    ext w
    rw [LinearMap.mem_range, ← LBlock.covec_padded ε zr z0 hε w]
    constructor
    · rintro ⟨⟨u₁, u₂⟩, hu⟩
      exact ⟨u₁, u₂, hu⟩
    · rintro ⟨u₁, u₂, hu⟩
      exact ⟨(u₁, u₂), hu⟩
  rw [e]
  exact finrank_colPart ε z0

end Padded

/-- **D2, row-span version** (Lemma 2.3(3)): for `A₀ = 0`, `A₁ = −B₀ L_x`, `A₂ = −B₀ L_y` and covectors
`u₁ L_x + u₂ L_y` spanning a space of dimension `≥ c`,
`d_row(t A₀ + x A₁ + y A₂ | t B₀ + x B₁ + y B₂) ≥ 3 rank B₀ + c − 2 r₁`. -/
theorem drow_ge {m r₁ : ℕ} {n : Type} [Fintype n] [DecidableEq n] (Lx Ly : Matrix (Fin r₁) n K) {c : ℕ}
    (hΦ : c ≤ finrank K (LinearMap.range (Lx.vecMulLinear.coprod Ly.vecMulLinear)))
    {A₀ A₁ A₂ : Matrix (Fin m) n K} {B₀ B₁ B₂ : Matrix (Fin m) (Fin r₁) K}
    (hA₀ : A₀ = 0) (hA₁ : A₁ = -(B₀ * Lx)) (hA₂ : A₂ = -(B₀ * Ly)) :
    3 * B₀.rank + c ≤ finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range (Matrix.fromCols (t • A₀ + x • A₁ + y • A₂) (t • B₀ + x • B₁ + y • B₂))ᵀ.mulVecLin)) + 2 * r₁ := by
  set U := Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range (Matrix.fromCols (t • A₀ + x • A₁ + y • A₂) (t • B₀ + x • B₁ + y • B₂))ᵀ.mulVecLin) with hU
  have hmemU : ∀ t x y : K, ∀ v : Fin m → K,
      v ᵥ* Matrix.fromCols (t • A₀ + x • A₁ + y • A₂) (t • B₀ + x • B₁ + y • B₂) ∈ U := by
    intro t x y v
    rw [← Matrix.mulVec_transpose]
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, v, rfl⟩⟩⟩)
  let π₁ : (n ⊕ Fin r₁ → K) →ₗ[K] (n → K) := LinearMap.funLeft K K Sum.inl
  let V : Submodule K (Fin r₁ → K) := LinearMap.range B₀ᵀ.mulVecLin
  have hV : finrank K V = B₀.rank := Matrix.rank_transpose B₀
  have hVr : B₀.rank ≤ r₁ := by
    have := Matrix.rank_le_card_width B₀
    rwa [Fintype.card_fin] at this
  -- `V L_x + V L_y ⊆ π₁(U)`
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
  -- `(0 | V) ⊆ U ∩ ker π₁`
  let ι₂ : (Fin r₁ → K) →ₗ[K] (n ⊕ Fin r₁ → K) :=
    (LinearEquiv.sumArrowLequivProdArrow n (Fin r₁) K K).symm.toLinearMap ∘ₗ LinearMap.inr K _ _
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
  have h1 := rowspan_L Lx Ly hΦ V
  have h2 := Submodule.finrank_mono himg
  have h3 := Residual.finrank_map_add_inf_ker_le π₁ U
  have h4 := Submodule.finrank_mono hker
  have h5 : finrank K (V.map ι₂) = finrank K V :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ι₂ hι₂inj V)).symm
  omega

end KDV.TCoef
