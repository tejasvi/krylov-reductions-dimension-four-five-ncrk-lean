import KDV.Stage1
import KDV.ResBounds

/-!
# Linear algebra for assembling the Krylov parameters

* `forall_mem_map`, `exists_mem_map`, `image_map`, `biUnion_map`: quantifiers, images and unions over `L.map f`.
* `dot_transpose`, `transpose_perp`: `(Aᵀ y) · z = y · (A z)`; `Gᵀ` kills `U^⊥` when `G` lands in `U`.
* `rank_add_le_of_kill`: `dim R(V) + rank(X R Y) ≤ rank R` when `X` kills `R(V)`.
* `range_E₁`: for adapted coordinates of a compression, `im E₁ = V`.
* The enlarged compression `V' = V ⊔ E₂(V₂^⊥)` (`Vbig`): `dim V' + dim V₂ ≥ r` (`finrank_Vbig`), and `x ∈ V'` when
  `T₂ x ∈ V₂^⊥` (`mem_Vbig`).
* `codim_maxU_le`: if `Q(B)ᵀ T₂ᵀ` maps `V₂` into `S₂` (in `Q₂₁`-coordinates), then `b − dim U_max(V') ≤ dim S₂`.
* `colDim_factor`: a matrix `Φ` killing `V'` factors through `T₂'`, so `d_col(Φ Q G₂) ≤ d_col(Q₂₁')`.
-/

namespace KDV.Params

open Matrix Module MLNC KDV.Residual KDV.EightFifths KDV.Alpha5 KDV.ResBounds KDV.Stage1

variable {K : Type} [Field K]

/-! ### Quantifiers over a linear image -/

section Map

variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem forall_mem_map (f : M →ₗ[K] N) (L : Submodule K M) (P : N → Prop) :
    (∀ w ∈ L.map f, P w) ↔ ∀ B ∈ L, P (f B) := by
  constructor
  · intro h B hB
    exact h _ (Submodule.mem_map_of_mem hB)
  · intro h w hw
    obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hw
    exact h B hB

theorem exists_mem_map (f : M →ₗ[K] N) (L : Submodule K M) (P : N → Prop) :
    (∃ w ∈ L.map f, P w) ↔ ∃ B ∈ L, P (f B) := by
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hw
    exact ⟨B, hB, h⟩
  · rintro ⟨B, hB, h⟩
    exact ⟨_, Submodule.mem_map_of_mem hB, h⟩

theorem image_map {α : Type} (f : M →ₗ[K] N) (L : Submodule K M) (g : N → α) :
    g '' (L.map f : Set N) = (fun B => g (f B)) '' (L : Set M) := by
  rw [Submodule.map_coe, Set.image_image]

theorem biUnion_map {α : Type} (f : M →ₗ[K] N) (L : Submodule K M) (S : N → Set α) :
    ⋃ w ∈ (L.map f : Set N), S w = ⋃ B ∈ (L : Set M), S (f B) := by
  rw [Submodule.map_coe, Set.biUnion_image]

end Map

/-! ### Dot products and orthogonal complements -/

theorem dot_transpose {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n K) (y : m → K) (z : n → K) :
    (Aᵀ *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (A *ᵥ z) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- `Gᵀ` kills `U^⊥` when `G` lands in `U`. -/
theorem transpose_perp {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : Submodule K (ι → K)} (G : Matrix ι κ K) (hG : ∀ α, G *ᵥ α ∈ U) {y : ι → K} (hy : y ∈ Span1.perp U) :
    Gᵀ *ᵥ y = 0 := by
  rw [Span1.mem_perp] at hy
  funext i
  have h := dot_transpose G y (Pi.single i 1)
  rw [hy _ (hG _), dotProduct_single, mul_one] at h
  exact h

/-- `x ∈ U^⊥ ↔ x · u = 0` for `u` in a spanning set, in the form used below. -/
theorem mem_perp_of {ι : Type} [Fintype ι] [DecidableEq ι] {U : Submodule K (ι → K)} {x : ι → K}
    (h : ∀ u ∈ U, x ⬝ᵥ u = 0) : x ∈ Span1.perp U :=
  Span1.mem_perp.mpr h

/-! ### A rank bound -/

/-- **`dim R(V) + rank(X R Y) ≤ rank R`** when `X` kills `R(V)`. -/
theorem rank_add_le_of_kill {m n m' p : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype p]
    (X : Matrix m' m K) (R : Matrix m n K) (Y : Matrix n p K) (V : Submodule K (n → K))
    (hX : ∀ v ∈ V, X *ᵥ (R *ᵥ v) = 0) : finrank K (V.map R.mulVecLin) + (X * R * Y).rank ≤ R.rank := by
  have h := finrank_map_add_inf_ker_le X.mulVecLin (LinearMap.range R.mulVecLin)
  have h1 : V.map R.mulVecLin ≤ LinearMap.range R.mulVecLin ⊓ LinearMap.ker X.mulVecLin := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_inf.mpr ⟨⟨v, rfl⟩, LinearMap.mem_ker.mpr (hX v hv)⟩
  have h2 : LinearMap.range (X * R * Y).mulVecLin ≤ (LinearMap.range R.mulVecLin).map X.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    refine ⟨R *ᵥ (Y *ᵥ w), ⟨Y *ᵥ w, rfl⟩, ?_⟩
    show X *ᵥ (R *ᵥ (Y *ᵥ w)) = (X * R * Y) *ᵥ w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  have e1 : (X * R * Y).rank = finrank K (LinearMap.range (X * R * Y).mulVecLin) := rfl
  have e2 : R.rank = finrank K (LinearMap.range R.mulVecLin) := rfl
  omega

/-! ### Adapted coordinates -/

section Coords

variable {r b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- `im E₁ = V`. -/
theorem range_E₁ (D : Coords r b U V) : LinearMap.range D.E₁.mulVecLin = V := by
  apply le_antisymm
  · rintro _ ⟨α, rfl⟩
    exact E₁_mem D α
  · intro v hv
    exact ⟨D.T₁ *ᵥ v, mem_eq D hv⟩

theorem E₂_injective (D : Coords r b U V) : Function.Injective D.E₂.mulVecLin := by
  intro x y hxy
  have h := congrArg (fun z => D.T₂ *ᵥ z) hxy
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, D.hT₂E₂, Matrix.one_mulVec] at h
  exact h

/-- The enlarged compression space `V' = V ⊔ E₂(V₂^⊥)`. -/
noncomputable def Vbig (D : Coords r b U V) (V₂ : Submodule K (Fin D.p' → K)) : Submodule K (Fin r → K) :=
  V ⊔ (Span1.perp V₂).map D.E₂.mulVecLin

/-- `r ≤ dim V' + dim V₂`. -/
theorem finrank_Vbig (D : Coords r b U V) (V₂ : Submodule K (Fin D.p' → K)) :
    r ≤ finrank K (Vbig D V₂) + finrank K V₂ := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V ((Span1.perp V₂).map D.E₂.mulVecLin)
  have hinf : V ⊓ (Span1.perp V₂).map D.E₂.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxV, hxM⟩ := Submodule.mem_inf.mp hx
    obtain ⟨y, -, rfl⟩ := Submodule.mem_map.mp hxM
    have h0 : D.T₂ *ᵥ (D.E₂ *ᵥ y) = 0 := D.hV _ hxV
    rw [Matrix.mulVec_mulVec, D.hT₂E₂, Matrix.one_mulVec] at h0
    show D.E₂ *ᵥ y = 0
    rw [h0, Matrix.mulVec_zero]
  rw [hinf, finrank_bot, add_zero] at h1
  have h2 := (Submodule.equivMapOfInjective _ (E₂_injective D) (Span1.perp V₂)).finrank_eq
  have h3 := Span1.finrank_perp V₂
  rw [Fintype.card_fin] at h3
  have hp := D.hp
  unfold Vbig
  omega

/-- `x ∈ V'` when `T₂ x ∈ V₂^⊥`. -/
theorem mem_Vbig (D : Coords r b U V) (V₂ : Submodule K (Fin D.p' → K)) {x : Fin r → K}
    (hx : D.T₂ *ᵥ x ∈ Span1.perp V₂) : x ∈ Vbig D V₂ := by
  have e : x = D.E₁ *ᵥ (D.T₁ *ᵥ x) + D.E₂ *ᵥ (D.T₂ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, D.hE, Matrix.one_mulVec]
  rw [e]
  unfold Vbig
  exact Submodule.add_mem _ (Submodule.mem_sup_left (E₁_mem D _))
    (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx))

theorem le_Vbig (D : Coords r b U V) (V₂ : Submodule K (Fin D.p' → K)) : V ≤ Vbig D V₂ := le_sup_left

/-- A linear map killing `V` and `E₂(V₂^⊥)` kills `V'`. -/
theorem kill_Vbig {m : Type} (D : Coords r b U V) (V₂ : Submodule K (Fin D.p' → K))
    (f : (Fin r → K) →ₗ[K] (m → K)) (hV : ∀ v ∈ V, f v = 0) (hM : ∀ y ∈ Span1.perp V₂, f (D.E₂ *ᵥ y) = 0) :
    ∀ v ∈ Vbig D V₂, f v = 0 := by
  have hle : Vbig D V₂ ≤ LinearMap.ker f := by
    refine sup_le (fun v hv => LinearMap.mem_ker.mpr (hV v hv)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact LinearMap.mem_ker.mpr (hM y hy)
  exact fun v hv => LinearMap.mem_ker.mp (hle hv)

end Coords

/-! ### The codimension of `U_max(V')` -/

section Codim

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- **`b − dim U_max(V') ≤ dim S₂`** when `Q₂₁(B)ᵀ` maps `V₂` into `S₂` for all `B ∈ L` and `(U, V)` is a
compression of `Q(L)`. -/
theorem codim_maxU_le (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D : Coords r b U V)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (V₂ : Submodule K (Fin D.p' → K))
    (S₂ : Submodule K (Fin D.q → K))
    (hS : ∀ B ∈ L, ∀ v ∈ V₂, (D.T₂ * B.toBlocks₁₂ * D.G₂)ᵀ *ᵥ v ∈ S₂) :
    b - finrank K (maxU L (Vbig D V₂)) ≤ finrank K S₂ := by
  let J := D.G₁.mulVecLin.coprod D.G₂.mulVecLin
  have hJ : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨α, β⟩ h
    have e : D.G₁ *ᵥ α + D.G₂ *ᵥ β = 0 := h
    have e1 := congrArg (D.H₁ *ᵥ ·) e
    have e2 := congrArg (D.H₂ *ᵥ ·) e
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, D.hH₁G₁, D.hH₁G₂, D.hH₂G₁, D.hH₂G₂, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, Matrix.mulVec_zero] at e1 e2
    rw [e1, e2]
    rfl
  have hle : ((⊤ : Submodule K (Fin (finrank K U) → K)).prod (Span1.perp S₂)).map J ≤ maxU L (Vbig D V₂) := by
    rintro _ ⟨⟨α, β⟩, hαβ, rfl⟩
    have hβ : β ∈ Span1.perp S₂ := (Submodule.mem_prod.mp hαβ).2
    rw [mem_maxU]
    intro B hB
    show B.toBlocks₁₂ *ᵥ (D.G₁ *ᵥ α + D.G₂ *ᵥ β) ∈ Vbig D V₂
    rw [Matrix.mulVec_add]
    refine Submodule.add_mem _ (le_Vbig D V₂ (hQ B hB _ (D.hU α))) (mem_Vbig D V₂ ?_)
    rw [Span1.mem_perp]
    intro v hv
    rw [Span1.mem_perp] at hβ
    have h := hβ _ (hS B hB v hv)
    rw [dotProduct_comm, dot_transpose] at h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
    exact h
  have h1 := Submodule.finrank_mono hle
  rw [← (Submodule.equivMapOfInjective J hJ _).finrank_eq, HigherId2.finrank_prod', finrank_top,
    Module.finrank_fin_fun] at h1
  have h2 := Span1.finrank_perp S₂
  rw [Fintype.card_fin] at h2
  have hq := D.hq
  omega

end Codim

/-! ### Factoring through `T₂'` -/

section Factor

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- **`d_col(Φ Q G) ≤ d_col(Q₂₁')`** for a matrix `Φ` killing `V` and any `G`, where `(U, V)` is a compression of
`Q(L)` with coordinates `D` and `Q₂₁' = T₂ Q G₂`. -/
theorem colDim_factor (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D : Coords r b U V)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) {d n : ℕ} (Φ : Matrix (Fin d) (Fin r) K)
    (hΦ : ∀ v ∈ V, Φ *ᵥ v = 0) (G : Matrix (Fin b) (Fin n) K) :
    colDim ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => Φ * B.toBlocks₁₂ * G) '' (L : Set _)) ≤
      colDim (Q21 D L) := by
  -- `Φ = Ψ T₂` with `Ψ = Φ E₂`
  have hΦE : Φ * D.E₁ = 0 := by
    have h : ∀ w, (Φ * D.E₁) *ᵥ w = 0 := fun w => by
      rw [← Matrix.mulVec_mulVec]
      exact hΦ _ (E₁_mem D w)
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  have hΦ' : Φ = Φ * D.E₂ * D.T₂ := by
    calc Φ = Φ * (D.E₁ * D.T₁ + D.E₂ * D.T₂) := by rw [D.hE, Matrix.mul_one]
      _ = Φ * D.E₁ * D.T₁ + Φ * D.E₂ * D.T₂ := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = Φ * D.E₂ * D.T₂ := by rw [hΦE, Matrix.zero_mul, zero_add]
  have hle : colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => Φ * B.toBlocks₁₂ * G) '' (L : Set _)) ≤
      (colSpan (Q21 D L)).map (Φ * D.E₂).mulVecLin := by
    unfold colSpan
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, ⟨B, hB, rfl⟩, w, rfl⟩ := hx
    have e : D.T₂ * B.toBlocks₁₂ = D.T₂ * B.toBlocks₁₂ * D.G₂ * D.H₂ := by
      have hY := T₂_mul_G₁ D (hQ B hB)
      calc D.T₂ * B.toBlocks₁₂ = D.T₂ * (B.toBlocks₁₂ * (D.G₁ * D.H₁ + D.G₂ * D.H₂)) := by
            rw [D.hG, Matrix.mul_one]
        _ = D.T₂ * (B.toBlocks₁₂ * D.G₁) * D.H₁ + D.T₂ * B.toBlocks₁₂ * D.G₂ * D.H₂ := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = _ := by rw [hY, Matrix.zero_mul, zero_add]
    refine ⟨(D.T₂ * B.toBlocks₁₂ * D.G₂) *ᵥ (D.H₂ *ᵥ (G *ᵥ w)), Submodule.subset_span ?_, ?_⟩
    · simp only [Set.mem_iUnion]
      exact ⟨_, ⟨B, hB, rfl⟩, D.H₂ *ᵥ (G *ᵥ w), rfl⟩
    · show (Φ * D.E₂) *ᵥ ((D.T₂ * B.toBlocks₁₂ * D.G₂) *ᵥ (D.H₂ *ᵥ (G *ᵥ w))) = (Φ * B.toBlocks₁₂ * G) *ᵥ w
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      calc Φ * D.E₂ * (D.T₂ * B.toBlocks₁₂ * D.G₂) * D.H₂ * G
          = Φ * D.E₂ * (D.T₂ * B.toBlocks₁₂ * D.G₂ * D.H₂) * G := by simp only [Matrix.mul_assoc]
        _ = Φ * D.E₂ * (D.T₂ * B.toBlocks₁₂) * G := by rw [← e]
        _ = Φ * D.E₂ * D.T₂ * B.toBlocks₁₂ * G := by simp only [Matrix.mul_assoc]
        _ = Φ * B.toBlocks₁₂ * G := by rw [← hΦ']
  unfold colDim
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

end Factor

end KDV.Params
