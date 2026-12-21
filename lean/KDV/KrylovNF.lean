import KDV.ResidualLA

/-!
# Normal forms by admissible changes of basis

* `exists_leftInv_of_injective`: an injective matrix has a left inverse.
* `extend_basis`: a left-invertible `F₁` extends to an invertible `(F₁ | F₂)` with inverse `(S₁; S₂)`.
* `exists_rect_normal_form`: for `N₀ : Matrix (Fin r) (Fin b) K` there are invertible `U₁`, `V₁` and
  equivalences `e_r : Fin r ≃ Fin ρ ⊕ Fin r'`, `e_b : Fin b ≃ Fin ρ ⊕ Fin b'` with
  `U₁ N₀ V₁ = diag(I_ρ, 0)` reindexed (`ρ = rank N₀`).
-/

namespace KDV
namespace Residual

open Matrix Module MLNC

variable {K : Type} [Field K]

theorem mat_eq_of_cols {m n : Type} [Fintype n] [DecidableEq n] {A B : Matrix m n K}
    (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B :=
  Matrix.ext fun i j => by
    have := congrFun (h j) i
    simpa [Matrix.mulVec_single_one] using this

theorem exists_leftInv_of_injective {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (E : Matrix m n K) (hE : Function.Injective E.mulVecLin) : ∃ L : Matrix n m K, L * E = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective E.mulVecLin (LinearMap.ker_eq_bot.mpr hE)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have h1 : LinearMap.toMatrix' (g ∘ₗ E.mulVecLin) = LinearMap.toMatrix' g * E := by
    rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [← h1, hg, LinearMap.toMatrix'_id]

/-- **Extension to a basis**: a left-invertible `F₁` is the first block of an invertible `(F₁ | F₂)`. -/
theorem extend_basis {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (F₁ : Matrix n ι K) {S : Matrix ι n K} (hS : S * F₁ = 1) :
    ∃ (p' : ℕ) (F₂ : Matrix n (Fin p') K) (S₁ : Matrix ι n K) (S₂ : Matrix (Fin p') n K),
      F₁ * S₁ + F₂ * S₂ = 1 ∧ S₁ * F₁ = 1 ∧ S₁ * F₂ = 0 ∧ S₂ * F₁ = 0 ∧ S₂ * F₂ = 1 ∧
      Fintype.card ι + p' = Fintype.card n := by
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, h11, h12, h21, h22, hV, hE₁, hp⟩ :=
    exists_adapted (LinearMap.range F₁.mulVecLin)
  -- `F₁ S` projects onto the range of `F₁`
  have hproj : F₁ * S * E₁ = E₁ := by
    refine mat_eq_of_cols fun j => ?_
    obtain ⟨w, hw⟩ := hE₁ (Pi.single j 1)
    calc (F₁ * S * E₁) *ᵥ Pi.single j 1 = (F₁ * S) *ᵥ (E₁ *ᵥ Pi.single j 1) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (F₁ * S) *ᵥ (F₁ *ᵥ w) := by rw [← hw]; rfl
      _ = F₁ *ᵥ w := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = E₁ *ᵥ Pi.single j 1 := hw
  have hF₁ : F₁ = E₁ * (T₁ * F₁) := by
    refine mat_eq_of_cols fun j => ?_
    have h := (hV (F₁ *ᵥ Pi.single j 1) ⟨_, rfl⟩)
    calc F₁ *ᵥ Pi.single j 1 = (E₁ * T₁ + E₂ * T₂) *ᵥ (F₁ *ᵥ Pi.single j 1) := by rw [hE, Matrix.one_mulVec]
      _ = (E₁ * T₁) *ᵥ (F₁ *ᵥ Pi.single j 1) := by
          rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec (F₁ *ᵥ Pi.single j 1) E₂ T₂, h, Matrix.mulVec_zero,
            add_zero]
      _ = _ := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨p', E₂, S * E₁ * T₁, T₂, ?_, ?_, ?_, ?_, h22, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hproj, hE]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hF₁, hS]
  · rw [Matrix.mul_assoc, h12, Matrix.mul_zero]
  · rw [hF₁, ← Matrix.mul_assoc, h21, Matrix.zero_mul]
  · have hr : finrank K (LinearMap.range F₁.mulVecLin) = Fintype.card ι := by
      have h1 : F₁.rank = Fintype.card ι := by
        apply le_antisymm (Matrix.rank_le_card_width _)
        have := Matrix.rank_mul_le_right S F₁
        rwa [hS, Matrix.rank_one] at this
      exact h1
    rw [← hr, hp]

/-- **Rectangular normal form by invertible matrices.** -/
theorem exists_rect_normal_form {r b : ℕ} (N₀ : Matrix (Fin r) (Fin b) K) :
    ∃ (ρ r' b' : ℕ) (U₁ : Matrix (Fin r) (Fin r) K) (V₁ : Matrix (Fin b) (Fin b) K) (e_r : Fin r ≃ Fin ρ ⊕ Fin r')
      (e_b : Fin b ≃ Fin ρ ⊕ Fin b'), IsUnit U₁.det ∧ IsUnit V₁.det ∧
      U₁ * N₀ * V₁ = (Matrix.fromBlocks (1 : Matrix (Fin ρ) (Fin ρ) K) 0 0 0).submatrix e_r e_b := by
  obtain ⟨κ, E₁, E₂, T₁, T₂, hE, h11, h12, h21, h22, hV, hE₁, hp⟩ :=
    exists_adapted (LinearMap.ker N₀.mulVecLin)
  rw [Fintype.card_fin] at hp
  have hN₀E₁ : N₀ * E₁ = 0 := by
    refine mat_eq_of_cols fun j => ?_
    have h := hE₁ (Pi.single j 1)
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    exact h
  have hinj : Function.Injective (N₀ * E₂).mulVecLin := by
    intro w w' hww
    have h0 : N₀ *ᵥ (E₂ *ᵥ (w - w')) = 0 := by
      have : (N₀ * E₂) *ᵥ w = (N₀ * E₂) *ᵥ w' := hww
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, this, sub_self]
    have h1 := hV _ h0
    rw [Matrix.mulVec_mulVec, h22, Matrix.one_mulVec] at h1
    exact sub_eq_zero.mp h1
  obtain ⟨S, hS⟩ := exists_leftInv_of_injective _ hinj
  obtain ⟨r', F₂, S₁, S₂, hF, g11, g12, g21, g22, hcard⟩ := extend_basis (N₀ * E₂) hS
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  let e_r : Fin r ≃ Fin κ ⊕ Fin r' := Fintype.equivOfCardEq (by simp [hcard])
  let e_b : Fin b ≃ Fin κ ⊕ Fin (finrank K (LinearMap.ker N₀.mulVecLin)) := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨κ, r', _, (Matrix.fromRows S₁ S₂).submatrix e_r id, (Matrix.fromCols E₂ E₁).submatrix id e_b, e_r, e_b,
    ?_, ?_, ?_⟩
  · have h : (Matrix.fromRows S₁ S₂).submatrix e_r id * (Matrix.fromCols (N₀ * E₂) F₂).submatrix id e_r = 1 := by
      rw [show (Matrix.fromRows S₁ S₂).submatrix e_r id * (Matrix.fromCols (N₀ * E₂) F₂).submatrix id e_r =
          (Matrix.fromRows S₁ S₂ * Matrix.fromCols (N₀ * E₂) F₂).submatrix e_r e_r from by ext i j; rfl,
        Matrix.fromRows_mul_fromCols, g11, g12, g21, g22, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    exact (Matrix.isUnit_det_of_right_inverse h)
  · have h : (Matrix.fromRows T₂ T₁).submatrix e_b id * (Matrix.fromCols E₂ E₁).submatrix id e_b = 1 := by
      rw [show (Matrix.fromRows T₂ T₁).submatrix e_b id * (Matrix.fromCols E₂ E₁).submatrix id e_b =
          (Matrix.fromRows T₂ T₁ * Matrix.fromCols E₂ E₁).submatrix e_b e_b from by ext i j; rfl,
        Matrix.fromRows_mul_fromCols, h22, h21, h12, h11, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    exact (Matrix.isUnit_det_of_left_inverse h)
  · rw [← Popcount.submatrix_mul_mul, Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols, g11, g21,
      hN₀E₁, Matrix.mul_zero, Matrix.mul_zero]

end Residual
end KDV
