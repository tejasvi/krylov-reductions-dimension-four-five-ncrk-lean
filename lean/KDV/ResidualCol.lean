import KDV.Residual

/-!
# The column-span bound for the explicit residual

For the residual `𝓜 = (P₂₁ Q₂₁; R₁ 0)` of `KDV.Residual` (adapted coordinates `D`, `Q₂₁ = T₂ Q G₂`,
`R₁ = R E₁`), with `d_col(S) = dim span{im X : X ∈ S}` (`colSpan`):

* `d_col(Q₂₁) + d_col(R₁) ≤ d_col(𝓜)`: the projection of `span{im 𝓜}` onto the bottom block has image
  `⊇ span{im R₁}` and kernel `⊇ span{im Q₂₁} ⊕ 0` (rank–nullity on the restriction, `finrank_map_add_inf_ker_le`);
* `d_Q ≤ d_col(Q₂₁) + p`: `T₂ Q = Q₂₁ H₂` (as `T₂ Q G₁ = 0`), so `T₂` maps `span{im Q}` into `span{im Q₂₁}`, and
  `dim ker T₂ = p`;
* hence `d_Q + d_col(R₁) ≤ d_col(𝓜) + p` (`residual_dcol`).
-/

namespace KDV
namespace Residual

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- The span of the column spaces of a set of matrices. -/
noncomputable def colSpan {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n K)) : Submodule K (m → K) :=
  Submodule.span K (⋃ X ∈ S, Set.range X.mulVecLin)

theorem finrank_colSpan_le_reindex {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (S : Set (Matrix m n K)) :
    finrank K (colSpan S) ≤ finrank K (colSpan ((Matrix.reindex e₁ e₂) '' S)) := by
  let φ : (m → K) ≃ₗ[K] (m' → K) := LinearEquiv.funCongrLeft K K e₁.symm
  have hle : (colSpan S).map (φ : _ →ₗ[K] _) ≤ colSpan ((Matrix.reindex e₁ e₂) '' S) := by
    unfold colSpan
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, hX, w, rfl⟩ := hx
    apply Submodule.subset_span
    simp only [Set.mem_iUnion]
    refine ⟨Matrix.reindex e₁ e₂ X, ⟨X, hX, rfl⟩, w ∘ e₂.symm, ?_⟩
    show Matrix.reindex e₁ e₂ X *ᵥ (w ∘ e₂.symm) = (X *ᵥ w) ∘ e₁.symm
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    congr 2
    funext x
    simp
  have h := Submodule.finrank_mono hle
  rwa [LinearEquiv.finrank_map_eq] at h

/-- Rank–nullity for a restriction: `dim f(W) + dim (W ∩ ker f) ≤ dim W`. -/
theorem finrank_map_add_inf_ker_le {M₁ M₂ : Type} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [FiniteDimensional K M₁] (f : M₁ →ₗ[K] M₂) (W : Submodule K M₁) :
    finrank K (W.map f) + finrank K (W ⊓ LinearMap.ker f : Submodule K M₁) ≤ finrank K W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict] at h
  have hle : (W ⊓ LinearMap.ker f : Submodule K M₁) ≤ (LinearMap.ker (f.domRestrict W)).map W.subtype := by
    intro x hx
    exact ⟨⟨x, hx.1⟩, by simpa [LinearMap.mem_ker] using hx.2, rfl⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_map_le W.subtype (LinearMap.ker (f.domRestrict W))
  omega

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- **`d_col(Q₂₁) + d_col(R₁) ≤ d_col(𝓜)`, `d_Q ≤ d_col(Q₂₁) + p`, hence `d_Q + d_col(R₁) ≤ d_col(𝓜) + p`.** -/
theorem residual_dcol (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D : Coords r b U V) :
    finrank K (colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => D.T₂ * B.toBlocks₁₂ * D.G₂) ''
        (L : Set _))) +
      finrank K (colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁ * D.E₁) ''
        (L : Set _))) ≤
      finrank K (colSpan (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K))) ∧
    finrank K (colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _))) ≤
      finrank K (colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => D.T₂ * B.toBlocks₁₂ * D.G₂) ''
        (L : Set _))) + finrank K V ∧
    finrank K (colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _))) +
      finrank K (colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁ * D.E₁) ''
        (L : Set _))) ≤
      finrank K (colSpan (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K))) +
        finrank K V := by
  set C𝓜 := colSpan (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) with hC
  set CQ₂₁ := colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => D.T₂ * B.toBlocks₁₂ * D.G₂) ''
    (L : Set _)) with hCQ₂₁
  set CR₁ := colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁ * D.E₁) ''
    (L : Set _)) with hCR₁
  set CQ := colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)) with hCQ
  let πb : (Fin D.p' ⊕ Fin c → K) →ₗ[K] (Fin c → K) := LinearMap.funLeft K K Sum.inr
  let ιt : (Fin D.p' → K) →ₗ[K] (Fin D.p' ⊕ Fin c → K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  have hιt : ∀ v, ιt v = Sum.elim v 0 := fun v => by
    funext i
    rcases i with i | i <;> rfl
  -- the bottom projection of `span{im 𝓜}` contains `span{im R₁}`
  have hbot : CR₁ ≤ C𝓜.map πb := by
    rw [hCR₁, colSpan, Submodule.span_le]
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, ⟨B, hB, rfl⟩, w, rfl⟩ := hx
    refine ⟨resM D B *ᵥ Sum.elim w 0, Submodule.subset_span ?_, ?_⟩
    · simp only [Set.mem_iUnion]
      exact ⟨resM D B, ⟨B, hB, rfl⟩, Sum.elim w 0, rfl⟩
    · show (resM D B *ᵥ Sum.elim w 0) ∘ Sum.inr = (B.toBlocks₂₁ * D.E₁) *ᵥ w
      rw [resM_eq, Matrix.fromBlocks_mulVec]
      funext i
      simp
  -- the kernel of the bottom projection contains `span{im Q₂₁} ⊕ 0`
  have htop : CQ₂₁.map ιt ≤ C𝓜 ⊓ LinearMap.ker πb := by
    rw [hCQ₂₁, colSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, ⟨B, hB, rfl⟩, w, rfl⟩ := hx
    have he : ιt ((D.T₂ * B.toBlocks₁₂ * D.G₂) *ᵥ w) = resM D B *ᵥ Sum.elim 0 w := by
      rw [hιt, resM_eq, hS B hB, Matrix.zero_mul, Matrix.fromBlocks_mulVec]
      funext i
      rcases i with i | i <;> simp
    refine ⟨?_, ?_⟩
    · show ιt ((D.T₂ * B.toBlocks₁₂ * D.G₂) *ᵥ w) ∈ C𝓜
      rw [he]
      apply Submodule.subset_span
      simp only [Set.mem_iUnion]
      exact ⟨resM D B, ⟨B, hB, rfl⟩, Sum.elim 0 w, rfl⟩
    · show πb (ιt ((D.T₂ * B.toBlocks₁₂ * D.G₂) *ᵥ w)) = 0
      rw [hιt]
      rfl
  have hιinj : Function.Injective ιt := by
    intro v w hvw
    rw [hιt, hιt] at hvw
    funext i
    exact congrFun hvw (Sum.inl i)
  have h1 := finrank_map_add_inf_ker_le πb C𝓜
  have h2 := Submodule.finrank_mono hbot
  have h3 := Submodule.finrank_mono htop
  rw [← (Submodule.equivMapOfInjective ιt hιinj CQ₂₁).finrank_eq] at h3
  -- `T₂` maps `span{im Q}` into `span{im Q₂₁}`
  have hT₂ : CQ.map D.T₂.mulVecLin ≤ CQ₂₁ := by
    rw [hCQ, colSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, ⟨B, hB, rfl⟩, w, rfl⟩ := hx
    have e : D.T₂ * B.toBlocks₁₂ = D.T₂ * B.toBlocks₁₂ * D.G₂ * D.H₂ := by
      have hY := T₂_mul_G₁ D (hQ B hB)
      calc D.T₂ * B.toBlocks₁₂ = D.T₂ * (B.toBlocks₁₂ * (D.G₁ * D.H₁ + D.G₂ * D.H₂)) := by
            rw [D.hG, Matrix.mul_one]
        _ = D.T₂ * (B.toBlocks₁₂ * D.G₁) * D.H₁ + D.T₂ * B.toBlocks₁₂ * D.G₂ * D.H₂ := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = _ := by rw [hY, Matrix.zero_mul, zero_add]
    apply Submodule.subset_span
    simp only [Set.mem_iUnion]
    refine ⟨D.T₂ * B.toBlocks₁₂ * D.G₂, ⟨B, hB, rfl⟩, D.H₂ *ᵥ w, ?_⟩
    show (D.T₂ * B.toBlocks₁₂ * D.G₂) *ᵥ (D.H₂ *ᵥ w) = D.T₂ *ᵥ (B.toBlocks₁₂ *ᵥ w)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← e]
  have h4 := finrank_le_map_add D.T₂.mulVecLin CQ
  have h5 := Submodule.finrank_mono hT₂
  have h6 : finrank K (LinearMap.ker D.T₂.mulVecLin) ≤ finrank K V := by
    have k1 := LinearMap.finrank_range_add_finrank_ker D.T₂.mulVecLin
    rw [Module.finrank_fin_fun] at k1
    have k2 : D.p' ≤ D.T₂.rank := by
      have e1 := Matrix.rank_mul_le_left D.T₂ D.E₂
      rw [D.hT₂E₂, Matrix.rank_one, Fintype.card_fin] at e1
      exact e1
    have e2 : D.T₂.rank = finrank K (LinearMap.range D.T₂.mulVecLin) := rfl
    have hp := D.hp
    omega
  refine ⟨by omega, by omega, by omega⟩

end Residual
end KDV
