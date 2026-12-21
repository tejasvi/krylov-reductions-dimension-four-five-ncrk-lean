import KDV.L23BS

/-!
# Lemma 2.3(3), Phase B: `d_col(R_{1,top}) = k_Q`, `d_row(Q_{2b,1L}) = k_R'`, and the two span bounds

* Span-dimension invariance (`finrank_span_comp`): composing every member of a family of linear maps with one fixed
  injective map does not change the dimension of the span of their ranges. Instances:
  - left multiplication by an invertible matrix (`finrank_span_mul_left`);
  - reindexing the rows (`finrank_span_reindex_rows`);
  - appending identically zero rows (`finrank_span_fromRows_zero`).
* Stage 1 (`dcol_R1top`): `(W R₁(B))` reindexed by `eW` is `(R_{1,top}(B); 0)` (row form), so
  `d_col(R_{1,top}) = d_col(R₁) = k_t`.
* Stage 2 (`drow_Q2b1L`): `(Q_{2b,1}(B) W')` reindexed by `eQ` is `(Q_{2b,1L}(B) | 0)` (`G.hQ2b`), so
  `d_row(Q_{2b,1L}) = d_row(Q_{2b,1}) = k_R'` (`G.drow2b`).
* **Lemma 2.3(3)**, the span bounds:
  - `lem23_3a`: `3 k_Q + s_Q ≤ 2 r_{1Q} + z_{0Q} + d_row(R_{1,top})`;
  - `lem23_3b`: `3 k_R' + s_R' ≤ 2 r_{1R}' + z_{0R}' + d_col(Q_{2b,1L})`.
-/

namespace KDV
namespace L23B

open Matrix Module MLNC SyzGen NF NF.NF23P

variable {K : Type} [Field K]

/-! ### Span-dimension invariance -/

section Invariance

/-- Composing with an injective linear map preserves the dimension of the span of the ranges. -/
theorem finrank_span_comp {ι U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (S : Set ι) (h : ι → U →ₗ[K] V) (φ : V →ₗ[K] W) (hφ : Function.Injective φ) :
    finrank K (Submodule.span K (⋃ i ∈ S, Set.range (φ ∘ₗ h i))) =
      finrank K (Submodule.span K (⋃ i ∈ S, Set.range (h i))) := by
  have e : Submodule.span K (⋃ i ∈ S, Set.range (φ ∘ₗ h i)) =
      (Submodule.span K (⋃ i ∈ S, Set.range (h i))).map φ := by
    rw [Submodule.map_span, Set.image_iUnion₂]
    congr 1
    refine Set.iUnion₂_congr fun i _ => ?_
    rw [LinearMap.coe_comp, Set.range_comp]
  rw [e]
  exact ((Submodule.equivMapOfInjective φ hφ _).finrank_eq).symm

theorem mulVecLin_injective {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m K} (hW : IsUnit W.det) :
    Function.Injective W.mulVecLin := by
  intro v w h
  have h' := congrArg (fun u => W⁻¹ *ᵥ u) h
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hW, Matrix.one_mulVec] using h'

/-- Left multiplication by an invertible matrix preserves `d_col`. -/
theorem finrank_span_mul_left {ι m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (S : Set ι)
    (g : ι → Matrix m n K) {W : Matrix m m K} (hW : IsUnit W.det) :
    finrank K (Submodule.span K (⋃ i ∈ S, Set.range (W * g i).mulVecLin)) =
      finrank K (Submodule.span K (⋃ i ∈ S, Set.range (g i).mulVecLin)) := by
  have e : Submodule.span K (⋃ i ∈ S, Set.range (W * g i).mulVecLin) =
      Submodule.span K (⋃ i ∈ S, Set.range (W.mulVecLin ∘ₗ (g i).mulVecLin)) := by
    congr 1
    exact Set.iUnion₂_congr fun i _ => by rw [Matrix.mulVecLin_mul]
  rw [e]
  exact finrank_span_comp S (fun i => (g i).mulVecLin) W.mulVecLin (mulVecLin_injective hW)

/-- Reindexing the rows preserves `d_col`. -/
theorem finrank_span_reindex_rows {ι m m' n : Type} [Fintype m] [Fintype m'] [Fintype n] (S : Set ι)
    (g : ι → Matrix m n K) (e : m ≃ m') :
    finrank K (Submodule.span K (⋃ i ∈ S, Set.range ((g i).reindex e (Equiv.refl n)).mulVecLin)) =
      finrank K (Submodule.span K (⋃ i ∈ S, Set.range (g i).mulVecLin)) := by
  have hc : ∀ i, ((g i).reindex e (Equiv.refl n)).mulVecLin = LinearMap.funLeft K K e.symm ∘ₗ (g i).mulVecLin := by
    intro i
    ext v j
    simp [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, LinearMap.funLeft_apply]
  have e' : Submodule.span K (⋃ i ∈ S, Set.range ((g i).reindex e (Equiv.refl n)).mulVecLin) =
      Submodule.span K (⋃ i ∈ S, Set.range (LinearMap.funLeft K K e.symm ∘ₗ (g i).mulVecLin)) := by
    congr 1
  rw [e']
  exact finrank_span_comp S (fun i => (g i).mulVecLin) _
    (LinearMap.funLeft_injective_of_surjective _ _ _ e.symm.surjective)

/-- Appending identically zero rows preserves `d_col`. -/
theorem finrank_span_fromRows_zero {ι m p n : Type} [Fintype m] [Fintype p] [Fintype n] (S : Set ι)
    (g : ι → Matrix m n K) :
    finrank K (Submodule.span K (⋃ i ∈ S, Set.range (Matrix.fromRows (g i) (0 : Matrix p n K)).mulVecLin)) =
      finrank K (Submodule.span K (⋃ i ∈ S, Set.range (g i).mulVecLin)) := by
  let ι' : (m → K) →ₗ[K] (m ⊕ p → K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  have hι : ∀ w, ι' w = Sum.elim w 0 := fun w => by
    funext j
    rcases j with j | j <;> rfl
  have hinj : Function.Injective ι' := by
    intro v w hvw
    rw [hι, hι] at hvw
    funext j
    exact congrFun hvw (Sum.inl j)
  have hc : ∀ i, (Matrix.fromRows (g i) (0 : Matrix p n K)).mulVecLin = ι' ∘ₗ (g i).mulVecLin := by
    intro i
    ext v j
    rw [LinearMap.comp_apply, hι]
    rcases j with j | j <;> simp [Matrix.fromRows_mulVec]
  have e : Submodule.span K (⋃ i ∈ S, Set.range (Matrix.fromRows (g i) (0 : Matrix p n K)).mulVecLin) =
      Submodule.span K (⋃ i ∈ S, Set.range (ι' ∘ₗ (g i).mulVecLin)) := by
    congr 1
    exact Set.iUnion₂_congr fun i _ => by rw [hc i]
  rw [e]
  exact finrank_span_comp S (fun i => (g i).mulVecLin) ι' hinj

end Invariance

/-! ### Stage 1: `d_col(R_{1,top}) = k_t` -/

section Stage1

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

theorem WR1_eq (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)
    (hlow : ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) :
    (W * R1NF F B).reindex eW (Equiv.refl _) =
      Matrix.fromRows (((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₁) (0 : Matrix (Fin c'') _ K) := by
  rw [← hlow]
  ext (i | i) j <;>
    simp [R1NF, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toCols₁, Matrix.mul_apply, Matrix.mul_assoc]

/-- **`d_col(R_{1,top}) = k_t`** from the row form. -/
theorem dcol_R1top (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (hW : IsUnit W.det) (hlow : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hdcol : finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (R1NF F B).mulVecLin)) = kt) :
    finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₁).mulVecLin)) = kt := by
  rw [← finrank_span_fromRows_zero (p := Fin c'')]
  have e : Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (Matrix.fromRows (((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₁)
        (0 : Matrix (Fin c'') _ K)).mulVecLin) =
      Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
        Set.range ((W * R1NF F B).reindex eW (Equiv.refl _)).mulVecLin) := by
    congr 1
    refine Set.iUnion₂_congr fun B hB => ?_
    rw [WR1_eq F eW W B (hlow B hB)]
  rw [e, finrank_span_reindex_rows _ (fun B => W * R1NF F B) eW, finrank_span_mul_left _ (fun B => R1NF F B) hW,
    hdcol]

/-- **Lemma 2.3(3), first bound**: `3 k_Q + s_Q ≤ 2 r_{1Q} + z_{0Q} + d_row(R_{1,top})`. -/
theorem lem23_3a [IsAlgClosed K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L)
    (hrk : ∀ B ∈ L, B.rank ≤ r) (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (hW : IsUnit W.det) (hlow : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hdcol : finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (R1NF F B).mulVecLin)) = kt) :
    3 * kt + Fintype.card (XI F.ε F.z0) ≤
      2 * Fintype.card (YI F.ε) + F.z0 + finrank K (Submodule.span K
        (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
          Set.range (((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₁)ᵀ.mulVecLin)) := by
  have h := drow_R1top_raw hA hrk h₀ h₁ h₂ hspan F eW W
  rw [dcol_R1top F eW W hW hlow hdcol] at h
  exact h

end Stage1

/-! ### Stage 2: `d_row(Q_{2b,1L}) = k_R'` -/

section Stage2

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

theorem Q2b1W_eq (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''}
    {W : Matrix (Fin c) (Fin c) K} {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (G : NF23 L F eW W B₀' B₁' B₂') (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (hB : B ∈ L) :
    ((G.W'ᵀ * (((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂)ᵀ).reindex G.eQ (Equiv.refl _)) =
      Matrix.fromRows (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁)ᵀ
        (0 : Matrix (Fin G.q₂) _ K) := by
  have h1 : ((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toRows₂ =
      ((((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂) * G.W').reindex (Equiv.refl _) G.eQ := by
    ext i j
    rfl
  have h2 : ((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toRows₂ =
      Matrix.fromCols (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁)
        (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₂) := by
    ext i (j | j) <;> rfl
  have e : ((G.W'ᵀ * (((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂)ᵀ).reindex G.eQ (Equiv.refl _)) =
      Matrix.fromRows (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁)ᵀ
        (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₂)ᵀ := by
    calc _ = (((((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂) * G.W').reindex (Equiv.refl _) G.eQ)ᵀ := by
          rw [Matrix.transpose_reindex, Matrix.transpose_mul]
      _ = _ := by rw [← h1, h2, Matrix.transpose_fromCols]
  rw [e, G.hQ2b B hB, Matrix.transpose_zero]

/-- **`d_row(Q_{2b,1L}) = k_R'`** from `G.hQ2b` and `G.drow2b`. -/
theorem drow_Q2b1L (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''}
    {W : Matrix (Fin c) (Fin c) K} {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (G : NF23 L F eW W B₀' B₁' B₂') :
    finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁)ᵀ.mulVecLin)) = G.kR := by
  rw [← finrank_span_fromRows_zero (p := Fin G.q₂)]
  have e : Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (Matrix.fromRows (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁)ᵀ
        (0 : Matrix (Fin G.q₂) _ K)).mulVecLin) =
      Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
        Set.range ((G.W'ᵀ * (((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂)ᵀ).reindex G.eQ
          (Equiv.refl _)).mulVecLin) := by
    congr 1
    refine Set.iUnion₂_congr fun B hB => ?_
    rw [Q2b1W_eq F G B hB]
  have hWt : IsUnit G.W'ᵀ.det := by rw [Matrix.det_transpose]; exact G.hW'
  rw [e, finrank_span_reindex_rows _ (fun B => G.W'ᵀ * (((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂)ᵀ)
    G.eQ, finrank_span_mul_left _ (fun B => (((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂)ᵀ) hWt,
    G.drow2b]

/-- **Lemma 2.3(3), second bound**: `3 k_R' + s_R' ≤ 2 r_{1R}' + z_{0R}' + d_col(Q_{2b,1L})`. -/
theorem lem23_3b [IsAlgClosed K] (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) (hRQ2 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0)
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (h₀ : B₀' ∈ L) (h₁ : B₁' ∈ L) (h₂ : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (G : NF23 L F eW W B₀' B₁' B₂') :
    3 * G.kR + Fintype.card (XI G.ε G.z0) ≤
      2 * Fintype.card (YI G.ε) + G.z0 + finrank K (Submodule.span K
        (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
          Set.range (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁).mulVecLin)) := by
  have h := dcol_Q2b1L_raw F eW W hRQ2 h₀ h₁ h₂ hspan G
  rw [drow_Q2b1L F G] at h
  exact h

end Stage2

end L23B
end KDV
