import KDV.ResBounds

/-!
# Lemma 2.3(5): the reduced residual `Ñ`

Let `L` be as in Lemma 2.1, `(U, V)` a compression of `Q(L)` with adapted coordinates `D` (`p = dim V`,
`p' = r − p`, `q = b − dim U`), and `𝓜(B) = (T₂ P E₁  T₂ Q G₂; R E₁  0)` the residual. For a matrix
`Π : K^{p'} → K^{p''}` with a right inverse put `Ñ(B) = diag(Π, 1) 𝓜(B) = (Π T₂ P E₁  Π T₂ Q G₂; R E₁  0)`
(`resT`), and suppose `M R(B) = R_low(B) Π T₂` on `L` for a matrix `M` and a linear map `R_low`.

* (n) A compression of `Ñ(L)` of size `k` pulls back to one of `𝓜(L)` of size `k + dim ker diag(Π, 1)
  ≤ k + (p' − p'')` (`hasComp_of_left`), so `N − (p' − p'') ≤ ncrk Ñ(L)`.
* (c) Pointwise `rank Ñ(B) + rank T₁ Q G₁ + rank R_low(B) ≤ p + p''` (`rank_resT_le`): `Ñ(B)` maps
  `W₀ = im(T₁ Q G₁) ⊕ K^q` into `ker R_low(B) ⊕ 0`, because `R E₁ T₁ Q G₁ = R Q G₁ = 0` and
  `R_low Π T₂ (P Q G₁ w + Q G₂ z) = M R (P Q G₁ w + Q G₂ z) = 0`. At a common generic point,
  `crk Ñ(L) ≤ (p − s) + (p'' − σ)` whenever `s` and `σ` are attained by `rank T₁ Q G₁` and `rank R_low`.
* (dc), (dr) For `F(B) = (X Y; Z 0)`, `d_col(Y) + d_col(Z) ≤ d_col(F)` and `d_row(Y) + d_row(Z) ≤ d_row(F)`
  (`colDim_blocks_le`, `rowDim_blocks_le`); applied to `Ñ`.
* (5a), (5b) `[Tom26c, Theorem 1.4(3)]` for `Ñ(L)` (`dim ≤ 3` as `Ñ(A) = 0`).
-/

namespace KDV.ResTilde

open Matrix Module MLNC KDV.Residual KDV.EightFifths KDV.ResBounds

variable {K : Type} [Field K]

/-! ### General helpers -/

/-- A compression of `S'` of size `k` pulls back along `M ↦ P M` to one of `S` of size `k + dim ker P`. -/
theorem hasComp_of_left {m m' n : Type} [Fintype m] [Fintype m'] [Fintype n] {S : Set (Matrix m n K)}
    {S' : Set (Matrix m' n K)} (P : Matrix m' m K) (hS : ∀ X ∈ S, P * X ∈ S') {k : ℕ}
    (h : Popcount.HasComp S' k) : Popcount.HasComp S (k + finrank K (LinearMap.ker P.mulVecLin)) := by
  obtain ⟨U', V', hUV, hk⟩ := h
  refine ⟨U', V'.comap P.mulVecLin, fun X hX u hu => ?_, ?_⟩
  · show P *ᵥ (X *ᵥ u) ∈ V'
    rw [Matrix.mulVec_mulVec]
    exact hUV _ (hS X hX) u hu
  · have h1 := finrank_comap_le P.mulVecLin V'
    have h2 := Submodule.finrank_mono (inf_le_left : V' ⊓ LinearMap.range P.mulVecLin ≤ V')
    omega

/-- `d_col(Y) + d_col(Z) ≤ d_col(F)` for `F(i) = (X(i) Y(i); Z(i) 0)`. -/
theorem colDim_blocks_le {ι : Type} (S : Set ι) {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁]
    [Fintype n₂] (F : ι → Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K) (X : ι → Matrix m₁ n₁ K) (Y : ι → Matrix m₁ n₂ K)
    (Z : ι → Matrix m₂ n₁ K) (hF : ∀ i ∈ S, F i = Matrix.fromBlocks (X i) (Y i) (Z i) 0) :
    colDim (Y '' S) + colDim (Z '' S) ≤ colDim (F '' S) := by
  unfold colDim
  let πb : (m₁ ⊕ m₂ → K) →ₗ[K] (m₂ → K) := LinearMap.funLeft K K Sum.inr
  let ιt : (m₁ → K) →ₗ[K] (m₁ ⊕ m₂ → K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  have hιt : ∀ v, ιt v = Sum.elim v 0 := fun v => by
    funext j
    rcases j with j | j <;> rfl
  have hιinj : Function.Injective ιt := by
    intro v w hvw
    rw [hιt, hιt] at hvw
    funext j
    exact congrFun hvw (Sum.inl j)
  have hbot : colSpan (Z '' S) ≤ (colSpan (F '' S)).map πb := by
    rw [colSpan, Submodule.span_le]
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨_, ⟨i, hi, rfl⟩, w, rfl⟩ := hx
    refine ⟨F i *ᵥ Sum.elim w 0, Submodule.subset_span ?_, ?_⟩
    · simp only [Set.mem_iUnion]
      exact ⟨F i, ⟨i, hi, rfl⟩, Sum.elim w 0, rfl⟩
    · show (F i *ᵥ Sum.elim w 0) ∘ Sum.inr = Z i *ᵥ w
      rw [hF i hi, Matrix.fromBlocks_mulVec]
      funext j
      simp
  have htop : (colSpan (Y '' S)).map ιt ≤ colSpan (F '' S) ⊓ LinearMap.ker πb := by
    rw [colSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨_, ⟨i, hi, rfl⟩, w, rfl⟩ := hx
    have he : ιt (Y i *ᵥ w) = F i *ᵥ Sum.elim 0 w := by
      rw [hιt, hF i hi, Matrix.fromBlocks_mulVec]
      funext j
      rcases j with j | j <;> simp
    refine ⟨?_, ?_⟩
    · show ιt (Y i *ᵥ w) ∈ colSpan (F '' S)
      rw [he]
      apply Submodule.subset_span
      simp only [Set.mem_iUnion]
      exact ⟨F i, ⟨i, hi, rfl⟩, Sum.elim 0 w, rfl⟩
    · show πb (ιt (Y i *ᵥ w)) = 0
      rw [hιt]
      rfl
  have h1 := finrank_map_add_inf_ker_le πb (colSpan (F '' S))
  have h2 := Submodule.finrank_mono hbot
  have h3 := Submodule.finrank_mono htop
  rw [← (Submodule.equivMapOfInjective ιt hιinj _).finrank_eq] at h3
  omega

/-- `d_row(Y) + d_row(Z) ≤ d_row(F)` for `F(i) = (X(i) Y(i); Z(i) 0)`. -/
theorem rowDim_blocks_le {ι : Type} (S : Set ι) {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁]
    [Fintype n₂] (F : ι → Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K) (X : ι → Matrix m₁ n₁ K) (Y : ι → Matrix m₁ n₂ K)
    (Z : ι → Matrix m₂ n₁ K) (hF : ∀ i ∈ S, F i = Matrix.fromBlocks (X i) (Y i) (Z i) 0) :
    rowDim (Y '' S) + rowDim (Z '' S) ≤ rowDim (F '' S) := by
  unfold rowDim
  let πq : (n₁ ⊕ n₂ → K) →ₗ[K] (n₂ → K) := LinearMap.funLeft K K Sum.inr
  let ιp : (n₁ → K) →ₗ[K] (n₁ ⊕ n₂ → K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  have hιp : ∀ v, ιp v = Sum.elim v 0 := fun v => by
    funext j
    rcases j with j | j <;> rfl
  have hιinj : Function.Injective ιp := by
    intro v w hvw
    rw [hιp, hιp] at hvw
    funext j
    exact congrFun hvw (Sum.inl j)
  have hQ : rowSpan (Y '' S) ≤ (rowSpan (F '' S)).map πq := by
    rw [rowSpan, Submodule.span_le]
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨_, ⟨i, hi, rfl⟩, w, rfl⟩ := hx
    refine ⟨(F i)ᵀ *ᵥ Sum.elim w 0, Submodule.subset_span ?_, ?_⟩
    · simp only [Set.mem_iUnion]
      exact ⟨F i, ⟨i, hi, rfl⟩, Sum.elim w 0, rfl⟩
    · show ((F i)ᵀ *ᵥ Sum.elim w 0) ∘ Sum.inr = (Y i)ᵀ *ᵥ w
      rw [hF i hi, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
      funext j
      simp
  have hR : (rowSpan (Z '' S)).map ιp ≤ rowSpan (F '' S) ⊓ LinearMap.ker πq := by
    rw [rowSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨_, ⟨i, hi, rfl⟩, w, rfl⟩ := hx
    have he : ιp ((Z i)ᵀ *ᵥ w) = (F i)ᵀ *ᵥ Sum.elim 0 w := by
      rw [hιp, hF i hi, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
      funext j
      rcases j with j | j <;> simp
    refine ⟨?_, ?_⟩
    · show ιp ((Z i)ᵀ *ᵥ w) ∈ rowSpan (F '' S)
      rw [he]
      apply Submodule.subset_span
      simp only [Set.mem_iUnion]
      exact ⟨F i, ⟨i, hi, rfl⟩, Sum.elim 0 w, rfl⟩
    · show πq (ιp ((Z i)ᵀ *ᵥ w)) = 0
      rw [hιp]
      rfl
  have h1 := finrank_map_add_inf_ker_le πq (rowSpan (F '' S))
  have h2 := Submodule.finrank_mono hQ
  have h3 := Submodule.finrank_mono hR
  rw [← (Submodule.equivMapOfInjective ιp hιinj _).finrank_eq] at h3
  omega

/-! ### The reduced residual -/

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- `Ñ(B) = diag(Π, 1) 𝓜(B)`. -/
noncomputable def resT (D : Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K :=
  Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K) * resM D B

/-- **`Ñ(B) = (Π T₂ P E₁  Π T₂ Q G₂; R E₁  0)`** when `S(B) = 0`. -/
theorem resT_eq (D : Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hS : B.toBlocks₂₂ = 0) :
    resT D Pm B = Matrix.fromBlocks (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁) (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂)
      (B.toBlocks₂₁ * D.E₁) 0 := by
  rw [resT, resM_eq, hS, Matrix.zero_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_assoc]

/-- `B ↦ Ñ(B)` as a linear map. -/
noncomputable def resTLin (D : Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K where
  toFun := resT D Pm
  map_add' A B := by
    show Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K) * resM D (A + B) =
      Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K) * resM D A +
        Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K) * resM D B
    rw [show resM D (A + B) = resM D A + resM D B from (resLin D).map_add A B, Matrix.mul_add]
  map_smul' t A := by
    show Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K) * resM D (t • A) =
      t • (Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K) * resM D A)
    rw [show resM D (t • A) = t • resM D A from (resLin D).map_smul t A, Matrix.mul_smul]

/-- The space `Ñ(L)`. -/
noncomputable def resTSpace (D : Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    Submodule K (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K) :=
  L.map (resTLin D Pm)

/-- `Ñ(L)` reindexed to `Fin`. -/
noncomputable def resTF (D : Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    Submodule K (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K) :=
  (resTSpace D Pm L).map (Matrix.reindexLinearEquiv K K finSumFinEquiv finSumFinEquiv).toLinearMap

/-- `Π T₂ Q G₂ (L)`. -/
noncomputable def PQ21 (D : Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) : Set (Matrix (Fin p'') (Fin D.q) K) :=
  (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => Pm * D.T₂ * B.toBlocks₁₂ * D.G₂) '' (L : Set _)

/-- `B ↦ T₁ Q(B) G₁` as a linear map. -/
noncomputable def q12Lin (D : Coords r b U V) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin (finrank K V)) (Fin (finrank K U)) K where
  toFun B := D.T₁ * B.toBlocks₁₂ * D.G₁
  map_add' A B := by
    show D.T₁ * (A + B).toBlocks₁₂ * D.G₁ = D.T₁ * A.toBlocks₁₂ * D.G₁ + D.T₁ * B.toBlocks₁₂ * D.G₁
    rw [show (A + B).toBlocks₁₂ = A.toBlocks₁₂ + B.toBlocks₁₂ from rfl, Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by
    show D.T₁ * (t • A).toBlocks₁₂ * D.G₁ = t • (D.T₁ * A.toBlocks₁₂ * D.G₁)
    rw [show (t • A).toBlocks₁₂ = t • A.toBlocks₁₂ from rfl, Matrix.mul_smul, Matrix.smul_mul]

/-! ### (n): the non-commutative rank -/

/-- `p'' ≤ p'` and `dim ker diag(Π, 1) ≤ p' − p''`. -/
theorem ker_diag_le (D : Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    (hPm : ∃ Pm' : Matrix (Fin D.p') (Fin p'') K, Pm * Pm' = 1) :
    p'' ≤ D.p' ∧ finrank K (LinearMap.ker (Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K)).mulVecLin) +
      p'' ≤ D.p' := by
  obtain ⟨Pm', hPm'⟩ := hPm
  have hrk : p'' + c ≤ (Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K)).rank := by
    have e : Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K) *
        Matrix.fromBlocks Pm' 0 0 (1 : Matrix (Fin c) (Fin c) K) = 1 := by
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
        hPm', Matrix.fromBlocks_one]
    have e1 := Matrix.rank_mul_le_left (Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K))
      (Matrix.fromBlocks Pm' 0 0 (1 : Matrix (Fin c) (Fin c) K))
    rw [e, Matrix.rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at e1
    exact e1
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K)).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : (Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K)).rank =
      finrank K (LinearMap.range (Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K)).mulVecLin) := rfl
  omega

/-- **(n)**: `ncrk(L) ≤ r + ncrk Ñ(L) + (p' − p'')`. -/
theorem ncrk_le_resT (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D : Coords r b U V)
    {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K) (hPm : ∃ Pm' : Matrix (Fin D.p') (Fin p'') K, Pm * Pm' = 1) :
    ncrkB L + p'' ≤ r + ncrkOver K (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) +
      D.p' := by
  have hcar : (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' (resTSpace D Pm L : Set _) := by
    simp only [resTF, Submodule.map_coe]
    rfl
  have hc := Popcount.hasComp_ncrk (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K))
  rw [hcar] at hc
  have hc2 := hasComp_of_reindex finSumFinEquiv finSumFinEquiv _ hc
  have hc3 := hasComp_of_left (S := (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)))
    (Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K)) (by
      rintro _ ⟨B, hB, rfl⟩
      exact ⟨B, hB, rfl⟩) hc2
  have h := ncrk_le_of_res D L hS hQ hc3
  rw [← hcar] at h
  have hk := (ker_diag_le (c := c) D Pm hPm).2
  unfold ncrkB
  omega

/-! ### (c): the commutative rank -/

/-- **Pointwise**: `rank Ñ(B) + rank T₁ Q G₁ + rank R_low(B) ≤ p + p''`. -/
theorem rank_resT_le (D : Coords r b U V) {p'' m : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    (Mm : Matrix (Fin m) (Fin c) K) (Rl : Matrix (Fin m) (Fin p'') K)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hS : B.toBlocks₂₂ = 0)
    (hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0) (hRPQ : B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0)
    (hQ : ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (hM : Mm * B.toBlocks₂₁ = Rl * Pm * D.T₂) :
    (resT D Pm B).rank + (D.T₁ * B.toBlocks₁₂ * D.G₁).rank + Rl.rank ≤ finrank K V + p'' := by
  rw [resT_eq D Pm hS]
  have hY0 := T₂_mul_G₁ D hQ
  have hEY : D.E₁ * (D.T₁ * (B.toBlocks₁₂ * D.G₁)) = B.toBlocks₁₂ * D.G₁ := split_E D hY0
  have hEY' : D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁) = B.toBlocks₁₂ * D.G₁ := by
    rw [Matrix.mul_assoc D.T₁, hEY]
  -- `X = diag(T₁ Q G₁, 1)` has rank `rank T₁ Q G₁ + q`
  let X : Matrix (Fin (finrank K V) ⊕ Fin D.q) (Fin (finrank K U) ⊕ Fin D.q) K :=
    Matrix.fromBlocks (D.T₁ * B.toBlocks₁₂ * D.G₁) 0 0 1
  have hX : (D.T₁ * B.toBlocks₁₂ * D.G₁).rank + D.q ≤ X.rank := by
    obtain ⟨X₀, Y₀, hXY⟩ := HigherId2.exists_mul_mul_eq_one (D.T₁ * B.toBlocks₁₂ * D.G₁)
      (le_refl (D.T₁ * B.toBlocks₁₂ * D.G₁).rank)
    have h : Matrix.fromBlocks X₀ 0 0 (1 : Matrix (Fin D.q) (Fin D.q) K) * X *
        Matrix.fromBlocks Y₀ 0 0 (1 : Matrix (Fin D.q) (Fin D.q) K) = 1 := by
      simp only [X, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_one, hXY, Matrix.fromBlocks_one]
    have h1' : (1 : Matrix (Fin (D.T₁ * B.toBlocks₁₂ * D.G₁).rank ⊕ Fin D.q)
        (Fin (D.T₁ * B.toBlocks₁₂ * D.G₁).rank ⊕ Fin D.q) K).rank = (D.T₁ * B.toBlocks₁₂ * D.G₁).rank + D.q := by
      rw [Matrix.rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (D.T₁ * B.toBlocks₁₂ * D.G₁).rank + D.q = _ := h1'.symm
      _ = _ := by rw [h]
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  -- `R E₁ T₁ Q G₁ = R Q G₁ = 0`
  have hRY : B.toBlocks₂₁ * D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁) = 0 := by
    rw [Matrix.mul_assoc, hEY', ← Matrix.mul_assoc, hRQ, Matrix.zero_mul]
  -- `Ñ X = (Z₁ Z₂; 0 0)`
  have hNX : Matrix.fromBlocks (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁) (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂)
      (B.toBlocks₂₁ * D.E₁) 0 * X = Matrix.fromBlocks (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁))
      (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂) (0 : Matrix (Fin c) (Fin (finrank K U)) K) 0 := by
    simp only [X, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, hRY]
  have hNXr : (Matrix.fromBlocks (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁) (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂)
      (B.toBlocks₂₁ * D.E₁) 0 * X).rank ≤ (Matrix.fromCols (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁ *
        (D.T₁ * B.toBlocks₁₂ * D.G₁)) (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂)).rank := by
    rw [hNX]
    have e : Matrix.fromBlocks (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁))
        (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂) (0 : Matrix (Fin c) (Fin (finrank K U)) K) 0 =
        Matrix.fromRows (1 : Matrix (Fin p'') (Fin p'') K) 0 * Matrix.fromCols (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁ *
          (D.T₁ * B.toBlocks₁₂ * D.G₁)) (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂) := by
      rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
      ext (i | i) (j | j) <;> rfl
    rw [e]
    exact Matrix.rank_mul_le_right _ _
  -- `R_low (Z₁ Z₂) = 0`
  have hZ1 : Rl * (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁)) = 0 := by
    calc Rl * (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁)) =
        Rl * Pm * D.T₂ * B.toBlocks₁₁ * (D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁)) := by simp only [Matrix.mul_assoc]
      _ = Mm * B.toBlocks₂₁ * B.toBlocks₁₁ * (B.toBlocks₁₂ * D.G₁) := by rw [← hM, hEY']
      _ = Mm * (B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂) * D.G₁ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRPQ, Matrix.mul_zero, Matrix.zero_mul]
  have hZ2 : Rl * (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂) = 0 := by
    calc Rl * (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂) = Rl * Pm * D.T₂ * B.toBlocks₁₂ * D.G₂ := by
          simp only [Matrix.mul_assoc]
      _ = Mm * B.toBlocks₂₁ * B.toBlocks₁₂ * D.G₂ := by rw [← hM]
      _ = Mm * (B.toBlocks₂₁ * B.toBlocks₁₂) * D.G₂ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRQ, Matrix.mul_zero, Matrix.zero_mul]
  have hZ : Rl * Matrix.fromCols (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁))
      (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂) = 0 := by
    rw [Matrix.mul_fromCols, hZ1, hZ2, Matrix.fromCols_zero]
  have hsyl := Matrix.rank_add_rank_le_card_of_mul_eq_zero hZ
  rw [Fintype.card_fin] at hsyl
  have hS2 := Matrix.rank_mul_ge (Matrix.fromBlocks (Pm * D.T₂ * B.toBlocks₁₁ * D.E₁)
    (Pm * D.T₂ * B.toBlocks₁₂ * D.G₂) (B.toBlocks₂₁ * D.E₁) (0 : Matrix (Fin c) (Fin D.q) K)) X
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hS2
  omega

/-- **(c)**: `crk Ñ(L) ≤ (p − s) + (p'' − σ)` for `s`, `σ` attained by `rank T₁ Q G₁` and `rank R_low`. -/
theorem crk_resT_le [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0)
    (hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D : Coords r b U V) {p'' m : ℕ}
    (Pm : Matrix (Fin p'') (Fin D.p') K) (Mm : Matrix (Fin m) (Fin c) K)
    (Rlow : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin m) (Fin p'') K)
    (hM : ∀ B ∈ L, Mm * B.toBlocks₂₁ = Rlow B * Pm * D.T₂) {s σ : ℕ}
    (hs : ∃ B ∈ L, s ≤ (D.T₁ * B.toBlocks₁₂ * D.G₁).rank) (hσ : ∃ B ∈ L, σ ≤ (Rlow B).rank) :
    maxRk (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) + s + σ ≤
      finrank K V + p'' := by
  obtain ⟨B₁, hB₁, hs₁⟩ := hs
  obtain ⟨B₂, hB₂, hσ₂⟩ := hσ
  obtain ⟨_, ⟨B₃, hB₃, rfl⟩, hk₃⟩ := Nat.sSup_mem
    (s := (fun X : Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) '' (resTSpace D Pm L : Set _))
    ⟨0, 0, zero_mem _, Matrix.rank_zero⟩ ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
  obtain ⟨B₀, hB₀, g1, g2, g3⟩ := exists_generic3 L (resTLin D Pm) (q12Lin D) Rlow hB₃ hB₁ hB₂ hk₃.symm.le
    (show s ≤ (q12Lin D B₁).rank from hs₁) hσ₂
  have g1' : maxRk (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) ≤
      (resT D Pm B₀).rank := g1
  have g2' : s ≤ (D.T₁ * B₀.toBlocks₁₂ * D.G₁).rank := g2
  have hpt := rank_resT_le D Pm Mm (Rlow B₀) (hS B₀ hB₀) (hRQ B₀ hB₀) (hRPQ B₀ hB₀) (hQ B₀ hB₀) (hM B₀ hB₀)
  omega

/-! ### (dc), (dr): column and row spans -/

theorem dcol_resT (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (D : Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K) :
    colDim (PQ21 D Pm L) + colDim (R1 D L) ≤
      colDim (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) := by
  have h := colDim_blocks_le (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (resT D Pm)
    (fun B => Pm * D.T₂ * B.toBlocks₁₁ * D.E₁) (fun B => Pm * D.T₂ * B.toBlocks₁₂ * D.G₂)
    (fun B => B.toBlocks₂₁ * D.E₁) fun B hB => resT_eq D Pm (hS B hB)
  have e : (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) =
      resT D Pm '' (L : Set _) := by
    rw [resTSpace, Submodule.map_coe]
    rfl
  rw [e]
  exact h

theorem drow_resT (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (D : Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K) :
    rowDim (PQ21 D Pm L) + rowDim (R1 D L) ≤
      rowDim (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) := by
  have h := rowDim_blocks_le (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (resT D Pm)
    (fun B => Pm * D.T₂ * B.toBlocks₁₁ * D.E₁) (fun B => Pm * D.T₂ * B.toBlocks₁₂ * D.G₂)
    (fun B => B.toBlocks₂₁ * D.E₁) fun B hB => resT_eq D Pm (hS B hB)
  have e : (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) =
      resT D Pm '' (L : Set _) := by
    rw [resTSpace, Submodule.map_coe]
    rfl
  rw [e]
  exact h

/-! ### Lemma 2.3(5) -/

/-- **Lemma 2.3(5)** in hypothesis form: (n), (c), (dc), (dr), and with `[Tom26c, Theorem 1.4(3)]` (5a), (5b). -/
theorem resTilde [IsAlgClosed K] (h3 : H_span3) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hr : 1 ≤ r)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D : Coords r b U V) {p'' m : ℕ}
    (Pm : Matrix (Fin p'') (Fin D.p') K) (hPm : ∃ Pm' : Matrix (Fin D.p') (Fin p'') K, Pm * Pm' = 1)
    (Mm : Matrix (Fin m) (Fin c) K)
    (Rlow : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin m) (Fin p'') K)
    (hM : ∀ B ∈ L, Mm * B.toBlocks₂₁ = Rlow B * Pm * D.T₂) {s σ : ℕ}
    (hs : ∃ B ∈ L, s ≤ (D.T₁ * B.toBlocks₁₂ * D.G₁).rank) (hσ : ∃ B ∈ L, σ ≤ (Rlow B).rank) :
    let N : ℤ := (ncrkB L : ℤ) - r
    let nT : ℤ := ncrkOver K (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K))
    let cT : ℤ := maxRk (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K))
    let bd : ℤ := ((finrank K V : ℤ) - s) + ((p'' : ℤ) - σ)
    N - (D.p' - p'') ≤ nT ∧ cT ≤ bd ∧
      (colDim (PQ21 D Pm L) : ℤ) + colDim (R1 D L) ≤
        colDim (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) ∧
      (rowDim (PQ21 D Pm L) : ℤ) + rowDim (R1 D L) ≤
        rowDim (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) ∧
      3 * N - 3 * (D.p' - p'') + colDim (PQ21 D Pm L) + colDim (R1 D L) ≤ 6 * bd ∧
      3 * N - 3 * (D.p' - p'') + rowDim (PQ21 D Pm L) + rowDim (R1 D L) ≤ 6 * bd := by
  intro N nT cT bd
  have hHI := fun B (hB : B ∈ L) => MLNC.lem_higher_id K r c b L hA hrk B hB
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 1
  have hcar : (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' (resTSpace D Pm L : Set _) := by
    simp only [resTF, Submodule.map_coe]
    rfl
  -- (n), (c), (dc), (dr)
  have hn := ncrk_le_resT L hS hQ D Pm hPm
  have hp'' := (ker_diag_le (c := c) D Pm hPm).1
  have hc := crk_resT_le L hS hRQ hRPQ hQ D Pm Mm Rlow hM hs hσ
  have hdc := dcol_resT L hS D Pm
  have hdr := drow_resT L hS D Pm
  -- `dim Ñ(L) ≤ 3`
  have hA0 : resTLin D Pm (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) = 0 := by
    show Matrix.fromBlocks Pm 0 0 (1 : Matrix (Fin c) (Fin c) K) *
      resM D (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) = 0
    rw [resM_A, Matrix.mul_zero]
  have hne : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 (Sum.inl ⟨0, hr⟩)) (Sum.inl ⟨0, hr⟩)
    simp at this
  have hd1 := Dim3.finrank_map_add_one_le (resTLin D Pm) L hA hA0 hne
  have hd2 : finrank K (resTF D Pm L) = finrank K (resTSpace D Pm L) := LinearEquiv.finrank_map_eq _ _
  have hdimT : finrank K (resTF D Pm L) ≤ 3 := by
    unfold resTSpace at hd2
    omega
  -- `[Tom26c, Theorem 1.4(3)]` for `Ñ(L)`
  have H := h3 K (p'' + c) (finrank K V + D.q) (resTF D Pm L) hdimT
  have Hc : (colDim (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) : ℤ) ≤
      3 * (2 * maxRk (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) -
        ncrkOver K (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K))) := H.1
  have Hr : (rowDim (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) : ℤ) ≤
      3 * (2 * maxRk (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) -
        ncrkOver K (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K))) := H.2
  have hcrk : maxRk (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) =
      maxRk (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) := by
    unfold maxRk
    rw [hcar]
    exact sSup_rank_reindex _ _ _
  have hcol : colDim (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) ≤
      colDim (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) := by
    unfold colDim
    rw [hcar]
    exact finrank_colSpan_le_reindex _ _ _
  have hrow : rowDim (resTSpace D Pm L : Set (Matrix (Fin p'' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) ≤
      rowDim (resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) := by
    unfold rowDim
    rw [hcar]
    exact finrank_rowSpan_le_reindex _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end KDV.ResTilde
