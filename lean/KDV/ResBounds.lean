import KDV.ResidualCol
import KDV.EightFifths

/-!
# Generic bounds for the explicit residual (behind Lemma 2.3(4))

Let `L` be a space of `(r + c) × (r + b)` matrices over an algebraically closed field `K`, all of rank `≤ r`,
containing `diag(I_r, 0)`, with `dim L ≤ 4`; write `B = (P Q; R S)` and `N = ncrk(L) − r`. Fix a compression
`(U, V)` of `Q(L)` with adapted coordinates `D` (`q = b − dim U`, `p' = r − dim V`), the residual
`𝓜(B) = (P₂₁ Q₂₁; R₁ 0)` (`Q₂₁ = T₂ Q G₂`, `R₁ = R E₁`), and a linear map `R_low` with
`rank R₁(B) + rank R_low(B) ≤ rank R(B)` on `L`; let `σ = crk R_low(L)`.

* `residual_drow`: `d_row(Q₂₁) + d_row(R₁) ≤ d_row(𝓜)` (project the row span of `𝓜` onto the `Q`-columns: the image
  contains the rows of `Q₂₁`, the kernel those of `(R₁ 0)`).
* `dR_le`: `d_R ≤ d_row(R₁) + p'` (`E₁ᵀ` maps the rows of `R` onto those of `R₁`, with kernel of dimension `p'`).
* `crk_res_le`: `crk 𝓜 ≤ r − r_Q + q − σ`: pointwise `rank 𝓜 + rank R + rank Q₁₂ ≤ r + rank R₁`
  (`rank_resM_le`) and `rank Q ≤ rank Q₁₂ + q`, at a common generic point of `𝓜`, `R_low` and `Q`.
* `N_bounds`: with `[Tom26c, Theorem 1.4(3)]` (`H_span3`) for `𝓜` (`dim 𝓜 ≤ 3`, `ncrk 𝓜 ≥ N`):
  `3N + d_row(Q₂₁) + d_R − p' + 6 r_Q + 6σ − 6q ≤ 6r` and `3N + d_col(Q₂₁) + d_col(R₁) + 6 r_Q + 6σ − 6q ≤ 6r`.
* `maxU_codim`, `maxU_q`: for the largest `U = {u : Q(B) u ∈ V ∀ B ∈ L}`, `b − dim U = d_row(T₂ Q)` and
  `q = d_row(Q₂₁)`.
-/

namespace KDV.ResBounds

open Matrix Module MLNC KDV.Residual KDV.EightFifths

variable {K : Type} [Field K]

/-- `d_row(S)`: the dimension of the span of the row spaces. -/
noncomputable def rowDim {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n K)) : ℕ :=
  finrank K (rowSpan S)

/-- `d_col(S)`: the dimension of the span of the column spaces. -/
noncomputable def colDim {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n K)) : ℕ :=
  finrank K (colSpan S)

/-- `crk(S)`: the maximal rank. -/
noncomputable def maxRk {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n K)) : ℕ :=
  sSup ((fun X : Matrix m n K => X.rank) '' S)

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- `Q(L)`. -/
def Qset (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) : Set (Matrix (Fin r) (Fin b) K) :=
  (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)

/-- `R(L)`. -/
def Rset (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) : Set (Matrix (Fin c) (Fin r) K) :=
  (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)

/-- `Q₂₁(L) = {T₂ Q(B) G₂}`. -/
noncomputable def Q21 (D : Coords r b U V) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    Set (Matrix (Fin D.p') (Fin D.q) K) :=
  (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => D.T₂ * B.toBlocks₁₂ * D.G₂) '' (L : Set _)

/-- `R₁(L) = {R(B) E₁}`. -/
noncomputable def R1 (D : Coords r b U V) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    Set (Matrix (Fin c) (Fin (finrank K V)) K) :=
  (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁ * D.E₁) '' (L : Set _)

/-! ### Row spans -/

/-- **`d_row(Q₂₁) + d_row(R₁) ≤ d_row(𝓜)`.** -/
theorem residual_drow (D : Coords r b U V) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) :
    rowDim (Q21 D L) + rowDim (R1 D L) ≤
      rowDim (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) := by
  unfold rowDim
  generalize hW : rowSpan (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) = W
  let πq : (Fin (finrank K V) ⊕ Fin D.q → K) →ₗ[K] (Fin D.q → K) := LinearMap.funLeft K K Sum.inr
  let ιp : (Fin (finrank K V) → K) →ₗ[K] (Fin (finrank K V) ⊕ Fin D.q → K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  have hιp : ∀ v, ιp v = Sum.elim v 0 := fun v => by
    funext i
    rcases i with i | i <;> rfl
  have hιinj : Function.Injective ιp := by
    intro v w hvw
    rw [hιp, hιp] at hvw
    funext i
    exact congrFun hvw (Sum.inl i)
  -- the projection onto the `Q`-columns contains the rows of `Q₂₁`
  have hQ : rowSpan (Q21 D L) ≤ W.map πq := by
    unfold rowSpan
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, ⟨B, hB, rfl⟩, w, rfl⟩ := hx
    refine ⟨(resM D B)ᵀ *ᵥ Sum.elim w 0, ?_, ?_⟩
    · rw [← hW]
      apply Submodule.subset_span
      simp only [Set.mem_iUnion]
      exact ⟨resM D B, ⟨B, hB, rfl⟩, Sum.elim w 0, rfl⟩
    · show ((resM D B)ᵀ *ᵥ Sum.elim w 0) ∘ Sum.inr = (D.T₂ * B.toBlocks₁₂ * D.G₂)ᵀ *ᵥ w
      rw [resM_eq, hS B hB, Matrix.zero_mul, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
      funext i
      simp
  -- the kernel contains the rows of `(R₁ 0)`
  have hR : (rowSpan (R1 D L)).map ιp ≤ W ⊓ LinearMap.ker πq := by
    unfold rowSpan
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, ⟨B, hB, rfl⟩, w, rfl⟩ := hx
    have he : ιp ((B.toBlocks₂₁ * D.E₁)ᵀ *ᵥ w) = (resM D B)ᵀ *ᵥ Sum.elim 0 w := by
      rw [hιp, resM_eq, hS B hB, Matrix.zero_mul, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
      funext i
      rcases i with i | i <;> simp
    refine ⟨?_, ?_⟩
    · show ιp ((B.toBlocks₂₁ * D.E₁)ᵀ *ᵥ w) ∈ W
      rw [he, ← hW]
      apply Submodule.subset_span
      simp only [Set.mem_iUnion]
      exact ⟨resM D B, ⟨B, hB, rfl⟩, Sum.elim 0 w, rfl⟩
    · show πq (ιp ((B.toBlocks₂₁ * D.E₁)ᵀ *ᵥ w)) = 0
      rw [hιp]
      rfl
  have h1 := finrank_map_add_inf_ker_le πq W
  have h2 := Submodule.finrank_mono hQ
  have h3 := Submodule.finrank_mono hR
  rw [← (Submodule.equivMapOfInjective ιp hιinj _).finrank_eq] at h3
  omega

/-- **`d_R ≤ d_row(R₁) + p'`.** -/
theorem dR_le (D : Coords r b U V) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    rowDim (Rset L) ≤ rowDim (R1 D L) + D.p' := by
  let f := D.E₁ᵀ.mulVecLin
  have hle : (rowSpan (Rset L)).map f ≤ rowSpan (R1 D L) := by
    unfold rowSpan
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, ⟨B, hB, rfl⟩, w, rfl⟩ := hx
    apply Submodule.subset_span
    simp only [Set.mem_iUnion]
    refine ⟨B.toBlocks₂₁ * D.E₁, ⟨B, hB, rfl⟩, w, ?_⟩
    show (B.toBlocks₂₁ * D.E₁)ᵀ *ᵥ w = D.E₁ᵀ *ᵥ (B.toBlocks₂₁ᵀ *ᵥ w)
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
  have h1 := finrank_le_map_add f (rowSpan (Rset L))
  have h2 := Submodule.finrank_mono hle
  have h3 : finrank K (LinearMap.ker f) ≤ D.p' := by
    have k1 := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun] at k1
    have k2 : finrank K V ≤ D.E₁ᵀ.rank := by
      have e : D.E₁ᵀ * D.T₁ᵀ = 1 := by rw [← Matrix.transpose_mul, D.hT₁E₁, Matrix.transpose_one]
      have e1 := Matrix.rank_mul_le_left D.E₁ᵀ D.T₁ᵀ
      rw [e, Matrix.rank_one, Fintype.card_fin] at e1
      exact e1
    have e2 : D.E₁ᵀ.rank = finrank K (LinearMap.range f) := rfl
    have hp := D.hp
    omega
  unfold rowDim
  omega

/-! ### The commutative rank of the residual -/

/-- `rank Q(B) ≤ rank Q₁₂(B) + q`. -/
theorem rank_Q_le (D : Coords r b U V) {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (hQ : ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) : B.toBlocks₁₂.rank ≤ (D.T₁ * B.toBlocks₁₂ * D.G₁).rank + D.q := by
  have hEY := split_E D (T₂_mul_G₁ D hQ)
  have e : B.toBlocks₁₂ = B.toBlocks₁₂ * D.G₁ * D.H₁ + B.toBlocks₁₂ * D.G₂ * D.H₂ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, D.hG, Matrix.mul_one]
  have e1 : (B.toBlocks₁₂ * D.G₁ * D.H₁).rank ≤ (D.T₁ * B.toBlocks₁₂ * D.G₁).rank := by
    calc (B.toBlocks₁₂ * D.G₁ * D.H₁).rank ≤ (B.toBlocks₁₂ * D.G₁).rank := Matrix.rank_mul_le_left _ _
      _ = (D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁)).rank := by rw [Matrix.mul_assoc D.T₁, hEY]
      _ ≤ _ := Matrix.rank_mul_le_right _ _
  have e2 : (B.toBlocks₁₂ * D.G₂ * D.H₂).rank ≤ D.q := by
    calc (B.toBlocks₁₂ * D.G₂ * D.H₂).rank ≤ (B.toBlocks₁₂ * D.G₂).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin D.q) := Matrix.rank_le_card_width _
      _ = D.q := Fintype.card_fin _
  calc B.toBlocks₁₂.rank = _ := by rw [← e]
    _ ≤ _ := rank_add_le_res _ _
    _ ≤ _ := by omega

/-- **`crk 𝓜 ≤ r − r_Q + q − σ`.** -/
theorem crk_res_le [Infinite K] (D : Coords r b U V)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0)
    (hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0)
    (hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) {m n : ℕ}
    (Rlow : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin m) (Fin n) K)
    (hlow : ∀ B ∈ L, (B.toBlocks₂₁ * D.E₁).rank + (Rlow B).rank ≤ B.toBlocks₂₁.rank) :
    (maxRk (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) : ℤ) ≤
      r - maxRk (Qset L) + D.q - maxRk (Rlow '' (L : Set _)) := by
  have hpt : ∀ B ∈ L, (resM D B).rank + (Rlow B).rank + B.toBlocks₁₂.rank ≤ r + D.q := by
    intro B hB
    have h1 := rank_resM_le D (hS B hB) (hRQ B hB) (hRPQ B hB) (hQ B hB)
    have h2 := hlow B hB
    have h3 := rank_Q_le D (hQ B hB)
    omega
  obtain ⟨_, ⟨B₁, hB₁, rfl⟩, hk₁⟩ := Nat.sSup_mem
    (s := (fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) '' (resSpace D L : Set _))
    ⟨0, 0, zero_mem _, Matrix.rank_zero⟩ ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
  obtain ⟨_, ⟨B₂, hB₂, rfl⟩, hk₂⟩ := Nat.sSup_mem
    (s := (fun X : Matrix (Fin m) (Fin n) K => X.rank) '' (Rlow '' (L : Set _)))
    ⟨0, 0, ⟨0, L.zero_mem, map_zero Rlow⟩, Matrix.rank_zero⟩
    ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
  obtain ⟨_, ⟨B₃, hB₃, rfl⟩, hk₃⟩ := Nat.sSup_mem
    (s := (fun X : Matrix (Fin r) (Fin b) K => X.rank) '' (Qset L))
    ⟨0, 0, ⟨0, L.zero_mem, rfl⟩, Matrix.rank_zero⟩ ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
  obtain ⟨B₀, hB₀, g1, g2, g3⟩ := exists_generic3 L (resLin D) Rlow blk₁₂ hB₁ hB₂ hB₃ hk₁.symm.le
    hk₂.symm.le (show maxRk (Qset L) ≤ (blk₁₂ B₃).rank from hk₃.symm.le)
  have g1' : maxRk (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) ≤
      (resM D B₀).rank := g1
  have g2' : maxRk (Rlow '' (L : Set _)) ≤ (Rlow B₀).rank := g2
  have g3' : maxRk (Qset L) ≤ B₀.toBlocks₁₂.rank := g3
  have hB := hpt B₀ hB₀
  omega

/-! ### The `N`-bounds -/

/-- **The `N`-row and `N`-col bounds**, from `[Tom26c, Theorem 1.4(3)]` for the residual:
`3N + d_row(Q₂₁) + d_R − p' + 6 r_Q + 6σ − 6q ≤ 6r` and `3N + d_col(Q₂₁) + d_col(R₁) + 6 r_Q + 6σ − 6q ≤ 6r`. -/
theorem N_bounds [IsAlgClosed K] (h3 : H_span3) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hr : 1 ≤ r)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D : Coords r b U V) {m n : ℕ}
    (Rlow : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin m) (Fin n) K)
    (hlow : ∀ B ∈ L, (B.toBlocks₂₁ * D.E₁).rank + (Rlow B).rank ≤ B.toBlocks₂₁.rank) :
    3 * ((ncrkB L : ℤ) - r) + rowDim (Q21 D L) + rowDim (Rset L) - D.p' + 6 * maxRk (Qset L) +
        6 * maxRk (Rlow '' (L : Set _)) - 6 * D.q ≤ 6 * r ∧
      3 * ((ncrkB L : ℤ) - r) + colDim (Q21 D L) + colDim (R1 D L) + 6 * maxRk (Qset L) +
        6 * maxRk (Rlow '' (L : Set _)) - 6 * D.q ≤ 6 * r := by
  have hHI := fun B (hB : B ∈ L) => MLNC.lem_higher_id K r c b L hA hrk B hB
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 1
  -- the residual space, reindexed to `Fin`
  let 𝓜 := (resSpace D L).map (Matrix.reindexLinearEquiv K K finSumFinEquiv finSumFinEquiv).toLinearMap
  have hcar : (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' (resSpace D L : Set _) := by
    simp only [𝓜, Submodule.map_coe]
    rfl
  have hdimM : finrank K 𝓜 ≤ 3 := by
    have e1 : finrank K 𝓜 = finrank K (resSpace D L) := LinearEquiv.finrank_map_eq _ _
    have e2 := finrank_res D L hA hr
    omega
  have hn : ncrkB L ≤ r + ncrkOver K (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) := by
    have hc := Popcount.hasComp_ncrk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K))
    rw [hcar] at hc
    have h := ncrk_le_of_res D L hS hQ (hasComp_of_reindex finSumFinEquiv finSumFinEquiv _ hc)
    rw [← hcar] at h
    exact h
  have hcrk : maxRk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) =
      maxRk (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) := by
    unfold maxRk
    rw [hcar]
    exact sSup_rank_reindex _ _ _
  have hrow : rowDim (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) ≤
      rowDim (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) := by
    unfold rowDim
    rw [hcar]
    exact finrank_rowSpan_le_reindex _ _ _
  have hcol : colDim (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) ≤
      colDim (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) := by
    unfold colDim
    rw [hcar]
    exact finrank_colSpan_le_reindex _ _ _
  -- `[Tom26c, Theorem 1.4(3)]` for the residual
  have H := h3 K (D.p' + c) (finrank K V + D.q) 𝓜 hdimM
  have Hc : (colDim (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) : ℤ) ≤
      3 * (2 * maxRk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) -
        ncrkOver K (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K))) := H.1
  have Hr : (rowDim (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) : ℤ) ≤
      3 * (2 * maxRk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) -
        ncrkOver K (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K))) := H.2
  -- the residual bounds
  have e1 := residual_drow D L hS
  have e2 := dR_le D L
  have e3 := crk_res_le D L hS hRQ hRPQ hQ Rlow hlow
  have e4 : colDim (Q21 D L) + colDim (R1 D L) ≤
      colDim (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) :=
    (residual_dcol L hS hQ D).1
  constructor <;> omega

/-! ### The largest compression domain -/

/-- `U_max = {u : Q(B) u ∈ V for all B ∈ L}`. -/
def maxU (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (V : Submodule K (Fin r → K)) :
    Submodule K (Fin b → K) where
  carrier := {u | ∀ B ∈ L, B.toBlocks₁₂ *ᵥ u ∈ V}
  add_mem' {u w} hu hw B hB := by
    rw [Matrix.mulVec_add]
    exact V.add_mem (hu B hB) (hw B hB)
  zero_mem' B _ := by
    rw [Matrix.mulVec_zero]
    exact V.zero_mem
  smul_mem' a {u} hu B hB := by
    rw [Matrix.mulVec_smul]
    exact V.smul_mem a (hu B hB)

theorem mem_maxU {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)} {u : Fin b → K} :
    u ∈ maxU L V ↔ ∀ B ∈ L, B.toBlocks₁₂ *ᵥ u ∈ V :=
  Iff.rfl

/-- `V = ker T₂`. -/
theorem mem_V_iff (D : Coords r b U V) (v : Fin r → K) : v ∈ V ↔ D.T₂ *ᵥ v = 0 := by
  refine ⟨D.hV v, fun hv => ?_⟩
  have hle : V ≤ LinearMap.ker D.T₂.mulVecLin := fun x hx => LinearMap.mem_ker.mpr (D.hV x hx)
  have hdim : finrank K V = finrank K (LinearMap.ker D.T₂.mulVecLin) := by
    have k1 := LinearMap.finrank_range_add_finrank_ker D.T₂.mulVecLin
    rw [Module.finrank_fin_fun] at k1
    have k2 : D.p' ≤ D.T₂.rank := by
      have e1 := Matrix.rank_mul_le_left D.T₂ D.E₂
      rw [D.hT₂E₂, Matrix.rank_one, Fintype.card_fin] at e1
      exact e1
    have k3 : D.T₂.rank ≤ D.p' := by
      have h := Matrix.rank_le_card_height D.T₂
      rwa [Fintype.card_fin] at h
    have e2 : D.T₂.rank = finrank K (LinearMap.range D.T₂.mulVecLin) := rfl
    have hp := D.hp
    omega
  rw [Submodule.eq_of_le_of_finrank_eq hle hdim]
  exact LinearMap.mem_ker.mpr hv

/-- **`b − dim U_max = d_row(T₂ Q)`**: `U_max` is the orthogonal complement of the row span of `T₂ Q(L)`. -/
theorem maxU_codim (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D : Coords r b (maxU L V) V) :
    b - finrank K (maxU L V) =
      rowDim ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => D.T₂ * B.toBlocks₁₂) '' (L : Set _)) := by
  have he : maxU L V = Span1.perp (rowSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      D.T₂ * B.toBlocks₁₂) '' (L : Set _))) := by
    ext u
    rw [Span1.mem_perp, mem_maxU]
    constructor
    · intro hu w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        simp only [Set.mem_iUnion] at hx
        obtain ⟨X, ⟨B, hB, rfl⟩, z, rfl⟩ := hx
        have h0 : D.T₂ *ᵥ (B.toBlocks₁₂ *ᵥ u) = 0 := (mem_V_iff D _).mp (hu B hB)
        show u ⬝ᵥ ((D.T₂ * B.toBlocks₁₂)ᵀ *ᵥ z) = 0
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, h0, zero_dotProduct]
      | zero => exact dotProduct_zero u
      | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
      | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
    · intro hu B hB
      rw [mem_V_iff D]
      funext i
      have h := hu ((D.T₂ * B.toBlocks₁₂)ᵀ *ᵥ Pi.single i 1) (Submodule.subset_span (by
        simp only [Set.mem_iUnion]
        exact ⟨_, ⟨B, hB, rfl⟩, Pi.single i 1, rfl⟩))
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_single, mul_one] at h
      rw [Matrix.mulVec_mulVec]
      exact h
  have h := Span1.finrank_perp (rowSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
    D.T₂ * B.toBlocks₁₂) '' (L : Set _)))
  rw [← he, Fintype.card_fin] at h
  unfold rowDim
  omega

/-- `d_row(Q₂₁) = d_row(T₂ Q)`: `T₂ Q = Q₂₁ H₂` and `H₂ᵀ` is injective. -/
theorem rowDim_Q21 (D : Coords r b U V) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) :
    rowDim (Q21 D L) =
      rowDim ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => D.T₂ * B.toBlocks₁₂) '' (L : Set _)) := by
  have hinj : Function.Injective D.H₂ᵀ.mulVecLin := by
    intro x y hxy
    have h := congrArg (fun z => D.G₂ᵀ *ᵥ z) hxy
    have e : D.G₂ᵀ * D.H₂ᵀ = 1 := by rw [← Matrix.transpose_mul, D.hH₂G₂, Matrix.transpose_one]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, e, Matrix.one_mulVec] at h
    exact h
  have key : ∀ B ∈ L, ∀ z : Fin D.p' → K,
      D.H₂ᵀ *ᵥ ((D.T₂ * B.toBlocks₁₂ * D.G₂)ᵀ *ᵥ z) = (D.T₂ * B.toBlocks₁₂)ᵀ *ᵥ z := by
    intro B hB z
    have hY := T₂_mul_G₁ D (hQ B hB)
    have e : D.T₂ * B.toBlocks₁₂ = D.T₂ * B.toBlocks₁₂ * D.G₂ * D.H₂ := by
      calc D.T₂ * B.toBlocks₁₂ = D.T₂ * (B.toBlocks₁₂ * (D.G₁ * D.H₁ + D.G₂ * D.H₂)) := by
            rw [D.hG, Matrix.mul_one]
        _ = D.T₂ * (B.toBlocks₁₂ * D.G₁) * D.H₁ + D.T₂ * B.toBlocks₁₂ * D.G₂ * D.H₂ := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = _ := by rw [hY, Matrix.zero_mul, zero_add]
    conv_rhs => rw [e]
    simp only [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have heq : (rowSpan (Q21 D L)).map D.H₂ᵀ.mulVecLin =
      rowSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => D.T₂ * B.toBlocks₁₂) '' (L : Set _)) := by
    apply le_antisymm
    · unfold rowSpan
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_iUnion] at hx
      obtain ⟨X, ⟨B, hB, rfl⟩, z, rfl⟩ := hx
      apply Submodule.subset_span
      simp only [Set.mem_iUnion]
      exact ⟨_, ⟨B, hB, rfl⟩, z, (key B hB z).symm⟩
    · unfold rowSpan
      rw [Submodule.span_le]
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨X, ⟨B, hB, rfl⟩, z, rfl⟩ := hx
      refine ⟨(D.T₂ * B.toBlocks₁₂ * D.G₂)ᵀ *ᵥ z, Submodule.subset_span ?_, key B hB z⟩
      simp only [Set.mem_iUnion]
      exact ⟨_, ⟨B, hB, rfl⟩, z, rfl⟩
  unfold rowDim
  rw [← heq]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))

/-- **`q = d_row(Q₂₁)` for the largest compression domain.** -/
theorem maxU_q (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D : Coords r b (maxU L V) V) :
    D.q = rowDim (Q21 D L) := by
  have h1 := D.hq
  have h2 := maxU_codim L D
  have h3 := rowDim_Q21 D L fun B hB u hu => mem_maxU.mp hu B hB
  omega

end KDV.ResBounds
