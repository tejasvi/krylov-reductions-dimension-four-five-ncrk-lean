import KDV.KrylovLoop

/-!
# The Krylov loop: termination

At an admissible `X` whose stacked pencil has no injective part (`U M_i V = (⊕ L_ε) ⊕ 0`):

* the images of the pencil lie in `U⁻¹` of the `L`-rows, a space of dimension `≤ r₁ = Σ ε` (`mem_SL`);
* the generic pencil has rank `≥ r₁` (`⊕ L_ε` has a right inverse), and the Krylov vectors `T₁ Q_Q w` lie in its
  kernel, so `r_{Q_Q} ≤ rank Q_Q ≤ dim ker M_X ≤ dim X − r₁`;
* `U = X ⊕ K^{b'}`, `V = Π⁻¹(W)` is a compression of `Q'` with `dim V ≤ dim X + r₁` and codimension
  `r_Q − dim X` (`terminal`).
-/

namespace KDV
namespace Krylov

open Matrix Module MLNC

variable {K : Type} [Field K] {rq c' b' : ℕ}

theorem finrank_comap_le_of_injective {M₁ M₂ : Type} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
    [Module K M₂] [FiniteDimensional K M₁] [FiniteDimensional K M₂] (f : M₁ →ₗ[K] M₂) (hf : Function.Injective f)
    (W : Submodule K M₂) : finrank K (W.comap f) ≤ finrank K W := by
  have h := Residual.finrank_comap_le f W
  rw [LinearMap.ker_eq_bot.mpr hf, finrank_bot, add_zero] at h
  exact h.trans (Submodule.finrank_mono inf_le_left)

theorem mulVecLin_injective {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n K} (hU : IsUnit U.det) :
    Function.Injective U.mulVecLin := by
  intro v w h
  have h' := congrArg (U⁻¹ *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU] using h'

/-- **Images of a pencil without injective part lie in `U⁻¹` of the `L`-rows.** -/
theorem mem_SL {m s a zr z0 k : ℕ} {ε : Fin k → ℕ} {eR : Fin m ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin m) (Fin m) K}
    {V : Matrix (Fin s) (Fin s) K} {A' : Matrix (Fin a) (Fin 0) K} {BD : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K}
    {M : Matrix (Fin m) (Fin s) K} (hVd : IsUnit V.det)
    (h : (U * M * V).reindex eR eC = Matrix.fromBlocks A' 0 0 (Matrix.fromBlocks BD 0 0 0)) (z : Fin s → K) :
    U *ᵥ (M *ᵥ z) ∈ Submodule.span K
      (Set.range fun σ : (Σ i, Fin (ε i)) => Pi.single (eR.symm (Sum.inr (Sum.inl σ))) (1 : K)) := by
  set γ := V⁻¹ *ᵥ z with hγ
  have hVγ : V *ᵥ γ = z := by
    rw [hγ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVd, Matrix.one_mulVec]
  have hz : U *ᵥ (M *ᵥ z) = (U * M * V) *ᵥ γ := by
    rw [← hVγ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hz]
  have hN : ∀ ρ, ((U * M * V) *ᵥ γ) (eR.symm ρ) = ((U * M * V).reindex eR eC *ᵥ (γ ∘ eC.symm)) ρ := by
    intro ρ
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    have : (γ ∘ eC.symm) ∘ eC.symm.symm = γ := by
      funext x
      simp
    rw [this]
    rfl
  refine mem_span_single (fun σ => eR.symm (Sum.inr (Sum.inl σ)))
    (fun σ τ hστ => Sum.inl_injective (Sum.inr_injective (eR.symm.injective hστ))) _ fun r hr => ?_
  have hr' : r = eR.symm (eR r) := (eR.symm_apply_apply r).symm
  rw [hr', hN, h, Matrix.fromBlocks_mulVec]
  rcases hρ : eR r with i | (σ | j)
  · simp
  · exact absurd (by rw [← hρ, eR.symm_apply_apply]) (hr σ)
  · simp [Matrix.fromBlocks_mulVec]

variable {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

/-- **Termination**: without injective part, `(X ⊕ K^{b'}, Π⁻¹ W)` is a compression of size `≤ 2 r_Q − r_{Q_Q}`. -/
theorem terminal [Infinite K] (S : Setup Q') (hA : Aq K rq c' b' ∈ Q') (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0)
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0)
    {X : Submodule K (Fin rq → K)} (hX : Inv S X) {s p' : ℕ} {E₁ : Matrix (Fin rq) (Fin s) K}
    {E₂ : Matrix (Fin rq) (Fin p') K} {T₁ : Matrix (Fin s) (Fin rq) K} {T₂ : Matrix (Fin p') (Fin rq) K}
    (hE : E₁ * T₁ + E₂ * T₂ = 1) (hT₁E₁ : T₁ * E₁ = 1) (hT₂E₁ : T₂ * E₁ = 0) (hT₂E₂ : T₂ * E₂ = 1)
    (hV : ∀ v ∈ X, T₂ *ᵥ v = 0) (hp : s + p' = rq)
    {a zr z0 k : ℕ} {ε : Fin k → ℕ} {eR : Fin (p' + c') ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin (p' + c')) (Fin (p' + c')) K}
    {V : Matrix (Fin s) (Fin s) K} {A₁ A₂ : Matrix (Fin a) (Fin 0) K} (hU : IsUnit U.det) (hVd : IsUnit V.det)
    (h₁ : (U * pencil E₁ T₂ S.B₁ * V).reindex eR eC =
      Matrix.fromBlocks A₁ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 0 0))
    (h₂ : (U * pencil E₁ T₂ S.B₂ * V).reindex eR eC =
      Matrix.fromBlocks A₂ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 0 0)) :
    ∃ (Uc : Submodule K (Fin rq ⊕ Fin b' → K)) (Vc : Submodule K (Fin rq ⊕ Fin c' → K)),
      (∀ Y ∈ Q', ∀ u ∈ Uc, Y *ᵥ u ∈ Vc) ∧
      finrank K Vc + 2 * (rq + b' - finrank K Uc) +
        sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' Q') ≤ 2 * rq := by
  set r₁ := Fintype.card (Σ i, Fin (ε i)) with hr₁
  set G := gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂) with hGdef
  -- the generic pencil has rank `≥ r₁`
  have hG := gen_kcf h₁ h₂
  rw [← hGdef] at hG
  have hrankG : r₁ ≤ G.rank := by
    obtain ⟨H, hH⟩ := exists_rightInv_blockL (K := K) ε
    have h1 : r₁ ≤ (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))).rank := by
      have := Matrix.rank_mul_le_left
        (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))) H
      rw [hH, Matrix.rank_one] at this
      exact this
    have h2 : (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))) =
        ((U.map (cst K) * G * V.map (cst K)).reindex eR eC).submatrix
          (fun σ : (Σ i, Fin (ε i)) => Sum.inr (Sum.inl σ)) (fun τ : (Σ i, Fin (ε i + 1)) => Sum.inr (Sum.inl τ)) := by
      rw [hG]
      rfl
    have h3 := Matrix.rank_submatrix_le ((U.map (cst K) * G * V.map (cst K)).reindex eR eC)
      (fun σ : (Σ i, Fin (ε i)) => (Sum.inr (Sum.inl σ) : Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)))
      (fun τ : (Σ i, Fin (ε i + 1)) => (Sum.inr (Sum.inl τ) : Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)))
    rw [← h2, Matrix.rank_reindex, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_map hVd),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map hU)] at h3
    omega
  -- `T₂ Q_Q = 0` and `Q_Q = E₁ T₁ Q_Q` generically
  have hT₂QQ : T₂.map (cst K) * QQg S = 0 := by
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (bcSp_coords hE hV (hX 0 (Pi.single j 1))).1 i
    simp only [pow_zero, Matrix.one_mul, Matrix.mulVec_single_one, Pi.zero_apply] at h1
    exact h1
  have hQQcol : E₁.map (cst K) * (T₁.map (cst K) * QQg S) = QQg S := by
    have hE' : E₁.map (cst K) * T₁.map (cst K) + E₂.map (cst K) * T₂.map (cst K) = 1 := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), hE,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have h := congrArg (· * QQg S) hE'
    simp only [Matrix.add_mul, Matrix.mul_assoc, hT₂QQ, Matrix.mul_zero, add_zero, Matrix.one_mul] at h
    exact h
  -- `r_{Q_Q} ≤ dim ker M_X`
  have hbdd : BddAbove ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) ''
      (Q' : Set _)) :=
    ⟨b', by rintro _ ⟨Y, -, rfl⟩; simpa using Y.toBlocks₁₂.rank_le_card_width⟩
  obtain ⟨Y₃, hY₃, hY₃r⟩ := Nat.sSup_mem
    (s := (fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' (Q' : Set _))
    ⟨_, _, hA, rfl⟩ hbdd
  have hrQQ : sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' (Q' : Set _)) ≤
      (QQg S).rank := by
    rw [← hY₃r]
    obtain ⟨t, x, y, rfl⟩ := S.hspan Y₃ hY₃
    have e : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂ = x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂ := by
      ext i j
      simp [Matrix.toBlocks₁₂, Aq]
    show (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂.rank ≤ _
    rw [e]
    have := rank_eval_le ![x, y] S.B₁.toBlocks₁₂ S.B₂.toBlocks₁₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact this
  have hker : (T₁.map (cst K) * QQg S).rank ≤ finrank (GF K) (LinearMap.ker G.mulVecLin) := by
    apply Submodule.finrank_mono
    rintro _ ⟨w, rfl⟩
    show G *ᵥ ((T₁.map (cst K) * QQg S) *ᵥ w) = 0
    rw [← Matrix.mulVec_mulVec]
    have := pencil_kills_krylov S hHI hX hE hV 0 w
    simpa using this
  have hQQr : (QQg S).rank ≤ (T₁.map (cst K) * QQg S).rank := by
    calc (QQg S).rank = (E₁.map (cst K) * (T₁.map (cst K) * QQg S)).rank := by rw [hQQcol]
      _ ≤ _ := Matrix.rank_mul_le_right _ _
  have hnull := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [Module.finrank_fin_fun] at hnull
  have eG : G.rank = finrank (GF K) (LinearMap.range G.mulVecLin) := rfl
  -- `T₂ Q_i = 0` and `S_i = 0`
  have hT₂Q : T₂ * S.B₁.toBlocks₁₂ = 0 ∧ T₂ * S.B₂.toBlocks₁₂ = 0 := by
    apply gen_eq_zero
    rw [gen_mul_left]
    exact hT₂QQ
  -- the compression
  let Jx : Matrix (Fin rq ⊕ Fin b') (Fin s ⊕ Fin b') K := Matrix.fromBlocks E₁ 0 0 1
  let Px : Matrix (Fin p' ⊕ Fin c') (Fin rq ⊕ Fin c') K := Matrix.fromBlocks T₂ 0 0 1
  let SL : Submodule K (Fin (p' + c') → K) := Submodule.span K
    (Set.range fun σ : (Σ i, Fin (ε i)) => Pi.single (eR.symm (Sum.inr (Sum.inl σ))) (1 : K))
  let W : Submodule K (Fin p' ⊕ Fin c' → K) :=
    (SL.comap U.mulVecLin).comap (LinearMap.funLeft K K finSumFinEquiv.symm)
  have hblk : ∀ B ∈ Q', T₂ * B.toBlocks₁₂ = 0 → Px * B * Jx =
      Matrix.fromBlocks (T₂ * B.toBlocks₁₁ * E₁) 0 (B.toBlocks₂₁ * E₁) 0 := by
    intro B hB hTB
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
    simp only [Px, Jx, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, hTB, hS B hB]
  have hform : ∀ {A' : Matrix (Fin a) (Fin 0) K} {BD : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K}
      (B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K),
      (U * pencil E₁ T₂ B * V).reindex eR eC = Matrix.fromBlocks A' 0 0 (Matrix.fromBlocks BD 0 0 0) →
      ∀ z, Matrix.fromRows (T₂ * B.toBlocks₁₁ * E₁) (B.toBlocks₂₁ * E₁) *ᵥ z ∈ W := by
    intro A' BD B hB z
    show U *ᵥ ((Matrix.fromRows (T₂ * B.toBlocks₁₁ * E₁) (B.toBlocks₂₁ * E₁) *ᵥ z) ∘ finSumFinEquiv.symm) ∈ SL
    rw [← submatrix_id_mulVec]
    exact mem_SL hVd hB z
  refine ⟨LinearMap.range Jx.mulVecLin, W.comap Px.mulVecLin, ?_, ?_⟩
  · intro Y hY u hu
    obtain ⟨z, rfl⟩ := hu
    obtain ⟨t, x, y, rfl⟩ := S.hspan Y hY
    show Px *ᵥ ((t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) *ᵥ (Jx *ᵥ z)) ∈ W
    have hA0 : Px * Aq K rq c' b' * Jx = 0 := by
      simp only [Px, Jx, Aq, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        Matrix.mul_one, hT₂E₁, Matrix.fromBlocks_zero]
    have hBi : ∀ B ∈ Q', T₂ * B.toBlocks₁₂ = 0 → ∀ z' : Fin s ⊕ Fin b' → K,
        (Px * B * Jx) *ᵥ z' = Matrix.fromRows (T₂ * B.toBlocks₁₁ * E₁) (B.toBlocks₂₁ * E₁) *ᵥ (z' ∘ Sum.inl) := by
      intro B hB hTB z'
      rw [hblk B hB hTB, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
      funext i
      rcases i with i | i <;> simp
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, hA0, smul_zero, zero_add, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hBi _ S.hB₁ hT₂Q.1, hBi _ S.hB₂ hT₂Q.2]
    exact W.add_mem (W.smul_mem _ (hform S.B₁ h₁ _)) (W.smul_mem _ (hform S.B₂ h₂ _))
  · -- sizes
    have hUc : s + b' ≤ finrank K (LinearMap.range Jx.mulVecLin) := by
      have e : Matrix.fromBlocks T₁ 0 0 (1 : Matrix (Fin b') (Fin b') K) * Jx = 1 := by
        simp only [Jx, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          Matrix.mul_one, hT₁E₁, Matrix.fromBlocks_one]
      have e1 := Matrix.rank_mul_le_right (Matrix.fromBlocks T₁ 0 0 (1 : Matrix (Fin b') (Fin b') K)) Jx
      rw [e, Matrix.rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at e1
      exact e1
    have hW : finrank K W ≤ r₁ := by
      change finrank K ((SL.comap U.mulVecLin).comap (LinearMap.funLeft K K finSumFinEquiv.symm)) ≤ r₁
      have k1 := finrank_comap_le_of_injective (LinearMap.funLeft K K finSumFinEquiv.symm)
        (LinearMap.funLeft_injective_of_surjective _ _ _ finSumFinEquiv.symm.surjective) (SL.comap U.mulVecLin)
      have k2 := finrank_comap_le_of_injective U.mulVecLin (mulVecLin_injective hU) SL
      have k3 : finrank K SL ≤ r₁ := finrank_range_le_card (R := K)
        (fun σ : (Σ i, Fin (ε i)) => (Pi.single (eR.symm (Sum.inr (Sum.inl σ))) (1 : K) : Fin (p' + c') → K))
      omega
    have hPx : finrank K (LinearMap.ker Px.mulVecLin) ≤ s := by
      have e : Px * Matrix.fromBlocks E₂ 0 0 (1 : Matrix (Fin c') (Fin c') K) = 1 := by
        simp only [Px, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          Matrix.mul_one, hT₂E₂, Matrix.fromBlocks_one]
      have e1 := Matrix.rank_mul_le_left Px (Matrix.fromBlocks E₂ 0 0 (1 : Matrix (Fin c') (Fin c') K))
      rw [e, Matrix.rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at e1
      have k := LinearMap.finrank_range_add_finrank_ker Px.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at k
      have e2 : Px.rank = finrank K (LinearMap.range Px.mulVecLin) := rfl
      omega
    have hVc : finrank K (W.comap Px.mulVecLin) ≤ finrank K W + s := by
      have k1 := Residual.finrank_comap_le Px.mulVecLin W
      have k2 := Submodule.finrank_mono (inf_le_left : W ⊓ LinearMap.range Px.mulVecLin ≤ W)
      omega
    omega

end Krylov
end KDV
