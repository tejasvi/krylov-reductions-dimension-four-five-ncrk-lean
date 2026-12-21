import KDV.L23MB
import KDV.Spec3

/-!
# Lemma 2.2(3): `2N ≤ 3 r_R − k_t` and `N ≤ k_t + r − p_Q*`; the block `R_{1,top}`

With row coordinates `W` (`X(B) := W R(B) S⁻¹ = (R_{1,top} R_{2,top}; 0 R_{2,bot})` on `L`, `RX_eq`):

* `W_R1NF_eq`: `W R₁(B) = (R_{1,top}(B); 0)`; hence `rank R₁ ≤ rank R_{1,top}` and `k_t = d^col(R₁) ≤ d^col(R_{1,top})`.
* `ncrkR_le`: `ncrk(R) ≤ k_t + ncrk(R_{2,bot})`: a compression of `R_{2,bot}` gives one of the rows `(0 R_{2,bot})` of
  `X`, and covering the `k_t` top rows gives one of `X`, hence of `R = W⁻¹ X S`.
* `crk_R2bot_add`: `k_t + crk(R_{2,bot}) ≤ r_R` (`rank X ≥ rank R_{1,top} + rank R_{2,bot}` at a common generic point
  of `R₁` and `R_{2,bot}`).
* `res_N`: with `N ≤ ncrk(R)` (Lemma 3.1(2) of [Tom26c]), `2 ncrk(R_{2,bot}) ≤ 3 crk(R_{2,bot})` ([Tom26c,
  Theorem 1.4(2)], `dim R_{2,bot} ≤ 3`) and `ncrk(R_{2,bot}) ≤ r − p_Q*`: `2N ≤ 3 r_R − k_t`, `N ≤ k_t + r − p_Q*`.
-/

namespace KDV
namespace L23M

open Matrix Module MLNC NF SyzGen

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- Zero columns on the left do not increase compressions. -/
theorem hasComp_fromCols_zero_left {m n n₁ : Type} [Fintype m] [Fintype n] [Fintype n₁] (S : Set (Matrix m n K))
    {k : ℕ} (h : Popcount.HasComp S k) :
    Popcount.HasComp ((fun X => Matrix.fromCols (0 : Matrix m n₁ K) X) '' S) k := by
  obtain ⟨U, V, hUV, hk⟩ := h
  let π : (n₁ ⊕ n → K) →ₗ[K] (n → K) := LinearMap.funLeft K K Sum.inr
  refine ⟨U.comap π, V, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩ u hu
    have e : Matrix.fromCols (0 : Matrix m n₁ K) X *ᵥ u = X *ᵥ π u := by
      rw [Matrix.fromCols_mulVec, Matrix.zero_mulVec, zero_add]
      rfl
    rw [e]
    exact hUV X hX _ hu
  · have hsurj : LinearMap.range π = ⊤ :=
      LinearMap.range_eq_top.mpr fun g => ⟨Sum.elim (0 : n₁ → K) g, rfl⟩
    have hmap : (U.comap π).map π = U := Submodule.map_comap_eq_of_surjective (LinearMap.range_eq_top.mp hsurj) U
    have h1 := Residual.finrank_map_add_inf_ker_le π (U.comap π)
    have hker : (U.comap π ⊓ LinearMap.ker π : Submodule K _) = LinearMap.ker π :=
      inf_eq_right.mpr fun x hx => by
        show π x ∈ U
        rw [LinearMap.mem_ker.mp hx]
        exact U.zero_mem
    rw [hmap, hker, finrank_ker_funLeft_inr] at h1
    rw [Fintype.card_sum]
    have := Submodule.finrank_le U
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega

/-- The set of the matrices `W R(B) S⁻¹` (reindexed), `B ∈ L`. -/
def XS (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K) :
    Set (Matrix (Fin kt ⊕ Fin c'') ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K) :=
  (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => (W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR) ''
    (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))

section Row

variable (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)

/-- `B ↦ R_{2,bot}(B)`. -/
noncomputable def R2bL : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin c'') (Fin F.p') K :=
  tb₂₂L ∘ₗ reindexL eW F.eR ∘ₗ sandL W F.S⁻¹ ∘ₗ tb₂₁L

theorem R2bL_apply (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : R2bL F eW W B = R2botNF F eW W B := rfl

theorem R2bL_A : R2bL F eW W (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [R2bL_apply, R2botNF, Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_zero, Matrix.zero_mul]
  rfl

variable {F eW W}

theorem RX_eq (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    Matrix.fromBlocks (R1topNF F eW W B) ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₂ 0
      (R2botNF F eW W B) = (W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR := by
  rw [← hW0 B hB]
  exact Matrix.fromBlocks_toBlocks _

theorem W_R1NF_eq (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    (W * R1NF F B).reindex eW (Equiv.refl _) =
      Matrix.fromRows (R1topNF F eW W B) (0 : Matrix (Fin c'') (XI F.ε F.z0 ⊕ YI F.ε) K) := by
  have key : ∀ x j, (W * R1NF F B) x j = (W * B.toBlocks₂₁ * F.S⁻¹) x (F.eR.symm (Sum.inl j)) := by
    intro x j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, R1NF, Matrix.toCols₁, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply]
  ext (i | i) j
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, key]
    rfl
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, key]
    exact congrFun (congrFun (hW0 B hB) i) j

theorem rank_R1NF_le (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hW : IsUnit W.det) {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    (R1NF F B).rank ≤ (R1topNF F eW W B).rank := by
  have e1 : (R1NF F B).rank = (W * R1NF F B).rank := (Matrix.rank_mul_eq_right_of_isUnit_det W _ hW).symm
  have e2 : (W * R1NF F B).rank = ((W * R1NF F B).reindex eW (Equiv.refl _)).rank := (Matrix.rank_reindex _ _ _).symm
  rw [e1, e2, W_R1NF_eq hW0 hB]
  have e3 : Matrix.fromRows (R1topNF F eW W B) (0 : Matrix (Fin c'') (XI F.ε F.z0 ⊕ YI F.ε) K) =
      Matrix.fromRows (1 : Matrix (Fin kt) (Fin kt) K) (0 : Matrix (Fin c'') (Fin kt) K) * R1topNF F eW W B := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [e3]
  exact Matrix.rank_mul_le_right _ _

/-- `k_t = d^col(R₁) ≤ d^col(R_{1,top})`. -/
theorem dcol_R1top_ge (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hW : IsUnit W.det) (hkt : dcolL L (R1NF F) = kt) : kt ≤ dcolL L (R1topNF F eW W) := by
  have e : dcolL L (R1NF F) =
      dcolL L (fun B => W⁻¹ * (W * R1NF F B) * (1 : Matrix (XI F.ε F.z0 ⊕ YI F.ε) (XI F.ε F.z0 ⊕ YI F.ε) K)) := by
    refine dcolL_congr fun B _ => ?_
    rw [Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hW]
  have h1 := dcolL_mul_le (L := L) W⁻¹ (1 : Matrix (XI F.ε F.z0 ⊕ YI F.ε) (XI F.ε F.z0 ⊕ YI F.ε) K)
    (fun B => W * R1NF F B)
  have h2 := dcolL_le_reindex (L := L) eW (Equiv.refl (XI F.ε F.z0 ⊕ YI F.ε)) (fun B => W * R1NF F B)
  have h3 : dcolL L (fun B => (W * R1NF F B).reindex eW (Equiv.refl _)) = dcolL L (fun B =>
      Matrix.fromRows (R1topNF F eW W B) (0 : Matrix (Fin c'') (XI F.ε F.z0 ⊕ YI F.ε) K)) :=
    dcolL_congr fun B hB => W_R1NF_eq hW0 hB
  have h4 := dcolL_fromRows_zero_le (L := L) (m₂ := Fin c'') (R1topNF F eW W)
  omega

/-- `ncrk(R) ≤ k_t + ncrk(R_{2,bot})`. -/
theorem ncrkR_le (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) :
    ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)) ≤
      kt + ncrkOver K ((R2bL F eW W : _ → Matrix (Fin c'') (Fin F.p') K) '' (L : Set _)) := by
  apply Popcount.ncrk_le_of_hasComp
  set k := ncrkOver K ((R2bL F eW W : _ → Matrix (Fin c'') (Fin F.p') K) '' (L : Set _))
  have h1 := hasComp_fromCols_zero_left (n₁ := XI F.ε F.z0 ⊕ YI F.ε) _ (Popcount.hasComp_ncrk
    ((R2bL F eW W : _ → Matrix (Fin c'') (Fin F.p') K) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))))
  have hset : (fun X : Matrix (Fin kt ⊕ Fin c'') ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K => X.toRows₂) ''
      (XS F eW W) =
      (fun X => Matrix.fromCols (0 : Matrix (Fin c'') (XI F.ε F.z0 ⊕ YI F.ε) K) X) ''
        ((R2bL F eW W : _ → Matrix (Fin c'') (Fin F.p') K) '' (L : Set _)) := by
    unfold XS
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun B hB => ?_
    ext i (j | j)
    · exact congrFun (congrFun (hW0 B hB) i) j
    · rfl
  have h1' : Popcount.HasComp ((fun X : Matrix (Fin kt ⊕ Fin c'') ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K =>
      X.toRows₂) '' (XS F eW W)) k := by
    rw [hset]
    exact h1
  have h2 := hasComp_of_toRows₂ (XS F eW W) h1'
  rw [Fintype.card_fin] at h2
  have h3 : Popcount.HasComp ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => W * B.toBlocks₂₁ * F.S⁻¹) ''
      (L : Set _)) (kt + k) := by
    refine Residual.hasComp_of_reindex eW F.eR _ ?_
    rw [Set.image_image]
    exact h2
  refine Popcount.HasComp.of_mul W F.S⁻¹ W⁻¹ F.S (Matrix.nonsing_inv_mul _ hW) (Matrix.nonsing_inv_mul _ F.hS)
    ?_ h3
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨B, hB, rfl⟩

/-- `k_t + crk(R_{2,bot}) ≤ r_R`. -/
theorem crk_R2bot_add [Infinite K] (hW : IsUnit W.det)
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) (hkt : crkL L (R1NF F) = kt) :
    kt + crkL L (R2botNF F eW W) ≤ crkL L (fun B => B.toBlocks₂₁) := by
  obtain ⟨B, hB, e1, e2, -⟩ := exists_generic (L := L) (R1L F) (R2bL F eW W) (R2bL F eW W)
  have e1' : (R1NF F B).rank = kt := by rw [← hkt]; exact e1
  have e2' : (R2botNF F eW W B).rank = crkL L (R2botNF F eW W) := e2
  have hX := rank_fromBlocks_ge (R1topNF F eW W B) ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₂
    (R2botNF F eW W B)
  rw [RX_eq hW0 hB, Matrix.rank_reindex,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ F.hS),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hW] at hX
  have h1 := rank_R1NF_le hW0 hW hB
  have h2 := rank_le_crkL (L := L) (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) hB
  omega

end Row

/-- **`2N ≤ 3 r_R − k_t` and `N ≤ k_t + r − p_Q*`** (Lemma 2.2(3)). -/
theorem res_N [IsAlgClosed K] (h3d : stmt_dim3_ub)
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hkt : crkL L (R1NF F) = kt) :
    2 * ((EightFifths.ncrkB L : ℤ) - r) ≤ 3 * (crkL L (fun B => B.toBlocks₂₁) : ℤ) - kt ∧
      (EightFifths.ncrkB L : ℤ) - r ≤ kt + r - (Fintype.card (XI F.ε F.z0) + Fintype.card (YI F.ε)) := by
  obtain ⟨-, hHI2⟩ := MLNC.lem_higher_id_2 K r c b L hA hrk
  have hNR : EightFifths.ncrkB L ≤ r + ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      B.toBlocks₂₁) '' (L : Set _)) := hHI2.trans (Nat.add_le_add_left (min_le_right _ _) _)
  have hR := ncrkR_le hW hW0
  -- `2 ncrk(R_{2,bot}) ≤ 3 crk(R_{2,bot})`
  have hfin : finrank K (L.map (R2bL F eW W)) ≤ 3 := by
    have h := dimL_le_three (R2bL F eW W) hspan (R2bL_A F eW W)
    unfold NF.dimL at h
    rwa [Submodule.span_image, Submodule.span_eq] at h
  have h3 := h3d K c'' F.p' (L.map (R2bL F eW W)) hfin
  rw [Submodule.map_coe, Set.image_image] at h3
  have hcrk : sSup ((fun B => (R2bL F eW W B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) =
      crkL L (R2botNF F eW W) := rfl
  rw [hcrk] at h3
  have h4 : ncrkOver K ((R2bL F eW W : _ → Matrix (Fin c'') (Fin F.p') K) '' (L : Set _)) ≤ F.p' := by
    have := Popcount.ncrk_le_of_hasComp _ (Popcount.hasComp_cols
      ((R2bL F eW W : _ → Matrix (Fin c'') (Fin F.p') K) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))))
    rwa [Fintype.card_fin] at this
  have h5 := crk_R2bot_add hW hW0 hkt
  have hp : Fintype.card (XI F.ε F.z0) + Fintype.card (YI F.ε) + F.p' = r := by
    have := Fintype.card_congr F.eR
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at this
    omega
  constructor <;> omega

end L23M
end KDV
