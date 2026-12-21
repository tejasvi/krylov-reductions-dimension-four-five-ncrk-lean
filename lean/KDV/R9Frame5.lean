import KDV.R9Frame4

/-!
# Auxiliary facts for the frame at `r = 9`

* `H₂_mem`: for coordinates `D` of `(U, V)`, `H₂ u = 0` on `U` (`U = im G₁`);
* `finrank_sup_span`: `dim (U ⊔ K z) = dim U + 1` for `z ∉ U`;
* `hasComp_rows_in`: a set of matrices whose transposes map into `im F` (`F` with a left inverse, `ι` columns)
  has a compression of size `|ι|`;
* `col_of_N2`: with the dual bases `(N₂ | N₃)`, `(Z; F_{r,2}ᵀ)`, `Xᵀ N₂ = 0` gives `X = F_{r,2} N₃ᵀ X`;
* `T₂C_R_Fr`: `T_{2,C} R(B) F_r = 0` (`R V ⊆ C`);
* `finrank_Csp_le_one`: if `Wr R(B) F_r` is supported on one row for every `B ∈ L`, then `dim C ≤ 1`.
-/

namespace KDV
namespace R9
namespace FrameC

open Matrix Module MLNC

variable {K : Type} [Field K]

theorem H₂_mem {r b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)} (D : Residual.Coords r b U V)
    {u : Fin b → K} (hu : u ∈ U) : D.H₂ *ᵥ u = 0 := by
  have hinj : Function.Injective D.G₁.mulVecLin := fun a a' h => by
    have e := congrArg (D.H₁ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, D.hH₁G₁] using e
  have hle : LinearMap.range D.G₁.mulVecLin ≤ U := by
    rintro _ ⟨α, rfl⟩
    exact D.hU α
  have heq : LinearMap.range D.G₁.mulVecLin = U := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  rw [← heq] at hu
  obtain ⟨α, rfl⟩ := hu
  show D.H₂ *ᵥ (D.G₁ *ᵥ α) = 0
  rw [Matrix.mulVec_mulVec, D.hH₂G₁, Matrix.zero_mulVec]

theorem finrank_sup_span {n : ℕ} (U : Submodule K (Fin n → K)) {z : Fin n → K} (hz : z ∉ U) :
    finrank K (U ⊔ K ∙ z : Submodule K (Fin n → K)) = finrank K U + 1 := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ U.zero_mem)
  have hinf : U ⊓ K ∙ z = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvU, hvz⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hvz
    by_cases ha : a = 0
    · simp [ha]
    · exact absurd (by simpa [ha] using U.smul_mem a⁻¹ hvU) hz
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ z)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hz0] at h
  exact h

/-- **A compression of size `|ι|`** when all row combinations lie in `im F`. -/
theorem hasComp_rows_in {m n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : Set (Matrix (Fin m) (Fin n) K))
    (F : Matrix (Fin n) ι K) (Fl : Matrix ι (Fin n) K) (hFl : Fl * F = 1)
    (h : ∀ M ∈ S, ∀ u : Fin m → K, Mᵀ *ᵥ u ∈ LinearMap.range F.mulVecLin) :
    Popcount.HasComp S (Fintype.card ι) := by
  refine ⟨LinearMap.ker Fᵀ.mulVecLin, ⊥, fun M hM u hu => ?_, ?_⟩
  · have hMF : Mᵀ = F * (Fl * Mᵀ) := by
      refine Matrix.ext fun i j => ?_
      obtain ⟨α, hα⟩ := h M hM (Pi.single j 1)
      have e1 : Mᵀ *ᵥ Pi.single j 1 = F *ᵥ α := hα.symm
      have e2 : (F * (Fl * Mᵀ)) *ᵥ Pi.single j 1 = F *ᵥ α := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1,
          show Fl *ᵥ (F *ᵥ α) = α by rw [Matrix.mulVec_mulVec, hFl, Matrix.one_mulVec]]
      have e3 := congrFun (e1.trans e2.symm) i
      rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e3
      exact e3
    have hM : M = (Fl * Mᵀ)ᵀ * Fᵀ := by
      rw [← Matrix.transpose_mul, ← hMF, Matrix.transpose_transpose]
    rw [Submodule.mem_bot, hM, ← Matrix.mulVec_mulVec]
    have hu' : Fᵀ *ᵥ u = 0 := hu
    rw [hu', Matrix.mulVec_zero]
  · rw [finrank_bot, zero_add, Fintype.card_fin]
    have h1 := LinearMap.finrank_range_add_finrank_ker Fᵀ.mulVecLin
    have h2 : finrank K (LinearMap.range Fᵀ.mulVecLin) ≤ Fintype.card ι := by
      have := Submodule.finrank_le (LinearMap.range Fᵀ.mulVecLin)
      rwa [Module.finrank_fintype_fun_eq_card] at this
    rw [Module.finrank_fin_fun] at h1
    omega

/-- `Xᵀ N₂ = 0` gives `X = F_{r,2} (N₃ᵀ X)`. -/
theorem col_of_N2 {p k : ℕ} {Z : Matrix (Fin 3) (Fin p) K} {N2 : Matrix (Fin p) (Fin 3) K}
    {N3 : Matrix (Fin p) S3 K} {Fr₂ : Matrix (Fin p) S3 K} (hN : N2 * Z + N3 * Fr₂ᵀ = 1)
    (X : Matrix (Fin p) (Fin k) K) (hX : Xᵀ * N2 = 0) : X = Fr₂ * (N3ᵀ * X) := by
  have h1 : Xᵀ = Xᵀ * N2 * Z + Xᵀ * N3 * Fr₂ᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hN, Matrix.mul_one]
  rw [hX, Matrix.zero_mul, zero_add] at h1
  calc X = (Xᵀ)ᵀ := (Matrix.transpose_transpose X).symm
    _ = Fr₂ * (N3ᵀ * X) := by
      rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- **`R V ⊆ C`**: `T_{2,C} R(B) F_r = 0`. -/
theorem T₂C_R_Fr {c b : ℕ} {L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)}
    {V : Submodule K (Fin 9 → K)} (DC : Stage1.AdaptedC (Stage1.Csp L V)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (Fr : Matrix (Fin 9) ι K) (hFrV : LinearMap.range Fr.mulVecLin = V) {B : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K}
    (hB : B ∈ L) : DC.T₂ * B.toBlocks₂₁ * Fr = 0 := by
  refine Matrix.ext fun i j => ?_
  have hv : B.toBlocks₂₁ *ᵥ (Fr *ᵥ Pi.single j 1) ∈ Stage1.Csp L V := by
    apply Stage1.map_le_Csp hB
    refine Submodule.mem_map_of_mem ?_
    rw [← hFrV]
    exact ⟨_, rfl⟩
  have e := congrFun (DC.hC _ hv) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at e
  exact e

/-- **`dim C ≤ 1`** when `Wr R(B) F_r` is supported on the row `eW⁻¹ (inl 0)` for every `B ∈ L`. -/
theorem finrank_Csp_le_one {c b γ' : ℕ} {L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)}
    {V : Submodule K (Fin 9 → K)} {ι : Type} [Fintype ι] [DecidableEq ι] (Fr : Matrix (Fin 9) ι K)
    (hFrV : LinearMap.range Fr.mulVecLin = V) (Wr : Matrix (Fin c) (Fin c) K) (hWr : IsUnit Wr.det)
    (eW : Fin c ≃ Fin 1 ⊕ Fin γ')
    (h : ∀ B ∈ L, ∀ k : Fin γ', ∀ j, (Wr * B.toBlocks₂₁ * Fr) (eW.symm (Sum.inr k)) j = 0) :
    finrank K (Stage1.Csp L V) ≤ 1 := by
  set z : Fin c → K := Wr⁻¹ *ᵥ Pi.single (eW.symm (Sum.inl 0)) 1 with hz
  have hle : Stage1.Csp L V ≤ K ∙ z := by
    rw [Stage1.Csp, Submodule.span_le]
    intro v hv
    simp only [Set.mem_iUnion] at hv
    obtain ⟨B, hB, w, hw, rfl⟩ := hv
    rw [← hFrV] at hw
    obtain ⟨α, rfl⟩ := hw
    have hsupp : Wr *ᵥ (B.toBlocks₂₁ *ᵥ (Fr *ᵥ α)) =
        ((Wr * B.toBlocks₂₁ * Fr) *ᵥ α) (eW.symm (Sum.inl 0)) • Pi.single (eW.symm (Sum.inl 0)) 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      funext i
      rcases hi : eW i with i' | k
      · have hi0 : i = eW.symm (Sum.inl 0) := by
          rw [Fin.fin_one_eq_zero i'] at hi
          rw [← hi, Equiv.symm_apply_apply]
        subst hi0
        simp
      · have hik : i = eW.symm (Sum.inr k) := by rw [← hi, Equiv.symm_apply_apply]
        have hne : i ≠ eW.symm (Sum.inl 0) := by
          rw [hik]
          intro e
          exact Sum.inr_ne_inl (eW.symm.injective e)
        rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hik, h B hB k j, zero_mul]
    have hv : B.toBlocks₂₁ *ᵥ (Fr *ᵥ α) = ((Wr * B.toBlocks₂₁ * Fr) *ᵥ α) (eW.symm (Sum.inl 0)) • z := by
      have e := congrArg (fun w => Wr⁻¹ *ᵥ w) hsupp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hWr, Matrix.one_mulVec, Matrix.mulVec_smul] at e
      rw [hz]
      exact e
    show B.toBlocks₂₁.mulVecLin (Fr.mulVecLin α) ∈ K ∙ z
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hv]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
  calc finrank K (Stage1.Csp L V) ≤ finrank K (K ∙ z) := Submodule.finrank_mono hle
    _ ≤ 1 := (finrank_span_le_card ({z} : Set (Fin c → K))).trans (by simp)

end FrameC
end R9
end KDV
