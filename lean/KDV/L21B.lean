import KDV.SpecL21
import KDV.Residual

/-!
# Lemma 2.1: adapted coordinates from an admissible basis change

Given `S` (invertible, `r × r`) with the rows of `S Q T` split by `eR : Fin r ≃ Fin p ⊕ Fin p'`, and `T` (invertible,
`b × b`) with its columns split by `eC : Fin b ≃ Fin q ⊕ Fin q'`, put `Sr = S` (rows split), `Si = S⁻¹` (columns split),
`Tc = T` (columns split) and `Ti = T⁻¹` (rows split). The subspaces are `V = ker (Sr)₂` (`dim V = p`) and
`U = im (Tc)₂` (`dim U = q'`).

* `mkCoords` builds `Residual.Coords r b U V` with:
  - `E₁ = (Si)₁`, `E₂ = (Si)₂`, `T₁ = (Sr)₁`, `T₂ = (Sr)₂`;
  - `G₁ = (Tc)₂`, `G₂ = (Tc)₁`, `H₁ = (Ti)₂`, `H₂ = (Ti)₁`;
  - `E₁`, `T₁`, `G₁`, `H₁` are reindexed along `Fin p ≃ Fin (dim V)` and `Fin q' ≃ Fin (dim U)`.

  The identities come from `Si Sr = 1`, `Sr Si = 1`, `Ti Tc = 1` and `Tc Ti = 1` in block form.
* `hQ_mk`: if the `(2, 2)` block of `S Q(B) T` vanishes on `L`, then `Q(B) U ⊆ V`.
* `resL21_eq`: if `S(B) = 0`, the residual submatrix `resL21 S T eR eC B` is `resM D B` with its columns reindexed
  along `Fin (dim V) ≃ Fin p`.
-/

namespace KDV
namespace L21

open Matrix Module MLNC Residual

variable {K : Type} [Field K]

theorem rmul {l m n l' m' n' : Type} [Fintype m] [Fintype m'] (e₁ : l ≃ l') (e₂ : m ≃ m') (e₃ : n ≃ n')
    (M : Matrix l m K) (N : Matrix m n K) : M.reindex e₁ e₂ * N.reindex e₂ e₃ = (M * N).reindex e₁ e₃ := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem rmul_refl {l m n m' : Type} [Fintype m] [Fintype m'] (e₂ : m ≃ m') (M : Matrix l m K)
    (N : Matrix m n K) : M.reindex (Equiv.refl l) e₂ * N.reindex e₂ (Equiv.refl n) = M * N := by
  rw [rmul, Matrix.reindex_refl_refl]

theorem rmul_left {l m n l' : Type} [Fintype m] (e₁ : l ≃ l') (M : Matrix l m K) (N : Matrix m n K) :
    M.reindex e₁ (Equiv.refl m) * N = (M * N).reindex e₁ (Equiv.refl n) := by
  conv_lhs => rw [← Matrix.reindex_refl_refl N]
  rw [rmul]

theorem rmul_right {l m n n' : Type} [Fintype m] (e₃ : n ≃ n') (M : Matrix l m K) (N : Matrix m n K) :
    M * N.reindex (Equiv.refl m) e₃ = (M * N).reindex (Equiv.refl l) e₃ := by
  conv_lhs => rw [← Matrix.reindex_refl_refl M]
  rw [rmul]

theorem reindex_one_eq {m m' : Type} [DecidableEq m] [DecidableEq m'] (e : m ≃ m') :
    (1 : Matrix m m K).reindex e e = 1 := by
  rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem card_eq_sum {n n₁ n₂ : ℕ} (e : Fin n ≃ Fin n₁ ⊕ Fin n₂) : n = n₁ + n₂ := by
  have h := Fintype.card_congr e
  simpa using h

section Build

variable {r b p p' q q' : ℕ} (eR : Fin r ≃ Fin p ⊕ Fin p') (eC : Fin b ≃ Fin q ⊕ Fin q')
  (S : Matrix (Fin r) (Fin r) K) (T : Matrix (Fin b) (Fin b) K)

/-- `S` with its rows split. -/
noncomputable def Sr : Matrix (Fin p ⊕ Fin p') (Fin r) K := S.reindex eR (Equiv.refl _)

/-- `S⁻¹` with its columns split. -/
noncomputable def Si : Matrix (Fin r) (Fin p ⊕ Fin p') K := S⁻¹.reindex (Equiv.refl _) eR

/-- `T` with its columns split. -/
noncomputable def Tc : Matrix (Fin b) (Fin q ⊕ Fin q') K := T.reindex (Equiv.refl _) eC

/-- `T⁻¹` with its rows split. -/
noncomputable def Ti : Matrix (Fin q ⊕ Fin q') (Fin b) K := T⁻¹.reindex eC (Equiv.refl _)

/-- `V = ker (Sr)₂`. -/
noncomputable def V₀ : Submodule K (Fin r → K) := LinearMap.ker (Sr eR S).toRows₂.mulVecLin

/-- `U = im (Tc)₂`. -/
noncomputable def U₀ : Submodule K (Fin b → K) := LinearMap.range (Tc eC T).toCols₂.mulVecLin

variable {S T}

theorem Si_mul_Sr (hS : IsUnit S.det) : Si eR S * Sr eR S = 1 := by
  rw [Si, Sr, rmul, Matrix.nonsing_inv_mul _ hS, Matrix.reindex_refl_refl]

theorem Sr_mul_Si (hS : IsUnit S.det) : Sr eR S * Si eR S = 1 := by
  rw [Si, Sr, rmul, Matrix.mul_nonsing_inv _ hS, reindex_one_eq]

theorem Ti_mul_Tc (hT : IsUnit T.det) : Ti eC T * Tc eC T = 1 := by
  rw [Ti, Tc, rmul, Matrix.nonsing_inv_mul _ hT, reindex_one_eq]

theorem Tc_mul_Ti (hT : IsUnit T.det) : Tc eC T * Ti eC T = 1 := by
  rw [Ti, Tc, rmul, Matrix.mul_nonsing_inv _ hT, Matrix.reindex_refl_refl]

theorem S_blocks (hS : IsUnit S.det) :
    (Sr eR S).toRows₁ * (Si eR S).toCols₁ = 1 ∧ (Sr eR S).toRows₁ * (Si eR S).toCols₂ = 0 ∧
      (Sr eR S).toRows₂ * (Si eR S).toCols₁ = 0 ∧ (Sr eR S).toRows₂ * (Si eR S).toCols₂ = 1 := by
  have hb : Matrix.fromBlocks ((Sr eR S).toRows₁ * (Si eR S).toCols₁) ((Sr eR S).toRows₁ * (Si eR S).toCols₂)
      ((Sr eR S).toRows₂ * (Si eR S).toCols₁) ((Sr eR S).toRows₂ * (Si eR S).toCols₂) =
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 0 (1 : Matrix (Fin p') (Fin p') K) := by
    rw [← Matrix.fromRows_mul_fromCols, Matrix.fromRows_toRows, Matrix.fromCols_toCols, Sr_mul_Si eR hS,
      Matrix.fromBlocks_one]
  exact Matrix.fromBlocks_inj.mp hb

theorem S_sum (hS : IsUnit S.det) :
    (Si eR S).toCols₁ * (Sr eR S).toRows₁ + (Si eR S).toCols₂ * (Sr eR S).toRows₂ = 1 := by
  rw [← Matrix.fromCols_mul_fromRows, Matrix.fromCols_toCols, Matrix.fromRows_toRows, Si_mul_Sr eR hS]

theorem T_blocks (hT : IsUnit T.det) :
    (Ti eC T).toRows₁ * (Tc eC T).toCols₁ = 1 ∧ (Ti eC T).toRows₁ * (Tc eC T).toCols₂ = 0 ∧
      (Ti eC T).toRows₂ * (Tc eC T).toCols₁ = 0 ∧ (Ti eC T).toRows₂ * (Tc eC T).toCols₂ = 1 := by
  have hb : Matrix.fromBlocks ((Ti eC T).toRows₁ * (Tc eC T).toCols₁) ((Ti eC T).toRows₁ * (Tc eC T).toCols₂)
      ((Ti eC T).toRows₂ * (Tc eC T).toCols₁) ((Ti eC T).toRows₂ * (Tc eC T).toCols₂) =
      Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) K) 0 0 (1 : Matrix (Fin q') (Fin q') K) := by
    rw [← Matrix.fromRows_mul_fromCols, Matrix.fromRows_toRows, Matrix.fromCols_toCols, Ti_mul_Tc eC hT,
      Matrix.fromBlocks_one]
  exact Matrix.fromBlocks_inj.mp hb

theorem T_sum (hT : IsUnit T.det) :
    (Tc eC T).toCols₂ * (Ti eC T).toRows₂ + (Tc eC T).toCols₁ * (Ti eC T).toRows₁ = 1 := by
  rw [add_comm, ← Matrix.fromCols_mul_fromRows, Matrix.fromCols_toCols, Matrix.fromRows_toRows, Tc_mul_Ti eC hT]


theorem finrank_V₀ (hS : IsUnit S.det) : finrank K (V₀ eR S) = p := by
  have h22 := (S_blocks eR hS).2.2.2
  have hsurj : LinearMap.range (Sr eR S).toRows₂.mulVecLin = ⊤ := by
    refine eq_top_iff.mpr fun w _ => ⟨(Si eR S).toCols₂ *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h22, Matrix.one_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Sr eR S).toRows₂.mulVecLin
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_fin] at hrn
  have hr := card_eq_sum eR
  unfold V₀
  omega

theorem finrank_U₀ (hT : IsUnit T.det) : finrank K (U₀ eC T) = q' := by
  have h22 := (T_blocks eC hT).2.2.2
  have hinj : Function.Injective (Tc eC T).toCols₂.mulVecLin := by
    intro v w h
    have h' := congrArg (fun u => (Ti eC T).toRows₂ *ᵥ u) h
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h22, Matrix.one_mulVec] using h'
  unfold U₀
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- **Adapted coordinates** from an admissible basis change. -/
noncomputable def mkCoords (hS : IsUnit S.det) (hT : IsUnit T.det) : Coords r b (U₀ eC T) (V₀ eR S) where
  p' := p'
  q := q
  E₁ := (Si eR S).toCols₁.reindex (Equiv.refl _) (finCongr (finrank_V₀ eR hS).symm)
  E₂ := (Si eR S).toCols₂
  T₁ := (Sr eR S).toRows₁.reindex (finCongr (finrank_V₀ eR hS).symm) (Equiv.refl _)
  T₂ := (Sr eR S).toRows₂
  G₁ := (Tc eC T).toCols₂.reindex (Equiv.refl _) (finCongr (finrank_U₀ eC hT).symm)
  G₂ := (Tc eC T).toCols₁
  H₁ := (Ti eC T).toRows₂.reindex (finCongr (finrank_U₀ eC hT).symm) (Equiv.refl _)
  H₂ := (Ti eC T).toRows₁
  hE := by rw [rmul_refl, S_sum eR hS]
  hT₁E₁ := by rw [rmul, (S_blocks eR hS).1, reindex_one_eq]
  hT₁E₂ := by rw [rmul_left, (S_blocks eR hS).2.1]; rfl
  hT₂E₁ := by rw [rmul_right, (S_blocks eR hS).2.2.1]; rfl
  hT₂E₂ := (S_blocks eR hS).2.2.2
  hV := fun v hv => LinearMap.mem_ker.mp hv
  hG := by rw [rmul_refl, T_sum eC hT]
  hH₁G₁ := by rw [rmul, (T_blocks eC hT).2.2.2, reindex_one_eq]
  hH₁G₂ := by rw [rmul_left, (T_blocks eC hT).2.2.1]; rfl
  hH₂G₁ := by rw [rmul_right, (T_blocks eC hT).2.1]; rfl
  hH₂G₂ := (T_blocks eC hT).1
  hU := fun α => by
    refine ⟨(1 : Matrix (Fin q') (Fin q') K).reindex (Equiv.refl _) (finCongr (finrank_U₀ eC hT).symm) *ᵥ α, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, rmul_right, Matrix.mul_one]
  hp := by rw [finrank_V₀ eR hS, card_eq_sum eR]
  hq := by rw [finrank_U₀ eC hT, card_eq_sum eC, add_comm]

/-- **The compression**: if the `(2, 2)` block of `S Q T` vanishes, then `Q U ⊆ V`. -/
theorem hQ_mk {Q : Matrix (Fin r) (Fin b) K} (h22 : ((S * Q * T).reindex eR eC).toBlocks₂₂ = 0) :
    ∀ u ∈ U₀ eC T, Q *ᵥ u ∈ V₀ eR S := by
  rintro _ ⟨α, rfl⟩
  have e : (Sr eR S).toRows₂ * Q * (Tc eC T).toCols₂ = ((S * Q * T).reindex eR eC).toBlocks₂₂ := by
    ext i j
    rfl
  show (Sr eR S).toRows₂.mulVecLin (Q *ᵥ ((Tc eC T).toCols₂ *ᵥ α)) = 0
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, h22, Matrix.zero_mulVec]

/-- **The residual submatrix in adapted coordinates**: `resL21 S T eR eC B = resM D B`, columns reindexed. -/
theorem resL21_eq (hS : IsUnit S.det) (hT : IsUnit T.det) {c : ℕ} (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)
    (hB : B.toBlocks₂₂ = 0) :
    resL21 S T eR eC B = (resM (mkCoords eR eC hS hT) B).reindex (Equiv.refl _)
      (Equiv.sumCongr (finCongr (finrank_V₀ eR hS)) (Equiv.refl _)) := by
  rw [resM_eq, hB, Matrix.zero_mul]
  ext (i | i) (j | j) <;> rfl

end Build

end L21
end KDV
