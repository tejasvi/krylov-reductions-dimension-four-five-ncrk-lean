import KDV.Spec3
import MLNC.Popcount

/-!
# [Tom26c, Theorem 1.4(2)], upper bound, from Theorem 1.4(1)

Let `L` have dimension `≤ 3` and maximal rank `r`, attained at `A`. Normal forms `P A Q = diag(I_r, 0)` with
one-sided inverses of `P`, `Q` (`Popcount.normal_form`) give `L₂ = P L Q ∋ diag(I_r, 0)` with ranks `≤ r` and
`ncrk(L) ≤ ncrk(L₂)` (`Popcount.HasComp.of_mul`). By Lemma 3.1(2), `r_Q + r_R ≤ r` and
`ncrk(L₂) ≤ r + min(ncrk Q(L₂), ncrk R(L₂))`. The block maps `B ↦ Q(B)`, `B ↦ R(B)` are linear and kill
`diag(I_r, 0) ≠ 0` (for `r ≥ 1`), so `dim Q(L₂), dim R(L₂) ≤ 2`, and Theorem 1.4(1) (`H_dim2`) gives
`ncrk Q(L₂) = r_Q`, `ncrk R(L₂) = r_R`. Hence `2 ncrk(L) ≤ 2r + 2 min(r_Q, r_R) ≤ 3r`.
-/

namespace KDV
namespace Dim3

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- A linear map killing a nonzero vector of `L` lowers the dimension of `L`. -/
theorem finrank_map_add_one_le {M₁ M₂ : Type} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [FiniteDimensional K M₁] (f : M₁ →ₗ[K] M₂) (L : Submodule K M₁) {x : M₁} (hx : x ∈ L) (hfx : f x = 0)
    (hx0 : x ≠ 0) : finrank K (L.map f) + 1 ≤ finrank K L := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict L)
  rw [LinearMap.range_domRestrict] at h
  have hpos : 0 < finrank K (LinearMap.ker (f.domRestrict L)) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    have hmem : (⟨x, hx⟩ : L) ∈ LinearMap.ker (f.domRestrict L) := by
      rw [LinearMap.mem_ker]
      exact hfx
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx0 (congrArg Subtype.val hmem)
  omega

/-- A block map out of a space containing `diag(I_ρ, 0)` and killing it lands in dimension `≤ dim − 1`. -/
theorem finrank_block_le {ρ c' p q : ℕ} (L₂ : Submodule K (Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K))
    (T : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K →ₗ[K] Matrix (Fin p) (Fin q) K)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L₂) (hTA : T (Matrix.fromBlocks 1 0 0 0) = 0) (hpq : ρ = 0 → p * q = 0)
    {k : ℕ} (hL₂ : finrank K L₂ ≤ k + 1) : finrank K (L₂.map T) ≤ k := by
  rcases Nat.eq_zero_or_pos ρ with h0 | hpos
  · have h1 := Submodule.finrank_le (L₂.map T)
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, Nat.mul_one, hpq h0] at h1
    omega
  · have hne : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K) ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 (Sum.inl ⟨0, hpos⟩)) (Sum.inl ⟨0, hpos⟩)
      simp at this
    have h := finrank_map_add_one_le T L₂ hA hTA hne
    omega

end Dim3

open Dim3 MLNC MLNC.Popcount Matrix Module in
/-- **[Tom26c, Theorem 1.4(2)], upper bound**, from Theorem 1.4(1): `2 ncrk(L) ≤ 3 crk(L)` for `dim L ≤ 3`. -/
theorem dim3_ub_of (h : H_dim2) : stmt_dim3_ub := by
  intro K _ _ c b L hdim
  have hbdd : BddAbove ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) :=
    ⟨b, by rintro _ ⟨X, -, rfl⟩; simpa using X.rank_le_card_width⟩
  obtain ⟨A, hA, hAr⟩ := Nat.sSup_mem
    (s := (fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) ⟨0, 0, L.zero_mem, Matrix.rank_zero⟩ hbdd
  have hAr' : A.rank = sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) := hAr
  rw [← hAr']
  have hL : ∀ M ∈ L, M.rank ≤ A.rank := fun M hM => by
    rw [hAr']
    exact le_csSup hbdd ⟨M, hM, rfl⟩
  obtain ⟨ρ, c', P, Q, Pl, Qr, hρ, hPl, hQr, hPAQ⟩ := normal_form A
  let Φ : Matrix (Fin c) (Fin b) K →ₗ[K] Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K :=
    { toFun := fun M => P * M * Q
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a M => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let L₂ := L.map Φ
  have hA₂ : Matrix.fromBlocks 1 0 0 0 ∈ L₂ := Submodule.mem_map.mpr ⟨A, hA, hPAQ⟩
  have hrank₂ : ∀ M ∈ L₂, M.rank ≤ ρ := by
    intro M' hM'
    obtain ⟨M, hM, rfl⟩ := Submodule.mem_map.mp hM'
    have h1 : (P * M * Q).rank ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    have h2 := hL M hM
    show (P * M * Q).rank ≤ ρ
    omega
  have H := lem_higher_id_2 K ρ c' c' L₂ hA₂ hrank₂
  have H1 : sSup ((fun X : Matrix (Fin ρ) (Fin c') K => X.rank) ''
        ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))) +
      sSup ((fun X : Matrix (Fin c') (Fin ρ) K => X.rank) ''
        ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) ≤ ρ := H.1
  have H2 : ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _)) ≤
      ρ + min (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _)))
        (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) := H.2
  let TQ : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K →ₗ[K] Matrix (Fin ρ) (Fin c') K :=
    { toFun := fun B => B.toBlocks₁₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let TR : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K →ₗ[K] Matrix (Fin c') (Fin ρ) K :=
    { toFun := fun B => B.toBlocks₂₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hTQ : ((L₂.map TQ : Submodule K _) : Set (Matrix (Fin ρ) (Fin c') K)) =
      (fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _) := rfl
  have hTR : ((L₂.map TR : Submodule K _) : Set (Matrix (Fin c') (Fin ρ) K)) =
      (fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _) := rfl
  -- `dim Q(L₂), dim R(L₂) ≤ 2`
  have hdim₂ : finrank K L₂ ≤ 2 + 1 := (Submodule.finrank_map_le Φ L).trans hdim
  have hdQ : finrank K (L₂.map TQ) ≤ 2 :=
    finrank_block_le L₂ TQ hA₂ (by ext i j; rfl) (fun h0 => by rw [h0, Nat.zero_mul]) hdim₂
  have hdR : finrank K (L₂.map TR) ≤ 2 :=
    finrank_block_le L₂ TR hA₂ (by ext i j; rfl) (fun h0 => by rw [h0, Nat.mul_zero]) hdim₂
  -- Theorem 1.4(1) on the blocks
  have hQ := h K ρ c' (L₂.map TQ) hdQ
  have hR := h K c' ρ (L₂.map TR) hdR
  rw [hTQ] at hQ
  rw [hTR] at hR
  rw [hQ, hR] at H2
  -- `ncrk(L) ≤ ncrk(L₂)`
  have hS₂ := hasComp_ncrk ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _))
  have hL₁ : HasComp (L : Set (Matrix (Fin c) (Fin b) K)) (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c')
      (Fin ρ ⊕ Fin c') K => Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _))) := by
    refine HasComp.of_mul (P.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id)
      (Q.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
      (Pl.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
      (Qr.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id) ?_ ?_ ?_ hS₂
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hPl]
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hQr]
    · intro M hM
      refine ⟨P * M * Q, Submodule.mem_map.mpr ⟨M, hM, rfl⟩, ?_⟩
      show Matrix.reindex finSumFinEquiv finSumFinEquiv (P * M * Q) = _
      rw [Matrix.reindex_apply, submatrix_mul_mul]
  have hfin := ncrk_le_of_hasComp _ hL₁
  have hmin := min_le_left
    (sSup ((fun X : Matrix (Fin ρ) (Fin c') K => X.rank) ''
      ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))))
    (sSup ((fun X : Matrix (Fin c') (Fin ρ) K => X.rank) ''
      ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))))
  have hmin' := min_le_right
    (sSup ((fun X : Matrix (Fin ρ) (Fin c') K => X.rank) ''
      ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))))
    (sSup ((fun X : Matrix (Fin c') (Fin ρ) K => X.rank) ''
      ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))))
  omega

end KDV
