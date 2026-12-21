import KDV.SpecP31E
import KDV.L23MA
import KDV.CrkS

/-!
# Helpers for the non-commutative rank of the reduced residual

* `rank_le_ncrk_of_mem`: every member of a matrix space has rank at most its non-commutative rank;
* `rank_offdiag_ge`: `rank Y + rank Z ≤ rank (X Y; Z 0)`;
* `ncrk_resTF_mul`: `ncrk Ñ(L)` is unchanged when `Π` is replaced by `M Π` with `M` invertible;
* `exists_mul_of_basis`: two matrices whose rows are bases of the same space differ by an invertible factor.
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- `rank M ≤ ncrk S` for `M ∈ S`. -/
theorem rank_le_ncrk_of_mem {c b : ℕ} {S : Set (Matrix (Fin c) (Fin b) K)} {M : Matrix (Fin c) (Fin b) K}
    (hM : M ∈ S) : M.rank ≤ ncrkOver K S := by
  obtain ⟨U, V, hUV, hk⟩ := Popcount.hasComp_ncrk S
  have h := CrkS.rank_le_of_maps M U V (hUV M hM)
  have hU := Submodule.finrank_le U
  rw [Fintype.card_fin] at h hk
  rw [Module.finrank_fin_fun] at hU
  omega

/-- `rank Y + rank Z ≤ rank (X Y; Z 0)`. -/
theorem rank_offdiag_ge {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂] (X : Matrix m₁ n₁ K)
    (Y : Matrix m₁ n₂ K) (Z : Matrix m₂ n₁ K) : Y.rank + Z.rank ≤ (Matrix.fromBlocks X Y Z 0).rank := by
  have h := L23M.rank_fromBlocks_ge Y X Z
  have e : (Matrix.fromBlocks X Y Z 0).submatrix (Equiv.refl _) (Equiv.sumComm n₂ n₁) =
      Matrix.fromBlocks Y X 0 Z := by
    ext (i | i) (j | j) <;> rfl
  rwa [← e, Matrix.rank_submatrix] at h

section Res

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

theorem resT_mul (D : Residual.Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    (M : Matrix (Fin p'') (Fin p'') K) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    ResTilde.resT D (M * Pm) B = Matrix.fromBlocks M 0 0 (1 : Matrix (Fin c) (Fin c) K) * ResTilde.resT D Pm B := by
  rw [ResTilde.resT, ResTilde.resT, ← Matrix.mul_assoc, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]

/-- `ncrk Ñ_Π(L) ≤ ncrk Ñ_{MΠ}(L)` for invertible `M`. -/
theorem ncrk_resTF_le_mul (D : Residual.Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    (M : Matrix (Fin p'') (Fin p'') K) (hM : IsUnit M.det)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    ncrkOver K (ResTilde.resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) ≤
      ncrkOver K (ResTilde.resTF D (M * Pm) L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) := by
  let Mt : Matrix (Fin (p'' + c)) (Fin (p'' + c)) K :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin c) (Fin c) K))
  have hMt : IsUnit Mt.det := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hM
  have hker : finrank K (LinearMap.ker Mt.mulVecLin) = 0 := by
    have hinj : Function.Injective Mt.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hMt)
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have h := ResTilde.hasComp_of_left (S := (ResTilde.resTF D Pm L : Set (Matrix (Fin (p'' + c))
    (Fin (finrank K V + D.q)) K))) Mt ?_ (Popcount.hasComp_ncrk
      (ResTilde.resTF D (M * Pm) L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)))
  · rw [hker, add_zero] at h
    exact Popcount.ncrk_le_of_hasComp _ h
  · rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
    show Matrix.reindex finSumFinEquiv finSumFinEquiv (ResTilde.resT D (M * Pm) B) =
      Mt * Matrix.reindex finSumFinEquiv finSumFinEquiv (ResTilde.resT D Pm B)
    rw [resT_mul, Matrix.reindex_apply, Matrix.reindex_apply, show Mt = (Matrix.fromBlocks M 0 0
      (1 : Matrix (Fin c) (Fin c) K)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm from rfl,
      Matrix.submatrix_mul_equiv]

/-- **`ncrk Ñ_{MΠ}(L) = ncrk Ñ_Π(L)`** for invertible `M`. -/
theorem ncrk_resTF_mul (D : Residual.Coords r b U V) {p'' : ℕ} (Pm : Matrix (Fin p'') (Fin D.p') K)
    (M : Matrix (Fin p'') (Fin p'') K) (hM : IsUnit M.det)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    ncrkOver K (ResTilde.resTF D (M * Pm) L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) =
      ncrkOver K (ResTilde.resTF D Pm L : Set (Matrix (Fin (p'' + c)) (Fin (finrank K V + D.q)) K)) := by
  refine le_antisymm ?_ (ncrk_resTF_le_mul D Pm M hM L)
  have h := ncrk_resTF_le_mul D (M * Pm) M⁻¹ (Matrix.isUnit_nonsing_inv_det M hM) L
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul] at h

end Res

/-- **Change of basis**: if the rows of `Π` and the columns of `F` (which has a left inverse) are bases of the same
space `V₂`, then `Π = M (F reindexed)ᵀ` for an invertible `M`. -/
theorem exists_mul_of_basis {p n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {V₂ : Submodule K (Fin p → K)}
    (F : Matrix (Fin p) ι K) (Fl : Matrix ι (Fin p) K) (hFl : Fl * F = 1) (hF : LinearMap.range F.mulVecLin = V₂)
    (Pm : Matrix (Fin n) (Fin p) K) (hP : LinearMap.range Pmᵀ.mulVecLin = V₂) (hPi : Function.Injective Pmᵀ.mulVecLin)
    (e : Fin n ≃ ι) : ∃ M : Matrix (Fin n) (Fin n) K, IsUnit M.det ∧ Pm = M * Fᵀ.submatrix e id := by
  have hFN : F * (Fl * Pmᵀ) = Pmᵀ := by
    refine Matrix.ext fun i j => ?_
    have hm : Pmᵀ *ᵥ Pi.single j 1 ∈ V₂ := by
      rw [← hP]
      exact ⟨_, rfl⟩
    rw [← hF] at hm
    obtain ⟨u, hu⟩ := hm
    have e1 : F *ᵥ (Fl *ᵥ (Pmᵀ *ᵥ Pi.single j 1)) = Pmᵀ *ᵥ Pi.single j 1 := by
      rw [← hu]
      show F *ᵥ (Fl *ᵥ (F *ᵥ u)) = F *ᵥ u
      rw [Matrix.mulVec_mulVec u Fl F, hFl, Matrix.one_mulVec]
    have e2 := congrFun e1 i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      Matrix.mul_assoc] at e2
    exact e2
  refine ⟨(Fl * Pmᵀ)ᵀ.submatrix id e, ?_, ?_⟩
  · have hinj : Function.Injective ((Fl * Pmᵀ).submatrix e id).mulVec := by
      intro v w hvw
      apply hPi
      have h1 : (Fl * Pmᵀ) *ᵥ v = (Fl * Pmᵀ) *ᵥ w := by
        funext k
        have := congrFun hvw (e.symm k)
        simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
      show Pmᵀ *ᵥ v = Pmᵀ *ᵥ w
      calc Pmᵀ *ᵥ v = F *ᵥ ((Fl * Pmᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec, hFN]
        _ = F *ᵥ ((Fl * Pmᵀ) *ᵥ w) := by rw [h1]
        _ = Pmᵀ *ᵥ w := by rw [Matrix.mulVec_mulVec, hFN]
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    rwa [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← Matrix.transpose_mul, hFN, Matrix.transpose_transpose]

end SyzGen
end KDV
