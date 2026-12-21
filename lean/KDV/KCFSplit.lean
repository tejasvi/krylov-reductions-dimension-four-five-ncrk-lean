import KDV.KCFSplitB
import KDV.KrylovNF

/-!
# Splitting off a right-singular block (`stmt_kcf_split`)

Let `v₀, …, v_ε` (`ε = d + 1`) be a kernel sequence of minimal degree of `x M₁ + y M₂`. With
`f_i = (−1)^i v_{ε−i}` (`F`) and `g_i = M₁ f_i` (`G`, `i < ε`), the kernel equations give `M₁ F = G L_x` and
`M₂ F = G L_y` (`hF`, `hG`), and by minimality (`stmt_kcf_min`) the columns of `F` and of `G` are linearly
independent. Completing `F` and `G` to bases (`Residual.extend_basis`) puts the pencil in the form
`(L_ε D; 0 Â)`. This form has no nonzero kernel sequence of degree `< ε` (minimality, transported by
`isKS_of_mul`), so `Â` has none of degree `ε − 1` (`lift`) or `ε − 2` (`isKS_snoc`), and `decouple` gives `X, Y`
with `L Y + X Â = −D`; the transformations `(1 X; 0 1)` and `(1 Y; 0 1)` remove `D`.
-/

namespace KDV
namespace KCFSplit

open Matrix Module MLNC

variable {K : Type} [Field K]

theorem mul_LBx_castSucc {l : Type} {ε : ℕ} (G : Matrix l (Fin ε) K) (a : l) (i : Fin ε) :
    (G * LBx (K := K) ε) a i.castSucc = G a i := by
  simp only [Matrix.mul_apply, LBx]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext (by simpa using h.symm))), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem mul_LBx_last {l : Type} {ε : ℕ} (G : Matrix l (Fin ε) K) (a : l) : (G * LBx (K := K) ε) a (Fin.last ε) = 0 := by
  simp only [Matrix.mul_apply, LBx]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [ite_eq_right (fun h => by have := j.isLt; simp at h; omega), mul_zero]

theorem mul_LBy_succ {l : Type} {ε : ℕ} (G : Matrix l (Fin ε) K) (a : l) (i : Fin ε) :
    (G * LBy (K := K) ε) a i.succ = G a i := by
  simp only [Matrix.mul_apply, LBy]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext (by simp at h; omega))), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem mul_LBy_zero {l : Type} {ε : ℕ} (G : Matrix l (Fin ε) K) (a : l) : (G * LBy (K := K) ε) a 0 = 0 := by
  simp only [Matrix.mul_apply, LBy]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [ite_eq_right (fun h => by simp at h), mul_zero]

end KCFSplit

open KCFSplit Matrix Module MLNC in
/-- **Splitting off `L_ε`** (Gantmacher, Ch. XII): a pencil with a nonzero kernel vector of minimal
degree `ε ≥ 1` is strictly equivalent to `L_ε ⊕ Â`, from the linear independence statements `stmt_kcf_min`. -/
theorem kcf_split_of (hmin : stmt_kcf_min) : stmt_kcf_split := by
  intro K _ m s M₁ M₂ ε v hε hv hv0 hmn
  obtain ⟨d, rfl⟩ : ∃ d, ε = d + 1 := ⟨ε - 1, by omega⟩
  obtain ⟨hli₁, hli₂⟩ := hmin K m s M₁ M₂ (d + 1) v hv hv0 hmn
  obtain ⟨hk0, hkm, hkl⟩ : IsKS M₁ M₂ (sq v) := (toepG_ker_iff _ _ _ v).mp hv
  have hmin' : ∀ d' < d + 1, ∀ z : Fin (d' + 1) → Fin s → K, IsKS M₁ M₂ z → z = 0 := by
    intro d' hd' z hz
    have h := hmn d' hd' (fun p => z p.1 p.2) ((toepG_ker_iff _ _ _ _).mpr hz)
    funext j b
    exact congrFun h (j, b)
  -- the columns `f_i = (−1)^i v_{ε−i}` and `g_i = M₁ f_i`
  let F : Matrix (Fin s) (Fin (d + 2)) K := Matrix.of fun b i => (-1 : K) ^ (i : ℕ) * v (i.rev, b)
  have hMF : ∀ (M : Matrix (Fin m) (Fin s) K) (a : Fin m) (i : Fin (d + 2)),
      (M * F) a i = (-1 : K) ^ (i : ℕ) * (M *ᵥ sq v i.rev) a := by
    intro M a i
    simp only [Matrix.mul_apply, F, Matrix.of_apply, Matrix.mulVec, dotProduct, KCFSplit.sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  let G : Matrix (Fin m) (Fin (d + 1)) K := Matrix.of fun a i => (M₁ * F) a i.castSucc
  have hF : M₁ * F = G * LBx (d + 1) := by
    refine Matrix.ext fun a j => ?_
    induction j using Fin.lastCases with
    | last => rw [mul_LBx_last, hMF, Fin.rev_last, hk0, Pi.zero_apply, mul_zero]
    | cast i =>
      rw [mul_LBx_castSucc]
      rfl
  have hG : M₂ * F = G * LBy (d + 1) := by
    refine Matrix.ext fun a j => ?_
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · rw [mul_LBy_zero, hMF, Fin.rev_zero, hkl, Pi.zero_apply, mul_zero]
    · rw [mul_LBy_succ]
      show (M₂ * F) a i.succ = (M₁ * F) a i.castSucc
      rw [hMF, hMF, Fin.rev_succ, Fin.rev_castSucc, Fin.val_succ, Fin.val_castSucc, pow_succ]
      have e := congrFun (hkm i.rev) a
      simp only [Pi.add_apply, Pi.zero_apply] at e
      linear_combination (-(-1 : K) ^ (i : ℕ)) * e
  -- linear independence
  have hFinj : Function.Injective F.mulVec := by
    rw [Matrix.mulVec_injective_iff]
    have h1 : LinearIndependent K (fun i : Fin (d + 2) => sq v i.rev) := hli₁.comp Fin.rev Fin.rev_injective
    have h2 := h1.units_smul (fun i : Fin (d + 2) => (-1 : Kˣ) ^ (i : ℕ))
    convert h2 using 1
    funext i b
    simp only [Pi.smul_apply', Pi.smul_apply, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      smul_eq_mul]
    rfl
  have hGinj : Function.Injective G.mulVec := by
    rw [Matrix.mulVec_injective_iff]
    have h1 : LinearIndependent K (fun i : Fin (d + 1) => M₂ *ᵥ sq v i.rev.castSucc) :=
      hli₂.comp Fin.rev Fin.rev_injective
    have h2 := h1.units_smul (fun i : Fin (d + 1) => -((-1 : Kˣ) ^ (i : ℕ)))
    convert h2 using 1
    funext i a
    have e := congrFun (hkm i.rev) a
    simp only [Pi.add_apply, Pi.zero_apply] at e
    simp only [Pi.smul_apply', Pi.smul_apply, Units.smul_def, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one,
      smul_eq_mul]
    show (M₁ * F) a i.castSucc = _
    rw [hMF, Fin.rev_castSucc, Fin.val_castSucc]
    linear_combination ((-1 : K) ^ (i : ℕ)) * e
  -- adapted bases
  obtain ⟨SF, hSF⟩ := Residual.exists_leftInv_of_injective F hFinj
  obtain ⟨SG, hSG⟩ := Residual.exists_leftInv_of_injective G hGinj
  obtain ⟨s', F₂, S₁, S₂, -, hF2, hF3, hF4, hF5, hcs⟩ := Residual.extend_basis F hSF
  obtain ⟨m', G₂, T₁, T₂, hG1, hG2, hG3, hG4, hG5, hcm⟩ := Residual.extend_basis G hSG
  have hP : ∀ (M : Matrix (Fin m) (Fin s) K) (L : Matrix (Fin (d + 1)) (Fin (d + 2)) K), M * F = G * L →
      Matrix.fromRows T₁ T₂ * M * Matrix.fromCols F F₂ = Matrix.fromBlocks L (T₁ * M * F₂) 0 (T₂ * M * F₂) := by
    intro M L hML
    have e1 : T₁ * M * F = L := by rw [Matrix.mul_assoc, hML, ← Matrix.mul_assoc, hG2, Matrix.one_mul]
    have e2 : T₂ * M * F = 0 := by rw [Matrix.mul_assoc, hML, ← Matrix.mul_assoc, hG4, Matrix.zero_mul]
    rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, e1, e2]
  have hP₁ := hP M₁ _ hF
  have hP₂ := hP M₂ _ hG
  have hUl : Matrix.fromCols G G₂ * Matrix.fromRows T₁ T₂ = 1 := by rw [Matrix.fromCols_mul_fromRows, hG1]
  have hVl : Matrix.fromRows S₁ S₂ * Matrix.fromCols F F₂ = 1 := by
    rw [Matrix.fromRows_mul_fromCols, hF2, hF3, hF4, hF5, Matrix.fromBlocks_one]
  -- `(L_ε D; 0 Â)` has no nonzero kernel sequence of degree `< ε`
  have hPmin : ∀ z : Fin (d + 1) → (Fin (d + 2) ⊕ Fin s' → K),
      IsKS (Matrix.fromBlocks (LBx (d + 1)) (T₁ * M₁ * F₂) 0 (T₂ * M₁ * F₂))
        (Matrix.fromBlocks (LBy (d + 1)) (T₁ * M₂ * F₂) 0 (T₂ * M₂ * F₂)) z → z = 0 := by
    intro z hz
    rw [← hP₁, ← hP₂] at hz
    have h2 := hmin' d (Nat.lt_succ_self d) _ (isKS_of_mul _ _ hUl hz)
    funext j
    have h3 : Matrix.fromCols F F₂ *ᵥ z j = 0 := congrFun h2 j
    calc z j = (Matrix.fromRows S₁ S₂ * Matrix.fromCols F F₂) *ᵥ z j := by rw [hVl, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero]
  have hA : ∀ w : Fin (d + 1) → Fin s' → K, IsKS (T₂ * M₁ * F₂) (T₂ * M₂ * F₂) w → w = 0 :=
    lift d _ _ _ _ hPmin
  have hA' : ∀ d' : ℕ, d' + 1 = d → ∀ w : Fin (d' + 1) → Fin s' → K,
      IsKS (T₂ * M₁ * F₂) (T₂ * M₂ * F₂) w → w = 0 := by
    intro d' hd' w hw
    subst hd'
    have h := hA _ (isKS_snoc hw)
    funext j b
    have h3 := congrFun (congrFun h j.castSucc) b
    rwa [Fin.snoc_castSucc] at h3
  obtain ⟨X, Y, hXY₁, hXY₂⟩ :=
    decouple d (T₂ * M₁ * F₂) (T₂ * M₂ * F₂) hA' (-(T₁ * M₁ * F₂)) (-(T₁ * M₂ * F₂))
  -- the final change of bases
  let EX : Matrix (Fin (d + 1) ⊕ Fin m') (Fin (d + 1) ⊕ Fin m') K := Matrix.fromBlocks 1 X 0 1
  let EXi : Matrix (Fin (d + 1) ⊕ Fin m') (Fin (d + 1) ⊕ Fin m') K := Matrix.fromBlocks 1 (-X) 0 1
  let EY : Matrix (Fin (d + 2) ⊕ Fin s') (Fin (d + 2) ⊕ Fin s') K := Matrix.fromBlocks 1 Y 0 1
  let EYi : Matrix (Fin (d + 2) ⊕ Fin s') (Fin (d + 2) ⊕ Fin s') K := Matrix.fromBlocks 1 (-Y) 0 1
  have hEX : EX * EXi = 1 := by
    simp only [EX, EXi]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hEY : EYi * EY = 1 := by
    simp only [EY, EYi]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hfin : ∀ (M : Matrix (Fin m) (Fin s) K) (L : Matrix (Fin (d + 1)) (Fin (d + 2)) K)
      (D : Matrix (Fin (d + 1)) (Fin s') K) (A : Matrix (Fin m') (Fin s') K),
      Matrix.fromRows T₁ T₂ * M * Matrix.fromCols F F₂ = Matrix.fromBlocks L D 0 A → L * Y + X * A = -D →
      EX * Matrix.fromRows T₁ T₂ * M * (Matrix.fromCols F F₂ * EY) = Matrix.fromBlocks L 0 0 A := by
    intro M L D A hPM hLD
    have e : EX * Matrix.fromRows T₁ T₂ * M * (Matrix.fromCols F F₂ * EY) =
        EX * (Matrix.fromRows T₁ T₂ * M * Matrix.fromCols F F₂) * EY := by
      simp only [Matrix.mul_assoc]
    rw [e, hPM]
    simp only [EX, EY]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1
    rw [← add_assoc, add_comm (L * Y) D, add_assoc, hLD, add_neg_cancel]
  have hcm' : d + 1 + m' = m := by simpa using hcm
  have hcs' : d + 2 + s' = s := by simpa using hcs
  let eR : Fin m ≃ Fin (d + 1) ⊕ Fin m' := (finCongr hcm'.symm).trans finSumFinEquiv.symm
  let eC : Fin s ≃ Fin (d + 2) ⊕ Fin s' := (finCongr hcs'.symm).trans finSumFinEquiv.symm
  let U' : Matrix (Fin (d + 1) ⊕ Fin m') (Fin m) K := EX * Matrix.fromRows T₁ T₂
  let V' : Matrix (Fin s) (Fin (d + 2) ⊕ Fin s') K := Matrix.fromCols F F₂ * EY
  have hreidx : ∀ M : Matrix (Fin m) (Fin s) K,
      (U'.submatrix eR id * M * V'.submatrix id eC).reindex eR eC = U' * M * V' := by
    intro M
    rw [← Popcount.submatrix_mul_mul, Matrix.reindex_apply, Matrix.submatrix_submatrix]
    simp
  refine ⟨m', s', eR, eC, U'.submatrix eR id, V'.submatrix id eC, T₂ * M₁ * F₂, T₂ * M₂ * F₂, ?_, ?_, ?_, ?_⟩
  · apply Matrix.isUnit_det_of_right_inverse (B := (Matrix.fromCols G G₂ * EXi).submatrix id eR)
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    have h1 : Matrix.fromRows T₁ T₂ * Matrix.fromCols G G₂ = 1 := by
      rw [Matrix.fromRows_mul_fromCols, hG2, hG3, hG4, hG5, Matrix.fromBlocks_one]
    have e : U' * (Matrix.fromCols G G₂ * EXi) = 1 := by
      calc U' * (Matrix.fromCols G G₂ * EXi) = EX * (Matrix.fromRows T₁ T₂ * Matrix.fromCols G G₂) * EXi := by
            simp only [U', Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, hEX]
    rw [e, Matrix.submatrix_one_equiv]
  · apply Matrix.isUnit_det_of_left_inverse (B := (EYi * Matrix.fromRows S₁ S₂).submatrix eC id)
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    have e : EYi * Matrix.fromRows S₁ S₂ * V' = 1 := by
      calc EYi * Matrix.fromRows S₁ S₂ * V' = EYi * (Matrix.fromRows S₁ S₂ * Matrix.fromCols F F₂) * EY := by
            simp only [V', Matrix.mul_assoc]
        _ = 1 := by rw [hVl, Matrix.mul_one, hEY]
    rw [e, Matrix.submatrix_one_equiv]
  · rw [hreidx]
    exact hfin M₁ _ _ _ hP₁ hXY₁
  · rw [hreidx]
    exact hfin M₂ _ _ _ hP₂ hXY₂

end KDV
