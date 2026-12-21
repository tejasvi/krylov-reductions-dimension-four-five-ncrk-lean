import KDV.Spec4
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The right-singular Kronecker blocks `L_ε`

`L_ε(x, y) = x L_x + y L_y` is the `ε × (ε + 1)` pencil with `x` on the diagonal and `y` on the superdiagonal
(`LBx`, `LBy`). For `(x₀, y₀) ≠ 0`:
* `rank L_ε(x₀, y₀) = ε` (an `ε × ε` submatrix is triangular with diagonal `x₀` or `y₀`), and its kernel is the line
  spanned by `w_j = (−x₀)^j y₀^{ε−j}` (`ker_pencil`);
* for a block sum `⊕ᵢ L_{ε i}`, padded by `z_r` zero rows and `z₀` zero columns, the rank is `∑ ε i`, the kernel
  has dimension `k + z₀`, and the image is the space of vectors vanishing on the zero rows.
The rows of `L_x` are the covectors `e_0, …, e_{ε−1}` and those of `L_y` are `e_1, …, e_ε`. So for `ε ≥ 1` they span
all covectors (`span_rows`), and `(u₁, u₂) ↦ u₁ L_x + u₂ L_y` maps onto the covectors vanishing on the zero columns.
Also, `L_x v = L_y v = 0` forces `v = 0`.
-/

namespace KDV.LBlock

open Matrix Module

variable {K : Type} [Field K]

/-! ### Block-diagonal matrices and zero padding -/

section General

theorem blockDiagonal'_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {m n : ι → Type} [∀ i, Fintype (n i)]
    (M : ∀ i, Matrix (m i) (n i) K) (v : (Σ i, n i) → K) (i : ι) (a : m i) :
    (blockDiagonal' M *ᵥ v) ⟨i, a⟩ = (M i *ᵥ fun b => v ⟨i, b⟩) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [blockDiagonal'_apply_eq]
  · intro i' _ hi'
    simp only [blockDiagonal'_apply_ne M _ _ (Ne.symm hi'), zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem vecMul_blockDiagonal' {ι : Type} [Fintype ι] [DecidableEq ι] {m n : ι → Type} [∀ i, Fintype (m i)]
    (M : ∀ i, Matrix (m i) (n i) K) (u : (Σ i, m i) → K) (i : ι) (b : n i) :
    (u ᵥ* blockDiagonal' M) ⟨i, b⟩ = ((fun a => u ⟨i, a⟩) ᵥ* M i) b := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [blockDiagonal'_apply_eq]
  · intro i' _ hi'
    simp only [blockDiagonal'_apply_ne M _ _ hi', mul_zero, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem fromBlocks_zero_mulVec {m n p q : Type} [Fintype n] [Fintype q] (A : Matrix m n K) (v : n ⊕ q → K) :
    fromBlocks A 0 0 (0 : Matrix p q K) *ᵥ v = Sum.elim (A *ᵥ (v ∘ Sum.inl)) 0 := by
  rw [fromBlocks_mulVec]
  simp

theorem vecMul_fromBlocks_zero {m n p q : Type} [Fintype m] [Fintype p] (A : Matrix m n K) (u : m ⊕ p → K) :
    u ᵥ* fromBlocks A 0 0 (0 : Matrix p q K) = Sum.elim ((u ∘ Sum.inl) ᵥ* A) 0 := by
  rw [vecMul_fromBlocks]
  simp

theorem rank_fromBlocks_zero {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n K) : (fromBlocks A 0 0 (0 : Matrix p q K)).rank = A.rank := by
  apply le_antisymm
  · have e : fromBlocks A 0 0 (0 : Matrix p q K) =
        Matrix.fromRows (1 : Matrix m m K) (0 : Matrix p m K) * A *
          Matrix.fromCols (1 : Matrix n n K) (0 : Matrix n q K) := by
      rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.fromRows_mul_fromCols, Matrix.mul_one,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [e]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have h := rank_submatrix_le (fromBlocks A 0 0 (0 : Matrix p q K)) Sum.inl Sum.inl
    have e : (fromBlocks A 0 0 (0 : Matrix p q K)).submatrix Sum.inl Sum.inl = A := by
      ext i j
      rfl
    rwa [e] at h

end General

/-! ### A single block -/

section Single

variable (ε : ℕ)

theorem LBx_mulVec (w : Fin (ε + 1) → K) (i : Fin ε) : (LBx ε *ᵥ w) i = w i.castSucc := by
  simp only [Matrix.mulVec, dotProduct, LBx]
  rw [Finset.sum_eq_single i.castSucc]
  · rw [Fin.val_castSucc, ite_eq_left rfl, one_mul]
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext (by rw [Fin.val_castSucc]; exact h))), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem LBy_mulVec (w : Fin (ε + 1) → K) (i : Fin ε) : (LBy ε *ᵥ w) i = w i.succ := by
  simp only [Matrix.mulVec, dotProduct, LBy]
  rw [Finset.sum_eq_single i.succ]
  · rw [Fin.val_succ, ite_eq_left rfl, one_mul]
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext (by rw [Fin.val_succ]; exact h))), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem pencil_mulVec (x₀ y₀ : K) (w : Fin (ε + 1) → K) (i : Fin ε) :
    ((x₀ • LBx ε + y₀ • LBy ε) *ᵥ w) i = x₀ * w i.castSucc + y₀ * w i.succ := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    LBx_mulVec, LBy_mulVec, smul_eq_mul, smul_eq_mul]

theorem pencil_apply (x₀ y₀ : K) (i : Fin ε) (j : Fin (ε + 1)) :
    (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K) i j =
      x₀ * (if j.val = i.val then 1 else 0) + y₀ * (if j.val = i.val + 1 then 1 else 0) :=
  rfl

/-- `rank L_ε(x₀, y₀) ≥ ε`: a triangular `ε × ε` submatrix with diagonal `x₀` (columns `0, …, ε − 1`) or `y₀`
(columns `1, …, ε`). -/
theorem le_rank_pencil {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    ε ≤ (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).rank := by
  rcases h with hx | hy
  · let S := (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).submatrix id Fin.castSucc
    have htri : S.IsUpperTriangular := by
      intro i j hij
      have hij' : j.val < i.val := hij
      show x₀ * (if (Fin.castSucc j).val = i.val then (1 : K) else 0) +
        y₀ * (if (Fin.castSucc j).val = i.val + 1 then 1 else 0) = 0
      rw [Fin.val_castSucc, ite_eq_right (show ¬ (j.val = i.val) by omega),
        ite_eq_right (show ¬ (j.val = i.val + 1) by omega), mul_zero, mul_zero, add_zero]
    have hdiag : ∀ i, S i i = x₀ := fun i => by
      show x₀ * (if (Fin.castSucc i).val = i.val then (1 : K) else 0) +
        y₀ * (if (Fin.castSucc i).val = i.val + 1 then 1 else 0) = x₀
      rw [Fin.val_castSucc, ite_eq_left rfl, ite_eq_right (show ¬ (i.val = i.val + 1) by omega), mul_one,
        mul_zero, add_zero]
    have hdet : S.det = x₀ ^ ε := by
      rw [det_of_isUpperTriangular htri, Finset.prod_congr rfl (fun i _ => hdiag i), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr (by
      rw [hdet]
      exact pow_ne_zero _ hx))
    have h1 := rank_of_isUnit S hu
    rw [Fintype.card_fin] at h1
    calc ε = S.rank := h1.symm
      _ ≤ _ := rank_submatrix_le (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K) id Fin.castSucc
  · let S := (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).submatrix id Fin.succ
    have htri : S.IsLowerTriangular := by
      intro i j hij
      have hij' : i.val < j.val := hij
      show x₀ * (if (Fin.succ j).val = i.val then (1 : K) else 0) +
        y₀ * (if (Fin.succ j).val = i.val + 1 then 1 else 0) = 0
      rw [Fin.val_succ, ite_eq_right (show ¬ (j.val + 1 = i.val) by omega),
        ite_eq_right (show ¬ (j.val + 1 = i.val + 1) by omega), mul_zero, mul_zero, add_zero]
    have hdiag : ∀ i, S i i = y₀ := fun i => by
      show x₀ * (if (Fin.succ i).val = i.val then (1 : K) else 0) +
        y₀ * (if (Fin.succ i).val = i.val + 1 then 1 else 0) = y₀
      rw [Fin.val_succ, ite_eq_right (show ¬ (i.val + 1 = i.val) by omega), ite_eq_left rfl, mul_one, mul_zero,
        zero_add]
    have hdet : S.det = y₀ ^ ε := by
      rw [det_of_isLowerTriangular S htri, Finset.prod_congr rfl (fun i _ => hdiag i), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr (by
      rw [hdet]
      exact pow_ne_zero _ hy))
    have h1 := rank_of_isUnit S hu
    rw [Fintype.card_fin] at h1
    calc ε = S.rank := h1.symm
      _ ≤ _ := rank_submatrix_le (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K) id Fin.succ

/-- **`rank L_ε(x₀, y₀) = ε`** for `(x₀, y₀) ≠ 0`. -/
theorem rank_pencil {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).rank = ε :=
  le_antisymm ((rank_le_card_height _).trans_eq (Fintype.card_fin ε)) (le_rank_pencil ε h)

theorem finrank_ker_pencil {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    finrank K (LinearMap.ker (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).mulVecLin) = 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).mulVecLin
  have h2 : finrank K (LinearMap.range (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).mulVecLin) = ε :=
    rank_pencil ε h
  rw [h2, Module.finrank_fin_fun] at h1
  omega

/-- The kernel vector `w_j = (−x₀)^j y₀^{ε−j}` of `L_ε(x₀, y₀)`. -/
def kerVec (x₀ y₀ : K) : Fin (ε + 1) → K := fun j => (-x₀) ^ j.val * y₀ ^ (ε - j.val)

theorem pencil_mulVec_kerVec (x₀ y₀ : K) : (x₀ • LBx ε + y₀ • LBy ε) *ᵥ kerVec ε x₀ y₀ = 0 := by
  funext i
  rw [pencil_mulVec, Pi.zero_apply]
  unfold kerVec
  have ht : ε - i.val = (ε - (i.val + 1)) + 1 := by omega
  rw [Fin.val_castSucc, Fin.val_succ, ht, pow_succ, pow_succ]
  ring

theorem kerVec_ne_zero {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) : kerVec ε x₀ y₀ ≠ 0 := by
  intro h0
  by_cases hy : y₀ = 0
  · have hx : x₀ ≠ 0 := h.resolve_right (not_not.mpr hy)
    have := congrFun h0 (Fin.last ε)
    simp only [kerVec, Fin.val_last, Nat.sub_self, pow_zero, mul_one, Pi.zero_apply] at this
    exact pow_ne_zero ε (neg_ne_zero.mpr hx) this
  · have := congrFun h0 0
    simp only [kerVec, Fin.val_zero, pow_zero, Nat.sub_zero, one_mul, Pi.zero_apply] at this
    exact pow_ne_zero ε hy this

/-- **The kernel of `L_ε(x₀, y₀)`** is the line spanned by `w_j = (−x₀)^j y₀^{ε−j}`. -/
theorem ker_pencil {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    LinearMap.ker (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).mulVecLin = K ∙ kerVec ε x₀ y₀ := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact pencil_mulVec_kerVec ε x₀ y₀
  · rw [finrank_span_singleton (kerVec_ne_zero ε h), finrank_ker_pencil ε h]

/-- `L_ε(x₀, y₀)` maps onto `K^ε`. -/
theorem pencil_surj {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) (w : Fin ε → K) :
    ∃ v, (x₀ • LBx ε + y₀ • LBy ε) *ᵥ v = w := by
  have htop : LinearMap.range (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact rank_pencil ε h)
  have hw : w ∈ LinearMap.range (x₀ • LBx ε + y₀ • LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K).mulVecLin := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hw
  exact ⟨v, hv⟩

/-- Row `i` of `L_x` is the covector `e_i`. -/
theorem LBx_row (i : Fin ε) : (LBx ε : Matrix (Fin ε) (Fin (ε + 1)) K) i = Pi.single i.castSucc 1 := by
  funext j
  simp only [LBx, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc]

/-- Row `i` of `L_y` is the covector `e_{i+1}`. -/
theorem LBy_row (i : Fin ε) : (LBy ε : Matrix (Fin ε) (Fin (ε + 1)) K) i = Pi.single i.succ 1 := by
  funext j
  simp only [LBy, Pi.single_apply, Fin.ext_iff, Fin.val_succ]

/-- **The rows of `L_x` and `L_y` span all covectors** (`ε ≥ 1`). -/
theorem span_rows (hε : 1 ≤ ε) :
    Submodule.span K (Set.range (LBx ε (K := K)) ∪ Set.range (LBy ε (K := K))) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun K (Fin (ε + 1))).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [Pi.basisFun_apply]
  apply Submodule.subset_span
  by_cases hj : j.val < ε
  · left
    refine ⟨⟨j.val, hj⟩, ?_⟩
    rw [LBx_row]
    congr 1
  · right
    refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    rw [LBy_row]
    congr 1
    ext
    rw [Fin.val_succ, Fin.val_mk]
    omega

/-- Every covector is `u₁ L_x + u₂ L_y` (`ε ≥ 1`). -/
theorem covec_surj (hε : 1 ≤ ε) (w : Fin (ε + 1) → K) :
    ∃ u₁ u₂ : Fin ε → K, u₁ ᵥ* LBx ε + u₂ ᵥ* LBy ε = w := by
  let Φ := (LBx ε (K := K)).vecMulLinear.coprod (LBy ε (K := K)).vecMulLinear
  have htop : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff, ← span_rows ε hε, Submodule.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨(Pi.single i 1, 0), ?_⟩
      simp [Φ, Matrix.single_vecMul]
      rfl
    · refine ⟨(0, Pi.single i 1), ?_⟩
      simp [Φ, Matrix.single_vecMul]
      rfl
  have hw : w ∈ LinearMap.range Φ := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨⟨u₁, u₂⟩, hu⟩ := LinearMap.mem_range.mp hw
  exact ⟨u₁, u₂, hu⟩

/-- `L_x v = L_y v = 0` forces `v = 0` (`ε ≥ 1`). -/
theorem eq_zero_of_mulVec (hε : 1 ≤ ε) {v : Fin (ε + 1) → K} (hx : LBx ε *ᵥ v = 0) (hy : LBy ε *ᵥ v = 0) :
    v = 0 := by
  funext j
  by_cases hj : j.val < ε
  · have h := congrFun hx ⟨j.val, hj⟩
    rw [LBx_mulVec, Pi.zero_apply] at h
    rw [Pi.zero_apply, ← h]
    rfl
  · have h := congrFun hy ⟨j.val - 1, by omega⟩
    rw [LBy_mulVec, Pi.zero_apply] at h
    rw [Pi.zero_apply, ← h]
    congr 1
    ext
    simp only [Fin.val_succ]
    omega

end Single

/-! ### Block sums -/

section Block

variable {k : ℕ} (ε : Fin k → ℕ)

theorem pencil_blockDiagonal' (x₀ y₀ : K) :
    x₀ • blockDiagonal' (fun i => LBx (ε i) (K := K)) + y₀ • blockDiagonal' (fun i => LBy (ε i) (K := K)) =
      blockDiagonal' (fun i => x₀ • LBx (ε i) + y₀ • LBy (ε i)) := by
  rw [← blockDiagonal'_smul, ← blockDiagonal'_smul, ← blockDiagonal'_add]
  rfl

/-- `⊕ᵢ L_{ε i}(x₀, y₀)` maps onto `K^{∑ ε i}`. -/
theorem block_surj {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) (w : (Σ i, Fin (ε i)) → K) :
    ∃ v, (x₀ • blockDiagonal' (fun i => LBx (ε i)) + y₀ • blockDiagonal' (fun i => LBy (ε i))) *ᵥ v = w := by
  rw [pencil_blockDiagonal']
  have hs : ∀ i, ∃ vi : Fin (ε i + 1) → K, (x₀ • LBx (ε i) + y₀ • LBy (ε i)) *ᵥ vi = fun a => w ⟨i, a⟩ :=
    fun i => pencil_surj (ε i) h _
  choose vs hvs using hs
  refine ⟨fun x => vs x.1 x.2, funext fun ⟨i, a⟩ => ?_⟩
  rw [blockDiagonal'_mulVec]
  exact congrFun (hvs i) a

/-- **`rank ⊕ᵢ L_{ε i}(x₀, y₀) = ∑ ε i`** for `(x₀, y₀) ≠ 0`. -/
theorem rank_block {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    (x₀ • blockDiagonal' (fun i => LBx (ε i) (K := K)) + y₀ • blockDiagonal' (fun i => LBy (ε i))).rank =
      ∑ i, ε i := by
  have htop : LinearMap.range (x₀ • blockDiagonal' (fun i => LBx (ε i) (K := K)) +
      y₀ • blockDiagonal' (fun i => LBy (ε i))).mulVecLin = ⊤ :=
    eq_top_iff.mpr fun w _ => LinearMap.mem_range.mpr (block_surj ε h w)
  show finrank K (LinearMap.range _) = _
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem finrank_ker_block {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    finrank K (LinearMap.ker (x₀ • blockDiagonal' (fun i => LBx (ε i) (K := K)) +
      y₀ • blockDiagonal' (fun i => LBy (ε i))).mulVecLin) = k := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (x₀ • blockDiagonal' (fun i => LBx (ε i) (K := K)) +
      y₀ • blockDiagonal' (fun i => LBy (ε i))).mulVecLin
  have h2 : finrank K (LinearMap.range (x₀ • blockDiagonal' (fun i => LBx (ε i) (K := K)) +
      y₀ • blockDiagonal' (fun i => LBy (ε i))).mulVecLin) = ∑ i, ε i := rank_block ε h
  rw [h2, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at h1
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at h1
  omega

/-- Every covector on the columns of `⊕ᵢ L_{ε i}` is `u₁ L_x + u₂ L_y` (all `ε i ≥ 1`). -/
theorem block_covec_surj (hε : ∀ i, 1 ≤ ε i) (w : (Σ i, Fin (ε i + 1)) → K) :
    ∃ u₁ u₂ : (Σ i, Fin (ε i)) → K,
      u₁ ᵥ* blockDiagonal' (fun i => LBx (ε i)) + u₂ ᵥ* blockDiagonal' (fun i => LBy (ε i)) = w := by
  have hs : ∀ i, ∃ u₁ u₂ : Fin (ε i) → K, u₁ ᵥ* LBx (ε i) + u₂ ᵥ* LBy (ε i) = fun b => w ⟨i, b⟩ :=
    fun i => covec_surj (ε i) (hε i) _
  choose u₁s u₂s hu using hs
  refine ⟨fun x => u₁s x.1 x.2, fun x => u₂s x.1 x.2, funext fun ⟨i, b⟩ => ?_⟩
  rw [Pi.add_apply, vecMul_blockDiagonal', vecMul_blockDiagonal']
  exact congrFun (hu i) b

/-- `L_x v = L_y v = 0` on `⊕ᵢ L_{ε i}` forces `v = 0` (all `ε i ≥ 1`). -/
theorem block_eq_zero_of_mulVec (hε : ∀ i, 1 ≤ ε i) {v : (Σ i, Fin (ε i + 1)) → K}
    (hx : blockDiagonal' (fun i => LBx (ε i)) *ᵥ v = 0) (hy : blockDiagonal' (fun i => LBy (ε i)) *ᵥ v = 0) :
    v = 0 := by
  funext ⟨i, b⟩
  have hxi : LBx (ε i) *ᵥ (fun b => v ⟨i, b⟩) = 0 := funext fun a => by
    have h := blockDiagonal'_mulVec (fun i => LBx (ε i) (K := K)) v i a
    rw [hx] at h
    exact h.symm
  have hyi : LBy (ε i) *ᵥ (fun b => v ⟨i, b⟩) = 0 := funext fun a => by
    have h := blockDiagonal'_mulVec (fun i => LBy (ε i) (K := K)) v i a
    rw [hy] at h
    exact h.symm
  exact congrFun (eq_zero_of_mulVec (ε i) (hε i) hxi hyi) b

/-! ### Block sums padded by zero rows and columns -/

variable (zr z0 : ℕ)

/-- `x₀ P_x + y₀ P_y` for the padded block sum. -/
theorem pencil_padded (x₀ y₀ : K) :
    x₀ • fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) +
        y₀ • fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) =
      fromBlocks (x₀ • blockDiagonal' (fun i => LBx (ε i)) + y₀ • blockDiagonal' (fun i => LBy (ε i))) 0 0
        (0 : Matrix (Fin zr) (Fin z0) K) := by
  rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add]
  simp

/-- **The padded block sum has rank `∑ ε i`** at `(x₀, y₀) ≠ 0`. -/
theorem rank_padded {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    (x₀ • fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) +
        y₀ • fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).rank =
      ∑ i, ε i := by
  rw [pencil_padded, rank_fromBlocks_zero, rank_block ε h]

/-- **The padded block sum has kernel dimension `k + z₀`** at `(x₀, y₀) ≠ 0`. -/
theorem finrank_ker_padded {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    finrank K (LinearMap.ker (x₀ • fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) +
        y₀ • fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).mulVecLin) =
      k + z0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (x₀ • fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) +
        y₀ • fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).mulVecLin
  have h2 : finrank K (LinearMap.range
      (x₀ • fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) +
        y₀ • fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).mulVecLin) =
      ∑ i, ε i := rank_padded ε zr z0 h
  rw [h2, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sigma] at h1
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at h1
  omega

/-- The vectors vanishing on the zero rows. -/
def rowPart : Submodule K ((Σ i, Fin (ε i)) ⊕ Fin zr → K) :=
  LinearMap.ker (LinearMap.funLeft K K (Sum.inr : Fin zr → (Σ i, Fin (ε i)) ⊕ Fin zr))

theorem mem_rowPart {w : (Σ i, Fin (ε i)) ⊕ Fin zr → K} : w ∈ rowPart ε zr ↔ ∀ j, w (Sum.inr j) = 0 := by
  unfold rowPart
  rw [LinearMap.mem_ker]
  constructor
  · intro h j
    exact congrFun h j
  · intro h
    funext j
    exact h j

/-- **The image of the padded block sum** at `(x₀, y₀) ≠ 0` is the space of vectors vanishing on the zero rows. -/
theorem range_padded {x₀ y₀ : K} (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    LinearMap.range (x₀ • fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) +
        y₀ • fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).mulVecLin =
      rowPart ε zr := by
  rw [pencil_padded]
  ext w
  rw [LinearMap.mem_range, mem_rowPart]
  constructor
  · rintro ⟨v, rfl⟩ j
    show (fromBlocks _ 0 0 (0 : Matrix (Fin zr) (Fin z0) K) *ᵥ v) (Sum.inr j) = 0
    rw [fromBlocks_zero_mulVec]
    rfl
  · intro hw
    obtain ⟨v, hv⟩ := block_surj ε h (w ∘ Sum.inl)
    rw [pencil_blockDiagonal'] at hv
    refine ⟨Sum.elim v 0, ?_⟩
    show (fromBlocks _ 0 0 (0 : Matrix (Fin zr) (Fin z0) K) *ᵥ Sum.elim v 0) = w
    rw [fromBlocks_zero_mulVec]
    funext x
    rcases x with x | j
    · show (_ *ᵥ v) x = w (Sum.inl x)
      rw [pencil_blockDiagonal', hv]
      rfl
    · exact (hw j).symm

/-- **The span of all images** `(x P_x + y P_y) v` is the space of vectors vanishing on the zero rows; it has
dimension `∑ ε i`. -/
theorem span_images_padded :
    Submodule.span K (⋃ (x : K) (y : K), Set.range
      (x • fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) +
        y • fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)).mulVecLin) =
      rowPart ε zr := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨x, y, v, rfl⟩ := hw
    rw [SetLike.mem_coe, mem_rowPart]
    intro j
    show ((x • fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) +
        y • fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K)) *ᵥ v)
      (Sum.inr j) = 0
    rw [pencil_padded, fromBlocks_zero_mulVec]
    rfl
  · rw [← range_padded ε zr z0 (x₀ := 1) (y₀ := 0) (Or.inl one_ne_zero)]
    intro w hw
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨0, hw⟩⟩)

theorem finrank_rowPart : finrank K (rowPart (K := K) ε zr) = ∑ i, ε i := by
  rw [← range_padded ε zr 0 (x₀ := 1) (y₀ := 0) (Or.inl one_ne_zero)]
  exact rank_padded ε zr 0 (Or.inl one_ne_zero)

/-- The covectors vanishing on the zero columns. -/
def colPart : Submodule K ((Σ i, Fin (ε i + 1)) ⊕ Fin z0 → K) :=
  LinearMap.ker (LinearMap.funLeft K K (Sum.inr : Fin z0 → (Σ i, Fin (ε i + 1)) ⊕ Fin z0))

theorem mem_colPart {w : (Σ i, Fin (ε i + 1)) ⊕ Fin z0 → K} : w ∈ colPart ε z0 ↔ ∀ j, w (Sum.inr j) = 0 := by
  unfold colPart
  rw [LinearMap.mem_ker]
  constructor
  · intro h j
    exact congrFun h j
  · intro h
    funext j
    exact h j

/-- **Lemma 2.3(3) ingredient**: the covectors `u₁ P_x + u₂ P_y` are exactly those vanishing on the zero columns
(all `ε i ≥ 1`). -/
theorem covec_padded (hε : ∀ i, 1 ≤ ε i) (w : (Σ i, Fin (ε i + 1)) ⊕ Fin z0 → K) :
    (∃ u₁ u₂ : (Σ i, Fin (ε i)) ⊕ Fin zr → K,
      u₁ ᵥ* fromBlocks (blockDiagonal' fun i => LBx (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) +
        u₂ ᵥ* fromBlocks (blockDiagonal' fun i => LBy (ε i)) 0 0 (0 : Matrix (Fin zr) (Fin z0) K) = w) ↔
      w ∈ colPart ε z0 := by
  rw [mem_colPart]
  constructor
  · rintro ⟨u₁, u₂, rfl⟩ j
    rw [vecMul_fromBlocks_zero, vecMul_fromBlocks_zero]
    simp
  · intro hw
    obtain ⟨u₁, u₂, hu⟩ := block_covec_surj ε hε (w ∘ Sum.inl)
    refine ⟨Sum.elim u₁ 0, Sum.elim u₂ 0, ?_⟩
    rw [vecMul_fromBlocks_zero, vecMul_fromBlocks_zero]
    funext x
    rcases x with x | j
    · show (u₁ ᵥ* _) x + (u₂ ᵥ* _) x = w (Sum.inl x)
      rw [← Pi.add_apply, hu]
      rfl
    · show (0 : K) + 0 = w (Sum.inr j)
      rw [add_zero, hw j]

end Block

end KDV.LBlock
