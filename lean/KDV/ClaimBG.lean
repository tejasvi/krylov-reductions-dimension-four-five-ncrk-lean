import KDV.SpecSyzGen
import KDV.LBlock
import KDV.KCFSplitA

/-!
# Claim B and the row vectors of Proposition 3.1 in general form

Let `L(x, y) = x Lx + y Ly = (⊕ L_{ε_i}(x, y) | 0)`.

* `claimB_gen`: `D(t, x, y) = (−L(x, y)ᵀ; t + x B₁ + y B₂)` is injective at every nonzero point. For `(x, y) ≠ 0`,
  `L(x, y)` is onto (`LBlock.block_surj`), so `L(x, y)ᵀ u = 0` forces `u = 0`; for `x = y = 0`, `t u = 0`.
* `rowvec_gen`: if `x W₁ + y W₂` kills `ker L(x, y)` at every point, then `W₁ = C₂ Lx`, `W₂ = C₂ Ly`. The zero
  columns lie in every kernel, so `W₁, W₂` vanish there. On a block `L_ε` the kernel vector
  `(−x)^j y^{ε−j}` (`LBlock.kerVec`) at `y = 1` gives `∑_j (x a_j + b_j)(−x)^j = 0` for all `x`, with `a = W₁`,
  `b = W₂` on the block; over an infinite field the coefficients vanish (`blk_poly`): `a_ε = 0`, `b_0 = 0`,
  `b_{j+1} = a_j`, i.e. `a = c L_x`, `b = c L_y` with `c_j = a_j`.
-/

namespace KDV.ClaimBG

open Matrix Module

variable {K : Type} [Field K]

section Pad

variable {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ)

theorem LpadX_mulVec (v : SyzGen.XI ε z0 → K) (i : Fin m) (a : Fin (ε i)) :
    (Krylov.LpadX (K := K) ε z0 *ᵥ v) ⟨i, a⟩ = v (Sum.inl ⟨i, a.castSucc⟩) := by
  rw [Krylov.LpadX, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero, LBlock.blockDiagonal'_mulVec,
    LBlock.LBx_mulVec]
  rfl

theorem LpadY_mulVec (v : SyzGen.XI ε z0 → K) (i : Fin m) (a : Fin (ε i)) :
    (Krylov.LpadY (K := K) ε z0 *ᵥ v) ⟨i, a⟩ = v (Sum.inl ⟨i, a.succ⟩) := by
  rw [Krylov.LpadY, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero, LBlock.blockDiagonal'_mulVec,
    LBlock.LBy_mulVec]
  rfl

/-- `L(x, y) (v, 0) = (⊕ L_{ε_i}(x, y)) v`. -/
theorem Lpad_mulVec_inl (x y : K) (v : (Σ i, Fin (ε i + 1)) → K) :
    (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) *ᵥ Sum.elim v 0 =
      (x • Matrix.blockDiagonal' (fun i => LBx (ε i) (K := K)) +
        y • Matrix.blockDiagonal' (fun i => LBy (ε i) (K := K))) *ᵥ v := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Krylov.LpadX, Krylov.LpadY, Matrix.fromCols_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero]

theorem vecMul_LpadX_inl (u : SyzGen.YI ε → K) (i : Fin m) (j : Fin (ε i + 1)) :
    (u ᵥ* Krylov.LpadX (K := K) ε z0) (Sum.inl ⟨i, j⟩) = ((fun k => u ⟨i, k⟩) ᵥ* LBx (ε i)) j := by
  rw [Krylov.LpadX, Matrix.vecMul_fromCols, Sum.elim_inl, LBlock.vecMul_blockDiagonal']

theorem vecMul_LpadY_inl (u : SyzGen.YI ε → K) (i : Fin m) (j : Fin (ε i + 1)) :
    (u ᵥ* Krylov.LpadY (K := K) ε z0) (Sum.inl ⟨i, j⟩) = ((fun k => u ⟨i, k⟩) ᵥ* LBy (ε i)) j := by
  rw [Krylov.LpadY, Matrix.vecMul_fromCols, Sum.elim_inl, LBlock.vecMul_blockDiagonal']

theorem vecMul_LpadX_inr (u : SyzGen.YI ε → K) (j : Fin z0) :
    (u ᵥ* Krylov.LpadX (K := K) ε z0) (Sum.inr j) = 0 := by
  rw [Krylov.LpadX, Matrix.vecMul_fromCols, Sum.elim_inr, Matrix.vecMul_zero]
  rfl

theorem vecMul_LpadY_inr (u : SyzGen.YI ε → K) (j : Fin z0) :
    (u ᵥ* Krylov.LpadY (K := K) ε z0) (Sum.inr j) = 0 := by
  rw [Krylov.LpadY, Matrix.vecMul_fromCols, Sum.elim_inr, Matrix.vecMul_zero]
  rfl

end Pad

/-! ### `c L_x`, `c L_y` -/

section LB

variable {ε : ℕ}

theorem vecMul_LBx_castSucc (c : Fin ε → K) (k : Fin ε) : (c ᵥ* LBx ε) k.castSucc = c k := by
  simp only [Matrix.vecMul, dotProduct, LBx, Fin.val_castSucc]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have : ¬ (k : ℕ) = j := fun h => hj (Fin.ext h.symm)
    simp [this]
  · simp

theorem vecMul_LBx_last (c : Fin ε → K) : (c ᵥ* LBx ε) (Fin.last ε) = 0 := by
  simp only [Matrix.vecMul, dotProduct, LBx, Fin.val_last]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : ¬ ε = (j : ℕ) := by have := j.isLt; omega
  simp [this]

theorem vecMul_LBy_succ (c : Fin ε → K) (k : Fin ε) : (c ᵥ* LBy ε) k.succ = c k := by
  simp only [Matrix.vecMul, dotProduct, LBy, Fin.val_succ]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have : ¬ (k : ℕ) = j := fun h => hj (Fin.ext h.symm)
    simp [this]
  · simp

theorem vecMul_LBy_zero (c : Fin ε → K) : (c ᵥ* LBy ε) 0 = 0 := by
  simp only [Matrix.vecMul, dotProduct, LBy]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp

end LB

/-! ### Claim B -/

/-- **Claim B** in general form (`stmt_claimB_gen`). -/
theorem claimB_gen : SyzGen.stmt_claimB_gen := by
  intro K _ m ε z0 _ B₁ B₂ t x y hne u v huv
  have h : SyzGen.DcircG ε z0 B₁ B₂ t x y *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  suffices hw : u - v = 0 from sub_eq_zero.mp hw
  rw [SyzGen.DcircG, Matrix.fromRows_mulVec] at h
  have hA := congrArg (fun f => f ∘ Sum.inl) h
  have hB := congrArg (fun f => f ∘ Sum.inr) h
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.zero_comp] at hA hB
  by_cases hxy : x ≠ 0 ∨ y ≠ 0
  · have hT : (u - v) ᵥ* (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) = 0 := by
      rw [← Matrix.mulVec_transpose, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul]
      rw [Matrix.neg_mulVec, neg_eq_zero] at hA
      exact hA
    funext i
    obtain ⟨w, hw⟩ := LBlock.block_surj ε hxy (Pi.single i 1)
    have e : (u - v) ⬝ᵥ ((x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) *ᵥ Sum.elim w 0) =
        (u - v) i := by
      rw [Lpad_mulVec_inl, hw, dotProduct_single, mul_one]
    rw [← e, Matrix.dotProduct_mulVec, hT, zero_dotProduct, Pi.zero_apply]
  · have hx : x = 0 := by by_contra h'; exact hxy (Or.inl h')
    have hy : y = 0 := by by_contra h'; exact hxy (Or.inr h')
    have ht : t ≠ 0 := by
      rcases hne with h' | h' | h'
      · exact h'
      · exact absurd hx h'
      · exact absurd hy h'
    subst hx hy
    simp only [zero_smul, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hB
    exact (smul_eq_zero.mp hB).resolve_left ht

/-! ### Row vectors -/

theorem blk_poly [Infinite K] {ε : ℕ} (a b : Fin (ε + 1) → K)
    (h : ∀ l : K, ∑ j : Fin (ε + 1), (l * a j + b j) * (-l) ^ (j : ℕ) = 0) :
    a (Fin.last ε) = 0 ∧ b 0 = 0 ∧ ∀ k : Fin ε, b k.succ = a k.castSucc := by
  set p : Polynomial K := ∑ j : Fin (ε + 1), (Polynomial.C (a j * (-1) ^ (j : ℕ)) * Polynomial.X ^ ((j : ℕ) + 1) +
    Polynomial.C (b j * (-1) ^ (j : ℕ)) * Polynomial.X ^ (j : ℕ)) with hp
  have hp0 : p = 0 := Polynomial.funext fun l => by
    rw [Polynomial.eval_zero, ← h l, hp, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [neg_pow]
    ring
  have hc : ∀ n, (∑ j : Fin (ε + 1), (if n = (j : ℕ) + 1 then a j * (-1) ^ (j : ℕ) else 0)) +
      (∑ j : Fin (ε + 1), (if n = (j : ℕ) then b j * (-1) ^ (j : ℕ) else 0)) = 0 := by
    intro n
    have := congrArg (fun q : Polynomial K => q.coeff n) hp0
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [← Finset.sum_add_distrib]
    exact this
  have hpow : ∀ n : ℕ, ((-1 : K) ^ n) ≠ 0 := fun n => pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)
  refine ⟨?_, ?_, fun k => ?_⟩
  · have h1 := hc (ε + 1)
    rw [KCFSplit.sum_ite_single _ _ (Fin.last ε) (by simp) (fun j hj => Fin.ext (by simp at hj ⊢; omega)),
      KCFSplit.sum_ite_none _ _ (fun j hj => by have := j.isLt; omega), add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hpow _)
  · have h1 := hc 0
    rw [KCFSplit.sum_ite_none _ _ (fun j hj => by omega),
      KCFSplit.sum_ite_single _ _ 0 (by simp) (fun j hj => Fin.ext (by rw [← hj]; simp)), zero_add] at h1
    simpa using h1
  · have h1 := hc ((k : ℕ) + 1)
    rw [KCFSplit.sum_ite_single _ _ k.castSucc (by simp) (fun j hj => Fin.ext (by simp at hj ⊢; omega)),
      KCFSplit.sum_ite_single _ _ k.succ (by simp) (fun j hj => Fin.ext (by simp at hj ⊢; omega))] at h1
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ] at h1
    have h2 : (-1 : K) ^ (k : ℕ) * (a k.castSucc - b k.succ) = 0 := by linear_combination h1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (hpow _))).symm

section Rowvec

variable {m : ℕ} {ε : Fin m → ℕ} {z0 : ℕ}

/-- The kernel vector of `L(l, 1)` supported on block `i`. -/
noncomputable def kv (ε : Fin m → ℕ) (z0 : ℕ) (i : Fin m) (l : K) : SyzGen.XI ε z0 → K :=
  Sum.elim (fun p : Σ i', Fin (ε i' + 1) => (Pi.single i (1 : K) : Fin m → K) p.1 * LBlock.kerVec (ε p.1) l 1 p.2) 0

theorem L_kv (i : Fin m) (l : K) :
    (l • Krylov.LpadX (K := K) ε z0 + (1 : K) • Krylov.LpadY (K := K) ε z0) *ᵥ kv ε z0 i l = 0 := by
  funext q
  rcases q with ⟨i', a⟩
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LpadX_mulVec,
    LpadY_mulVec, kv, Sum.elim_inl, LBlock.kerVec, Fin.val_castSucc, Fin.val_succ, one_pow, mul_one, one_mul,
    Pi.zero_apply]
  ring

theorem mulVec_kv {ι : Type} [Fintype ι] (W : Matrix ι (SyzGen.XI ε z0) K) (r : ι) (i : Fin m) (l : K) :
    (W *ᵥ kv ε z0 i l) r = ∑ b : Fin (ε i + 1), W r (Sum.inl ⟨i, b⟩) * (-l) ^ (b : ℕ) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, kv, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [LBlock.kerVec]
  · intro i' _ hi'
    simp [Pi.single_eq_of_ne hi']
  · simp

theorem L_single_inr (x y : K) (j : Fin z0) :
    (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) *ᵥ Pi.single (Sum.inr j) 1 = 0 := by
  funext q
  simp [Matrix.mulVec_single, Krylov.LpadX, Krylov.LpadY]

end Rowvec

/-- **Row vectors** in general form (`stmt_rowvec_gen`). -/
theorem rowvec_gen : SyzGen.stmt_rowvec_gen := by
  intro K _ _ m ε z0 _ ι _ W₁ W₂ h
  have hz1 : ∀ r j, W₁ r (Sum.inr j) = 0 := by
    intro r j
    have := congrFun (h 1 0 _ (L_single_inr 1 0 j)) r
    simpa [Matrix.mulVec_single] using this
  have hz2 : ∀ r j, W₂ r (Sum.inr j) = 0 := by
    intro r j
    have := congrFun (h 0 1 _ (L_single_inr 0 1 j)) r
    simpa [Matrix.mulVec_single] using this
  have hblk : ∀ r i, W₁ r (Sum.inl ⟨i, Fin.last (ε i)⟩) = 0 ∧ W₂ r (Sum.inl ⟨i, 0⟩) = 0 ∧
      ∀ k : Fin (ε i), W₂ r (Sum.inl ⟨i, k.succ⟩) = W₁ r (Sum.inl ⟨i, k.castSucc⟩) := by
    intro r i
    refine blk_poly (fun b => W₁ r (Sum.inl ⟨i, b⟩)) (fun b => W₂ r (Sum.inl ⟨i, b⟩)) fun l => ?_
    have h1 := congrFun (h l 1 _ (L_kv i l)) r
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulVec_kv, mulVec_kv, Pi.zero_apply, Finset.mul_sum, ← Finset.sum_add_distrib] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  let C₂ : Matrix ι (SyzGen.YI ε) K := Matrix.of fun r q => W₁ r (Sum.inl ⟨q.1, q.2.castSucc⟩)
  refine ⟨C₂, ?_, ?_⟩
  · refine Matrix.ext fun r p => ?_
    rw [show (C₂ * Krylov.LpadX (K := K) ε z0) r p = (C₂ r ᵥ* Krylov.LpadX (K := K) ε z0) p from rfl]
    rcases p with ⟨i, j⟩ | j
    · rw [vecMul_LpadX_inl]
      induction j using Fin.lastCases with
      | last => rw [vecMul_LBx_last]; exact (hblk r i).1
      | cast k => exact (vecMul_LBx_castSucc (fun k => C₂ r ⟨i, k⟩) k).symm
    · rw [vecMul_LpadX_inr]
      exact hz1 r j
  · refine Matrix.ext fun r p => ?_
    rw [show (C₂ * Krylov.LpadY (K := K) ε z0) r p = (C₂ r ᵥ* Krylov.LpadY (K := K) ε z0) p from rfl]
    rcases p with ⟨i, j⟩ | j
    · rw [vecMul_LpadY_inl]
      induction j using Fin.cases with
      | zero => rw [vecMul_LBy_zero]; exact (hblk r i).2.1
      | succ k => exact ((hblk r i).2.2 k).trans (vecMul_LBy_succ (fun k => C₂ r ⟨i, k⟩) k).symm
    · rw [vecMul_LpadY_inr]
      exact hz2 r j

end KDV.ClaimBG
