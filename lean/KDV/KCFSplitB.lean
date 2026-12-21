import KDV.KCFSplitA

/-!
# Lifting kernel sequences and decoupling `L_ε` from the rest of a pencil

Let `ε = d + 1` and consider the pencil `P = (L_ε D; 0 Â)` (`P_j = (L_j D_j; 0 Â_j)`).

* `lift`: if `P` has no nonzero kernel sequence of degree `d`, neither has `Â`. Given a kernel sequence `w` of `Â`,
  the square system `toepG d L_x L_y u = −toepG d D₁ D₂ w` is solvable (`L_surj`), and `(u, w)` is a kernel sequence
  of `P`.
* `decouple`: if `Â` has no nonzero kernel sequence of degree `d − 1`, then `L_x Y + X Â₁ = D₁` and
  `L_y Y + X Â₂ = D₂` have a solution. The rows of `Y` are forced by `X`, and the consistency conditions
  `X_{k+1} Â₁ − X_k Â₂ = D₁_{k+1} − D₂_k` say that `X` (as a vector) is mapped to the right-hand side by the
  transpose of `toepG (d − 1) (−Â₂) Â₁`, which is surjective because `toepG (d − 1) (−Â₂) Â₁` is injective
  (`isKS_rev`).
-/

namespace KDV
namespace KCFSplit

open Matrix Module

variable {K : Type} [Field K]

theorem LBx_mul {n : Type} {ε : ℕ} (Y : Matrix (Fin (ε + 1)) n K) (i : Fin ε) (b : n) :
    (LBx (K := K) ε * Y) i b = Y i.castSucc b := by
  show (LBx ε *ᵥ fun c => Y c b) i = _
  rw [LBlock.LBx_mulVec]

theorem LBy_mul {n : Type} {ε : ℕ} (Y : Matrix (Fin (ε + 1)) n K) (i : Fin ε) (b : n) :
    (LBy (K := K) ε * Y) i b = Y i.succ b := by
  show (LBy ε *ᵥ fun c => Y c b) i = _
  rw [LBlock.LBy_mulVec]

/-- The columns of `ξ · toepG d N₁ N₂`. -/
theorem toepG_vecMul {m n : Type} [Fintype m] (d : ℕ) (N₁ N₂ : Matrix m n K) (ξ : Fin (d + 2) × m → K)
    (j : Fin (d + 1)) (b : n) :
    (ξ ᵥ* toepG d N₁ N₂) (j, b) = (sq ξ j.castSucc ᵥ* N₁ + sq ξ j.succ ᵥ* N₂) b := by
  have e : (ξ ᵥ* toepG d N₁ N₂) (j, b) = (∑ i : Fin (d + 2), if i.val = j.val then (sq ξ i ᵥ* N₁) b else 0) +
      ∑ i : Fin (d + 2), if i.val = j.val + 1 then (sq ξ i ᵥ* N₂) b else 0 := by
    rw [← Finset.sum_add_distrib]
    simp only [Matrix.vecMul, dotProduct, toepG, Matrix.of_apply, Fintype.sum_prod_type, sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i.val = j.val
    · simp [h1]
    · by_cases h2 : i.val = j.val + 1
      · simp [h2]
      · simp [h1, h2]
  rw [e, sum_ite_single _ _ j.castSucc (by simp) (fun i hi => Fin.ext (by simp at hi ⊢; omega)),
    sum_ite_single _ _ j.succ (by simp) (fun i hi => Fin.ext (by simp at hi ⊢; omega)), Pi.add_apply]

/-- **Decoupling** `L_ε` (`ε = d + 1`) from `Â`. -/
theorem decouple {m' s' : ℕ} (d : ℕ) (A₁ A₂ : Matrix (Fin m') (Fin s') K)
    (hA : ∀ d' : ℕ, d' + 1 = d → ∀ w : Fin (d' + 1) → Fin s' → K, IsKS A₁ A₂ w → w = 0)
    (D₁ D₂ : Matrix (Fin (d + 1)) (Fin s') K) :
    ∃ (X : Matrix (Fin (d + 1)) (Fin m') K) (Y : Matrix (Fin (d + 2)) (Fin s') K),
      LBx (d + 1) * Y + X * A₁ = D₁ ∧ LBy (d + 1) * Y + X * A₂ = D₂ := by
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin (d + 1)) (Fin m') K, ∀ k : Fin d,
      X k.succ ᵥ* A₁ - X k.castSucc ᵥ* A₂ = D₁ k.succ - D₂ k.castSucc := by
    rcases d with _ | d'
    · exact ⟨0, fun k => k.elim0⟩
    · have hinj : Function.Injective (toepG d' (-A₂) A₁).mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro z hz
        have h1 : IsKS (-A₂) A₁ (sq z) := (toepG_ker_iff d' _ _ z).mp hz
        have h2 := hA d' rfl _ (isKS_rev h1)
        funext p
        have h3 := congrFun (congrFun h2 p.1.rev) p.2
        simp only [Fin.rev_rev, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h3
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        · exact h
      have hrank : (toepG d' (-A₂) A₁).rank = Fintype.card (Fin (d' + 1) × Fin s') := by
        rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
      have hsurj : Function.Surjective (toepG d' (-A₂) A₁)ᵀ.mulVec := by
        rw [Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_transpose, hrank]
      obtain ⟨ξ, hξ⟩ := hsurj (fun p => D₁ p.1.succ p.2 - D₂ p.1.castSucc p.2)
      refine ⟨sq ξ, fun k => funext fun b => ?_⟩
      have h1 := congrFun hξ (k, b)
      rw [Matrix.mulVec_transpose, toepG_vecMul, Matrix.vecMul_neg] at h1
      simp only [Pi.add_apply, Pi.neg_apply] at h1
      simp only [Pi.sub_apply]
      linear_combination h1
  let Y : Matrix (Fin (d + 2)) (Fin s') K := Matrix.of fun c b =>
    if h : c.val < d + 1 then D₁ ⟨c.val, h⟩ b - (X ⟨c.val, h⟩ ᵥ* A₁) b
    else D₂ (Fin.last d) b - (X (Fin.last d) ᵥ* A₂) b
  refine ⟨X, Y, Matrix.ext fun i b => ?_, Matrix.ext fun i b => ?_⟩
  · rw [Matrix.add_apply, LBx_mul]
    have hY : Y i.castSucc b = D₁ i b - (X * A₁) i b := by
      simp only [Y, Matrix.of_apply]
      rw [dite_eq_left (by simp; omega)]
      rfl
    rw [hY, sub_add_cancel]
  · rw [Matrix.add_apply, LBy_mul]
    induction i using Fin.lastCases with
    | last =>
      have hY : Y (Fin.last d).succ b = D₂ (Fin.last d) b - (X * A₂) (Fin.last d) b := by
        simp only [Y, Matrix.of_apply]
        rw [dite_eq_right (by simp)]
        rfl
      rw [hY, sub_add_cancel]
    | cast k =>
      have hY : Y k.castSucc.succ b = D₁ k.succ b - (X * A₁) k.succ b := by
        simp only [Y, Matrix.of_apply]
        rw [dite_eq_left (by simp)]
        rfl
      rw [hY]
      have h1 := congrFun (hX k) b
      simp only [Pi.sub_apply] at h1
      change D₁ k.succ b - (X k.succ ᵥ* A₁) b + (X k.castSucc ᵥ* A₂) b = D₂ k.castSucc b
      linear_combination -h1

theorem fromBlocks_mulVec_elim {l m n o : Type} [Fintype n] [Fintype o] (A : Matrix l n K) (B : Matrix l o K)
    (C : Matrix m n K) (D : Matrix m o K) (x : n → K) (y : o → K) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem elim_eq_zero {m n : Type} {f : m → K} {g : n → K} (hf : f = 0) (hg : g = 0) : Sum.elim f g = 0 := by
  subst hf hg
  funext x
  rcases x with x | x <;> rfl

/-- **Lifting**: if `(L_ε D; 0 Â)` (`ε = d + 1`) has no nonzero kernel sequence of degree `d`, neither has `Â`. -/
theorem lift {m' s' : ℕ} (d : ℕ) (D₁ D₂ : Matrix (Fin (d + 1)) (Fin s') K) (A₁ A₂ : Matrix (Fin m') (Fin s') K)
    (hP : ∀ z : Fin (d + 1) → (Fin (d + 2) ⊕ Fin s' → K),
      IsKS (Matrix.fromBlocks (LBx (d + 1)) D₁ 0 A₁) (Matrix.fromBlocks (LBy (d + 1)) D₂ 0 A₂) z → z = 0)
    (w : Fin (d + 1) → Fin s' → K) (hw : IsKS A₁ A₂ w) : w = 0 := by
  let w' : Fin (d + 1) × Fin s' → K := fun p => w p.1 p.2
  obtain ⟨u, hu⟩ := L_surj (K := K) d (-(toepG d D₁ D₂ *ᵥ w'))
  obtain ⟨hu0, hum, hul⟩ := (toepG_mulVec_eq_iff d _ _ u _).mp hu
  obtain ⟨hD0, hDm, hDl⟩ := (toepG_mulVec_eq_iff d D₁ D₂ w' _).mp rfl
  have hw' : sq w' = w := rfl
  rw [hw'] at hD0 hDm hDl
  obtain ⟨hw0, hwm, hwl⟩ := hw
  have hz : IsKS (Matrix.fromBlocks (LBx (d + 1)) D₁ 0 A₁) (Matrix.fromBlocks (LBy (d + 1)) D₂ 0 A₂)
      (fun j => Sum.elim (sq u j) (w j)) := by
    refine ⟨?_, fun k => ?_, ?_⟩
    · rw [fromBlocks_mulVec_elim, Matrix.zero_mulVec, zero_add]
      refine elim_eq_zero (funext fun a => ?_) hw0
      have h1 := congrFun hu0 a
      have h2 := congrFun hD0 a
      simp only [Pi.add_apply, Pi.zero_apply]
      simp only [sq, Pi.neg_apply] at h1 h2
      linear_combination h1 + h2
    · rw [fromBlocks_mulVec_elim, fromBlocks_mulVec_elim, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add,
        zero_add]
      funext x
      rcases x with a | a
      · have h1 := congrFun (hum k) a
        have h2 := congrFun (hDm k) a
        simp only [Pi.add_apply, Pi.zero_apply, Sum.elim_inl]
        simp only [sq, Pi.add_apply, Pi.neg_apply] at h1 h2
        linear_combination h1 + h2
      · simp only [Pi.add_apply, Pi.zero_apply, Sum.elim_inr]
        exact congrFun (hwm k) a
    · rw [fromBlocks_mulVec_elim, Matrix.zero_mulVec, zero_add]
      refine elim_eq_zero (funext fun a => ?_) hwl
      have h1 := congrFun hul a
      have h2 := congrFun hDl a
      simp only [Pi.add_apply, Pi.zero_apply]
      simp only [sq, Pi.neg_apply] at h1 h2
      linear_combination h1 + h2
  have h := hP _ hz
  funext j b
  exact congrFun (congrFun h j) (Sum.inr b)

end KCFSplit
end KDV
