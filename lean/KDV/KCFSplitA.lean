import KDV.SpecK
import KDV.LBlock

/-!
# Kernel sequences of a pencil and the block `L_ε`

For a pencil `x M₁ + y M₂` (arbitrary index types) a *kernel sequence* of degree `d` (`IsKS`) is
`w₀, …, w_d` with `M₁ w₀ = 0`, `M₂ w_j + M₁ w_{j+1} = 0` and `M₂ w_d = 0`: the coefficients of a homogeneous
polynomial kernel vector `∑_j x^{d−j} y^j w_j`. The block-Toeplitz matrix `toepG d M₁ M₂` (equal to `toep` on
`Fin` indices) has the row blocks `M₁ w₀`, `M₂ w_j + M₁ w_{j+1}`, `M₂ w_d` (`toepG_mulVec_eq_iff`), so its kernel
is the space of kernel sequences (`toepG_ker_iff`).

* `isKS_of_mul`: kernel sequences of `U M V` give kernel sequences `V w` of `M` when `U` has a left inverse.
* `isKS_snoc`: appending a zero term raises the degree (multiplication by `x`).
* `isKS_rev`: kernel sequences of `(−M₂, M₁)` reversed with alternating signs are kernel sequences of `(M₁, M₂)`.
* `LKS_eq_zero`: `L_ε` has no nonzero kernel sequence of degree `< ε`; hence `toepG d L_x L_y` for `ε = d + 1`
  (a square system) is surjective (`L_surj`).
-/

namespace KDV
namespace KCFSplit

open Matrix Module

variable {K : Type} [Field K]

/-- The block-Toeplitz matrix of a pencil, for arbitrary index types. -/
def toepG {m n : Type} (d : ℕ) (M₁ M₂ : Matrix m n K) : Matrix (Fin (d + 2) × m) (Fin (d + 1) × n) K :=
  Matrix.of fun p q =>
    if p.1.val = q.1.val then M₁ p.2 q.2 else if p.1.val = q.1.val + 1 then M₂ p.2 q.2 else 0

theorem toep_eq_toepG {m s : ℕ} (d : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin s) K) : toep d M₁ M₂ = toepG d M₁ M₂ := rfl

/-- The sequence of blocks of a vector indexed by `Fin (d + 1) × n`. -/
def sq {n : Type} {d : ℕ} (v : Fin (d + 1) × n → K) : Fin (d + 1) → n → K := fun j b => v (j, b)

/-- **Kernel sequences** of degree `d` of the pencil `x M₁ + y M₂`. -/
def IsKS {m n : Type} [Fintype n] (M₁ M₂ : Matrix m n K) {d : ℕ} (w : Fin (d + 1) → n → K) : Prop :=
  M₁ *ᵥ w 0 = 0 ∧ (∀ j : Fin d, M₂ *ᵥ w j.castSucc + M₁ *ᵥ w j.succ = 0) ∧ M₂ *ᵥ w (Fin.last d) = 0

theorem sum_ite_single {n : ℕ} {β : Type} [AddCommMonoid β] (f : Fin n → β) (P : Fin n → Prop)
    [DecidablePred P] (j₀ : Fin n) (h₀ : P j₀) (h : ∀ j, P j → j = j₀) :
    (∑ j : Fin n, if P j then f j else 0) = f j₀ := by
  rw [Finset.sum_eq_single j₀]
  · rw [ite_eq_left h₀]
  · intro j _ hj
    rw [ite_eq_right fun hP => hj (h j hP)]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

theorem sum_ite_none {n : ℕ} {β : Type} [AddCommMonoid β] (f : Fin n → β) (P : Fin n → Prop)
    [DecidablePred P] (h : ∀ j, ¬ P j) : (∑ j : Fin n, if P j then f j else 0) = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (h j)]

section Toep

variable {m n : Type} [Fintype n] (d : ℕ) (M₁ M₂ : Matrix m n K)

theorem toepG_mulVec (v : Fin (d + 1) × n → K) (i : Fin (d + 2)) (a : m) :
    (toepG d M₁ M₂ *ᵥ v) (i, a) = (∑ j : Fin (d + 1), if i.val = j.val then (M₁ *ᵥ sq v j) a else 0) +
      ∑ j : Fin (d + 1), if i.val = j.val + 1 then (M₂ *ᵥ sq v j) a else 0 := by
  rw [← Finset.sum_add_distrib]
  simp only [Matrix.mulVec, dotProduct, toepG, Matrix.of_apply, Fintype.sum_prod_type, sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i.val = j.val
  · simp [h1]
  · by_cases h2 : i.val = j.val + 1
    · simp [h2]
    · simp [h1, h2]

theorem toepG_row0 (v : Fin (d + 1) × n → K) (a : m) : (toepG d M₁ M₂ *ᵥ v) (0, a) = (M₁ *ᵥ sq v 0) a := by
  have h0 : ∀ j : Fin (d + 1), (0 : Fin (d + 2)).val = j.val → j = 0 := by
    intro j hj
    rcases Fin.eq_zero_or_eq_succ j with h | ⟨j', rfl⟩
    · exact h
    · simp at hj
  rw [toepG_mulVec, sum_ite_single _ _ 0 (by simp) h0, sum_ite_none _ _ (fun j hj => by simp at hj), add_zero]

theorem toepG_rowMid (v : Fin (d + 1) × n → K) (k : Fin d) (a : m) :
    (toepG d M₁ M₂ *ᵥ v) (k.succ.castSucc, a) = (M₂ *ᵥ sq v k.castSucc + M₁ *ᵥ sq v k.succ) a := by
  rw [toepG_mulVec, sum_ite_single _ _ k.succ (by simp) (fun j hj => Fin.ext (by simp at hj ⊢; omega)),
    sum_ite_single _ _ k.castSucc (by simp) (fun j hj => Fin.ext (by simp at hj ⊢; omega)), Pi.add_apply,
    add_comm]

theorem toepG_rowLast (v : Fin (d + 1) × n → K) (a : m) :
    (toepG d M₁ M₂ *ᵥ v) (Fin.last (d + 1), a) = (M₂ *ᵥ sq v (Fin.last d)) a := by
  rw [toepG_mulVec, sum_ite_none _ _ (fun j hj => by simp at hj; omega),
    sum_ite_single _ _ (Fin.last d) (by simp) (fun j hj => Fin.ext (by simp at hj ⊢; omega)), zero_add]

/-- The row blocks of `toepG d M₁ M₂ v`. -/
theorem toepG_mulVec_eq_iff (v : Fin (d + 1) × n → K) (c : Fin (d + 2) × m → K) :
    toepG d M₁ M₂ *ᵥ v = c ↔ M₁ *ᵥ sq v 0 = sq c 0 ∧
      (∀ k : Fin d, M₂ *ᵥ sq v k.castSucc + M₁ *ᵥ sq v k.succ = sq c k.succ.castSucc) ∧
      M₂ *ᵥ sq v (Fin.last d) = sq c (Fin.last (d + 1)) := by
  constructor
  · intro h
    refine ⟨funext fun a => ?_, fun k => funext fun a => ?_, funext fun a => ?_⟩
    · have e := congrFun h (0, a)
      rw [toepG_row0] at e
      exact e
    · have e := congrFun h (k.succ.castSucc, a)
      rw [toepG_rowMid] at e
      exact e
    · have e := congrFun h (Fin.last (d + 1), a)
      rw [toepG_rowLast] at e
      exact e
  · rintro ⟨h0, hm, hl⟩
    funext p
    obtain ⟨i, a⟩ := p
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rw [toepG_row0]
      exact congrFun h0 a
    · induction i' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, toepG_rowLast]
        exact congrFun hl a
      | cast k =>
        rw [Fin.succ_castSucc, toepG_rowMid]
        exact congrFun (hm k) a

theorem toepG_ker_iff (v : Fin (d + 1) × n → K) : toepG d M₁ M₂ *ᵥ v = 0 ↔ IsKS M₁ M₂ (sq v) :=
  toepG_mulVec_eq_iff d M₁ M₂ v 0

end Toep

/-! ### Operations on kernel sequences -/

/-- Kernel sequences of `U M V` give kernel sequences of `M` when `U` has a left inverse. -/
theorem isKS_of_mul {m n m₀ n₀ : Type} [Fintype m] [Fintype n] [Fintype m₀] [Fintype n₀] [DecidableEq m]
    {M₁ M₂ : Matrix m n K} (U : Matrix m₀ m K) (V : Matrix n n₀ K) {Ul : Matrix m m₀ K} (hU : Ul * U = 1)
    {d : ℕ} {w : Fin (d + 1) → n₀ → K} (h : IsKS (U * M₁ * V) (U * M₂ * V) w) :
    IsKS M₁ M₂ (fun j => V *ᵥ w j) := by
  have e : ∀ (M : Matrix m n K) (x : n₀ → K), M *ᵥ (V *ᵥ x) = Ul *ᵥ ((U * M * V) *ᵥ x) := by
    intro M x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  obtain ⟨h0, hm, hl⟩ := h
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [e, h0, Matrix.mulVec_zero]
  · rw [e, e, ← Matrix.mulVec_add, hm j, Matrix.mulVec_zero]
  · rw [e, hl, Matrix.mulVec_zero]

/-- Appending a zero term (multiplication by `x`). -/
theorem isKS_snoc {m n : Type} [Fintype n] {M₁ M₂ : Matrix m n K} {d : ℕ} {w : Fin (d + 1) → n → K}
    (h : IsKS M₁ M₂ w) : IsKS M₁ M₂ (Fin.snoc w 0 : Fin (d + 2) → n → K) := by
  obtain ⟨h0, hm, hl⟩ := h
  refine ⟨?_, fun j => ?_, ?_⟩
  · have e : (Fin.snoc w 0 : Fin (d + 2) → n → K) 0 = w 0 := by
      rw [show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl, Fin.snoc_castSucc]
    rw [e]
    exact h0
  · induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Matrix.mulVec_zero, add_zero]
      exact hl
    | cast k =>
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hm k
  · rw [Fin.snoc_last, Matrix.mulVec_zero]

/-- Reversal with alternating signs: `(−M₂, M₁)` to `(M₁, M₂)`. -/
theorem isKS_rev {m n : Type} [Fintype n] {M₁ M₂ : Matrix m n K} {d : ℕ} {z : Fin (d + 1) → n → K}
    (h : IsKS (-M₂) M₁ z) : IsKS M₁ M₂ (fun k => ((-1 : K) ^ (k : ℕ)) • z k.rev) := by
  obtain ⟨h0, hm, hl⟩ := h
  refine ⟨?_, fun k => ?_, ?_⟩
  · simp only [Fin.val_zero, pow_zero, one_smul, Fin.rev_zero]
    exact hl
  · have e := hm k.rev
    rw [Matrix.neg_mulVec, ← sub_eq_add_neg, sub_eq_zero] at e
    simp only [Matrix.mulVec_smul, Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ, Fin.val_castSucc]
    rw [← e, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  · simp only [Matrix.mulVec_smul, Fin.rev_last]
    rw [Matrix.neg_mulVec, neg_eq_zero] at h0
    rw [h0, smul_zero]

/-! ### The block `L_ε` -/

/-- **`L_ε` has no nonzero kernel sequence of degree `< ε`.** -/
theorem LKS_eq_zero {ε d : ℕ} (hd : d < ε) {u : Fin (d + 1) → Fin (ε + 1) → K}
    (h : IsKS (LBx ε) (LBy ε) u) : u = 0 := by
  obtain ⟨h0, hm, hl⟩ := h
  have e0 : ∀ i : Fin ε, u 0 i.castSucc = 0 := fun i => by
    have := congrFun h0 i
    rwa [LBlock.LBx_mulVec] at this
  have em : ∀ (k : Fin d) (i : Fin ε), u k.castSucc i.succ + u k.succ i.castSucc = 0 := fun k i => by
    have := congrFun (hm k) i
    rwa [Pi.add_apply, LBlock.LBx_mulVec, LBlock.LBy_mulVec] at this
  have el : ∀ i : Fin ε, u (Fin.last d) i.succ = 0 := fun i => by
    have := congrFun hl i
    rwa [LBlock.LBy_mulVec] at this
  have fwd : ∀ (j : ℕ) (hj : j < d + 1) (c : Fin (ε + 1)), c.val + j < ε → u ⟨j, hj⟩ c = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj c hc
      have := e0 ⟨c.val, by omega⟩
      exact this
    | succ j ih =>
      intro hj c hc
      have h1 := em ⟨j, by omega⟩ ⟨c.val, by omega⟩
      have h2 := ih (by omega) ⟨c.val + 1, by omega⟩ (by simp only; omega)
      have e1 : (⟨j, by omega⟩ : Fin d).castSucc = (⟨j, by omega⟩ : Fin (d + 1)) := rfl
      have e2 : (⟨c.val, by omega⟩ : Fin ε).succ = (⟨c.val + 1, by omega⟩ : Fin (ε + 1)) := rfl
      rw [e1, e2, h2, zero_add] at h1
      exact h1
  have bwd : ∀ (k : ℕ) (hk : k ≤ d) (c : Fin (ε + 1)), k + 1 ≤ c.val → u ⟨d - k, by omega⟩ c = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk c hc
      have := el ⟨c.val - 1, by omega⟩
      have e1 : (⟨c.val - 1, by omega⟩ : Fin ε).succ = c := Fin.ext (by simp; omega)
      rw [e1] at this
      exact this
    | succ k ih =>
      intro hk c hc
      have h1 := em ⟨d - (k + 1), by omega⟩ ⟨c.val - 1, by omega⟩
      have h2 := ih (by omega) ⟨c.val - 1, by omega⟩ (by simp only; omega)
      have e1 : (⟨d - (k + 1), by omega⟩ : Fin d).succ = (⟨d - k, by omega⟩ : Fin (d + 1)) :=
        Fin.ext (by simp; omega)
      have e2 : (⟨c.val - 1, by omega⟩ : Fin ε).castSucc = (⟨c.val - 1, by omega⟩ : Fin (ε + 1)) := rfl
      have e3 : (⟨c.val - 1, by omega⟩ : Fin ε).succ = c := Fin.ext (by simp; omega)
      rw [e1, e2, e3, h2, add_zero] at h1
      exact h1
  funext j c
  by_cases hjc : c.val + j.val < ε
  · exact fwd j.val j.isLt c hjc
  · have := bwd (d - j.val) (by omega) c (by omega)
    have e : (⟨d - (d - j.val), by omega⟩ : Fin (d + 1)) = j := Fin.ext (by simp; omega)
    rw [e] at this
    exact this

/-- For `ε = d + 1` the system `toepG d L_x L_y u = c` is solvable. -/
theorem L_surj (d : ℕ) : Function.Surjective (toepG d (LBx (d + 1)) (LBy (d + 1)) : Matrix _ _ K).mulVec := by
  have hinj : Function.Injective (toepG d (LBx (d + 1)) (LBy (d + 1)) : Matrix _ _ K).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h : IsKS (LBx (d + 1)) (LBy (d + 1)) (sq v) := (toepG_ker_iff d _ _ v).mp hv
    have h0 := LKS_eq_zero (Nat.lt_succ_self d) h
    funext p
    exact congrFun (congrFun h0 p.1) p.2
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    ring)).mp hinj
  exact hsurj

end KCFSplit
end KDV
