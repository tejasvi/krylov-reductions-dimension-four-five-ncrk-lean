import KDV.KrylovX
import KDV.LBlock

/-!
# The block counts of a terminal Krylov configuration

For a terminal configuration `T` (`KrylovTerminal`) with right-singular blocks `L_{ε_i}` (`i < m₁ = T.k`) and `z₀`
zero columns, let `m₁⁽¹⁾ = #{i : ε_i = 1}`, `r₁ = ∑ ε_i` and `s = ∑ (ε_i + 1) + z₀`. Then

* `card_X`: `s = r₁ + m₁ + z₀`; `m1one_le`: `m₁⁽¹⁾ ≤ m₁`; `r1_eq_of_m1one_eq`: `m₁⁽¹⁾ = m₁ → r₁ = m₁`;
* `rQQ_le`: `r_{Q_Q} ≤ m₁⁽¹⁾ + z₀`. The `Q_Q`-block of `t A + x B₁ + y B₂` is `ΞX (x Q*₁ + y Q*₂)`, and
  `(⊕ L_ε | 0)(x, y) (x Q*₁ + y Q*₂) = 0` says that each pair of columns of `(Q*₁, Q*₂)`, restricted to the block
  `L_{ε_i}`, is a kernel sequence of degree `1` (`blk_facts`). It vanishes when `ε_i ≥ 2` (`blk_zero`) and is
  `((0, c), (−c, 0))` when `ε_i = 1`, so `x Q*₁ + y Q*₂ = E N` with `E` having `m₁⁽¹⁾ + z₀` columns
  (`rank_QQ_le`).
-/

namespace KDV.StageE4

open Matrix Module KDV.Krylov

variable {K : Type} [Field K]

/-! ### Counting -/

theorem card_X' {k : ℕ} (ε : Fin k → ℕ) (z0 : ℕ) :
    Fintype.card ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) = Fintype.card (Σ i, Fin (ε i)) + k + z0 := by
  simp [Fintype.card_sigma, Finset.sum_add_distrib]

theorem m1one_le' {k : ℕ} (ε : Fin k → ℕ) : Fintype.card {i // ε i = 1} ≤ k :=
  (Fintype.card_subtype_le _).trans (Fintype.card_fin k).le

theorem r1_eq_of_m1one_eq' {k : ℕ} (ε : Fin k → ℕ) (h : Fintype.card {i // ε i = 1} = k) :
    Fintype.card (Σ i, Fin (ε i)) = k := by
  have hall : ∀ i, ε i = 1 := by
    intro i
    by_contra hne
    have := Fintype.card_subtype_lt (p := fun i => ε i = 1) hne
    rw [Fintype.card_fin] at this
    omega
  simp [Fintype.card_sigma, hall]

/-! ### The blocks of `Q*` -/

section Blocks

variable {k z0 b' : ℕ} (ε : Fin k → ℕ)

theorem LpadX_mul_apply (Q : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Fin b') K) (i : Fin k) (a : Fin (ε i))
    (j : Fin b') : (LpadX (K := K) ε z0 * Q) ⟨i, a⟩ j = (LBx (ε i) *ᵥ fun c => Q (Sum.inl ⟨i, c⟩) j) a := by
  show (LpadX (K := K) ε z0 *ᵥ fun r => Q r j) ⟨i, a⟩ = _
  rw [LpadX, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero, LBlock.blockDiagonal'_mulVec]
  rfl

theorem LpadY_mul_apply (Q : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Fin b') K) (i : Fin k) (a : Fin (ε i))
    (j : Fin b') : (LpadY (K := K) ε z0 * Q) ⟨i, a⟩ j = (LBy (ε i) *ᵥ fun c => Q (Sum.inl ⟨i, c⟩) j) a := by
  show (LpadY (K := K) ε z0 *ᵥ fun r => Q r j) ⟨i, a⟩ = _
  rw [LpadY, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero, LBlock.blockDiagonal'_mulVec]
  rfl

variable {ε}

/-- The degree-`1` kernel-sequence equations on each block. -/
theorem blk_facts {Q₁ Q₂ : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Fin b') K}
    (h1 : LpadX (K := K) ε z0 * Q₁ = 0) (h2 : LpadY (K := K) ε z0 * Q₂ = 0)
    (h3 : LpadX (K := K) ε z0 * Q₂ + LpadY (K := K) ε z0 * Q₁ = 0) :
    (∀ i (a : Fin (ε i)) j, Q₁ (Sum.inl ⟨i, a.castSucc⟩) j = 0) ∧
      (∀ i (a : Fin (ε i)) j, Q₂ (Sum.inl ⟨i, a.succ⟩) j = 0) ∧
      (∀ i (a : Fin (ε i)) j, Q₁ (Sum.inl ⟨i, a.succ⟩) j + Q₂ (Sum.inl ⟨i, a.castSucc⟩) j = 0) := by
  refine ⟨fun i a j => ?_, fun i a j => ?_, fun i a j => ?_⟩
  · have := congrFun (congrFun h1 ⟨i, a⟩) j
    rw [LpadX_mul_apply, LBlock.LBx_mulVec] at this
    exact this
  · have := congrFun (congrFun h2 ⟨i, a⟩) j
    rw [LpadY_mul_apply, LBlock.LBy_mulVec] at this
    exact this
  · have := congrFun (congrFun h3 ⟨i, a⟩) j
    rw [Matrix.add_apply, LpadX_mul_apply, LpadY_mul_apply, LBlock.LBx_mulVec, LBlock.LBy_mulVec] at this
    rw [add_comm]
    exact this

/-- On a block with `ε_i ≥ 2` both `Q*₁` and `Q*₂` vanish. -/
theorem blk_zero {Q₁ Q₂ : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Fin b') K}
    (hA : ∀ i (a : Fin (ε i)) j, Q₁ (Sum.inl ⟨i, a.castSucc⟩) j = 0)
    (hB : ∀ i (a : Fin (ε i)) j, Q₂ (Sum.inl ⟨i, a.succ⟩) j = 0)
    (hC : ∀ i (a : Fin (ε i)) j, Q₁ (Sum.inl ⟨i, a.succ⟩) j + Q₂ (Sum.inl ⟨i, a.castSucc⟩) j = 0)
    (i : Fin k) (hi : 2 ≤ ε i) (c : Fin (ε i + 1)) (j : Fin b') :
    Q₁ (Sum.inl ⟨i, c⟩) j = 0 ∧ Q₂ (Sum.inl ⟨i, c⟩) j = 0 := by
  have hc := c.isLt
  constructor
  · by_cases h : (c : ℕ) < ε i
    · have e : c = (⟨c, h⟩ : Fin (ε i)).castSucc := Fin.ext rfl
      rw [e]
      exact hA i _ j
    · have e : c = (⟨ε i - 1, by omega⟩ : Fin (ε i)).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
      have e2 : (⟨ε i - 1, by omega⟩ : Fin (ε i)).castSucc = (⟨ε i - 2, by omega⟩ : Fin (ε i)).succ :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      have h1 := hC i ⟨ε i - 1, by omega⟩ j
      rw [e2, hB, add_zero] at h1
      rw [e]
      exact h1
  · by_cases h : 1 ≤ (c : ℕ)
    · have e : c = (⟨c - 1, by omega⟩ : Fin (ε i)).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [e]
      exact hB i _ j
    · have e : c = (⟨0, by omega⟩ : Fin (ε i)).castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
      have e2 : (⟨0, by omega⟩ : Fin (ε i)).succ = (⟨1, by omega⟩ : Fin (ε i)).castSucc := Fin.ext (by simp)
      have h1 := hC i ⟨0, by omega⟩ j
      rw [e2, hA, zero_add] at h1
      rw [e]
      exact h1

/-- **`r_{Q_Q} ≤ m₁⁽¹⁾ + z₀`** for a single `Q_Q`-block. -/
theorem rank_QQ_le (hε : ∀ i, 1 ≤ ε i) {Q₁ Q₂ : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Fin b') K}
    (h1 : LpadX (K := K) ε z0 * Q₁ = 0) (h2 : LpadY (K := K) ε z0 * Q₂ = 0)
    (h3 : LpadX (K := K) ε z0 * Q₂ + LpadY (K := K) ε z0 * Q₁ = 0) (x y : K) :
    (x • Q₁ + y • Q₂).rank ≤ Fintype.card {i // ε i = 1} + z0 := by
  obtain ⟨hA, hB, hC⟩ := blk_facts h1 h2 h3
  let E₁ : Matrix (Σ i, Fin (ε i + 1)) {i // ε i = 1} K :=
    fun r i' => if r.1 = i'.1 then (if (r.2 : ℕ) = 0 then -y else x) else 0
  let N₁ : Matrix {i // ε i = 1} (Fin b') K :=
    fun i' j => Q₁ (Sum.inl ⟨i'.1, ⟨1, by have := i'.2; omega⟩⟩) j
  have h1 : (x • Q₁ + y • Q₂).toRows₁ = E₁ * N₁ := by
    ext ⟨i, a⟩ j
    simp only [Matrix.toRows₁, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply]
    by_cases hi : ε i = 1
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · have ha := a.isLt
        by_cases ha0 : (a : ℕ) = 0
        · have e : a = (⟨0, by omega⟩ : Fin (ε i)).castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
          have e1 : (⟨0, by omega⟩ : Fin (ε i)).succ = ⟨1, by omega⟩ := Fin.ext (by simp)
          have h4 := hC i ⟨0, by omega⟩ j
          rw [e1, ← e] at h4
          have h5 : Q₂ (Sum.inl ⟨i, a⟩) j = -Q₁ (Sum.inl ⟨i, ⟨1, by omega⟩⟩) j := by
            rw [eq_neg_iff_add_eq_zero, add_comm]
            exact h4
          have h6 : Q₁ (Sum.inl ⟨i, a⟩) j = 0 := by
            rw [e]
            exact hA i _ j
          simp only [E₁, N₁, ↓reduceIte, ha0, h5, h6]
          ring
        · have e : a = (⟨0, by omega⟩ : Fin (ε i)).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
          have e1 : (⟨1, by omega⟩ : Fin (ε i + 1)) = a := Fin.ext (by show 1 = (a : ℕ); omega)
          have h6 : Q₂ (Sum.inl ⟨i, a⟩) j = 0 := by
            rw [e]
            exact hB i _ j
          simp only [E₁, N₁, ↓reduceIte, ha0, h6, e1]
          ring
      · intro i' _ hne
        have : i ≠ i'.1 := fun h => hne (Subtype.ext h.symm)
        simp only [E₁, this, ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hi2 : 2 ≤ ε i := by have := hε i; omega
      obtain ⟨z1, z2⟩ := blk_zero hA hB hC i hi2 a j
      rw [z1, z2, mul_zero, mul_zero, add_zero]
      refine (Finset.sum_eq_zero fun i' _ => ?_).symm
      have : i ≠ i'.1 := fun h => hi (h ▸ i'.2)
      simp only [E₁, this, ↓reduceIte, zero_mul]
  have hM : x • Q₁ + y • Q₂ = Matrix.fromBlocks E₁ 0 0 1 * Matrix.fromRows N₁ (x • Q₁ + y • Q₂).toRows₂ := by
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero, Matrix.zero_mul, zero_add, Matrix.one_mul,
      ← h1, Matrix.fromRows_toRows]
  rw [hM]
  calc (Matrix.fromBlocks E₁ 0 0 1 * Matrix.fromRows N₁ (x • Q₁ + y • Q₂).toRows₂).rank
        ≤ (Matrix.fromBlocks E₁ 0 0 1).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card ({i // ε i = 1} ⊕ Fin z0) := Matrix.rank_le_card_width _
    _ = Fintype.card {i // ε i = 1} + z0 := by rw [Fintype.card_sum, Fintype.card_fin]

end Blocks

/-! ### The terminal configuration -/

section Terminal

variable {rq c' b' : ℕ} {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

/-- `s = r₁ + m₁ + z₀`. -/
theorem card_X {S : Setup Q'} (T : KrylovTerminal S) :
    Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) = Fintype.card (Σ i, Fin (T.ε i)) + T.k + T.z0 :=
  card_X' T.ε T.z0

/-- `m₁⁽¹⁾ ≤ m₁`. -/
theorem m1one_le {S : Setup Q'} (T : KrylovTerminal S) : Fintype.card {i // T.ε i = 1} ≤ T.k :=
  m1one_le' T.ε

/-- `m₁⁽¹⁾ = m₁ → r₁ = m₁`. -/
theorem r1_eq_of_m1one_eq {S : Setup Q'} (T : KrylovTerminal S) (h : Fintype.card {i // T.ε i = 1} = T.k) :
    Fintype.card (Σ i, Fin (T.ε i)) = T.k :=
  r1_eq_of_m1one_eq' T.ε h

/-- **`r_{Q_Q} ≤ m₁⁽¹⁾ + z₀`**. -/
theorem rQQ_le (S : Setup Q') (T : KrylovTerminal S) :
    sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' (Q' : Set _)) ≤
      Fintype.card {i // T.ε i = 1} + T.z0 := by
  apply csSup_le (Set.Nonempty.image _ ⟨0, Q'.zero_mem⟩)
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨t, x, y, rfl⟩ := S.hspan Y hY
  have e : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂ = T.ΞX * (x • T.Qst₁ + y • T.Qst₂) := by
    have hadd : ∀ M N : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K,
        (M + N).toBlocks₁₂ = M.toBlocks₁₂ + N.toBlocks₁₂ := fun M N => rfl
    have hsmul : ∀ (a : K) (M : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K),
        (a • M).toBlocks₁₂ = a • M.toBlocks₁₂ := fun a M => rfl
    rw [hadd, hadd, hsmul, hsmul, hsmul, T.hQ₁, T.hQ₂, Aq,
      Matrix.toBlocks_fromBlocks₁₂, smul_zero, zero_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  show (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂.rank ≤ _
  rw [e]
  exact (Matrix.rank_mul_le_right _ _).trans (rank_QQ_le T.hε T.hLQ.1 T.hLQ.2.1 T.hLQ.2.2 x y)

end Terminal

end KDV.StageE4
