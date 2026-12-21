import KDV.StageR
import KDV.SpecSyz

/-!
# The explicit terminal data of a Krylov stage when `ε ≡ 1` and `z₀ = 0`

Let `N` normalize the pair space `W` and `T` be a terminal configuration of `Q' = Φ(W)` with all right-singular
blocks `L₁` and no zero columns. With `n = r₁ = m₁` (`card_Y`), the columns of the blocks in the order
`(x-columns, y-columns)` (`colX`) and their rows (`rowY`), the padded form becomes `(x I  y I)` (`Lpad_reindex`),
the block identity `Q(t w₀ + x w₁ + y w₂) F_b = F_r M(t, x, y)` restricts to
`Q(t w₀ + x w₁ + y w₂) F_x = F_r' Q°(t, x, y)` (`Mt_reindex`), and when `R₀ ΞY` has full column rank, completing it
to a basis (`Residual.extend_basis`) gives `Wr` with `Wr R(t w₀ + x w₁ + y w₂) F_r' = (R°(t, x, y); 0)`
(`explicit_of`).
-/

namespace KDV
namespace StageN

open Matrix Module MLNC Krylov

variable {K : Type} [Field K]

section Lpad

variable {k : ℕ} (ε : Fin k → ℕ)

theorem blockDiagonal'_LBx_apply (i : Fin k) (a : Fin (ε i)) (i' : Fin k) (b : Fin (ε i' + 1)) :
    (Matrix.blockDiagonal' fun j => (LBx (ε j) : Matrix _ _ K)) ⟨i, a⟩ ⟨i', b⟩ =
      if i = i' ∧ b.val = a.val then 1 else 0 := by
  by_cases h : i = i'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq]
    simp [LBx]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [h]

theorem blockDiagonal'_LBy_apply (i : Fin k) (a : Fin (ε i)) (i' : Fin k) (b : Fin (ε i' + 1)) :
    (Matrix.blockDiagonal' fun j => (LBy (ε j) : Matrix _ _ K)) ⟨i, a⟩ ⟨i', b⟩ =
      if i = i' ∧ b.val = a.val + 1 then 1 else 0 := by
  by_cases h : i = i'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq]
    simp [LBy]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [h]

end Lpad

section Explicit

variable {rq c' b' : ℕ} {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)} {S : Setup Q'}
  (T : KrylovTerminal S)

/-- The columns of the blocks `L₁`, `x`-columns first. -/
def colX {n : ℕ} (e : Fin T.k ≃ Fin n) : Fin n ⊕ Fin n → (Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0
  | Sum.inl j => Sum.inl ⟨e.symm j, ⟨0, by omega⟩⟩
  | Sum.inr j => Sum.inl ⟨e.symm j, ⟨1, by have := T.hε (e.symm j); omega⟩⟩

/-- The rows of the blocks `L₁`. -/
def rowY {n : ℕ} (e : Fin T.k ≃ Fin n) : Fin n → Σ i, Fin (T.ε i) :=
  fun j => ⟨e.symm j, ⟨0, by have := T.hε (e.symm j); omega⟩⟩

variable {T}

theorem colX_injective {n : ℕ} (e : Fin T.k ≃ Fin n) : Function.Injective (colX T e) := by
  rintro (j | j) (j' | j') h <;> simp only [colX, Sum.inl.injEq, Sigma.mk.inj_iff] at h
  · exact congrArg Sum.inl (e.symm.injective h.1)
  · exfalso
    have := (Fin.heq_ext_iff (by rw [h.1])).mp h.2
    simp at this
  · exfalso
    have := (Fin.heq_ext_iff (by rw [h.1])).mp h.2
    simp at this
  · exact congrArg Sum.inr (e.symm.injective h.1)

theorem rowY_injective {n : ℕ} (e : Fin T.k ≃ Fin n) : Function.Injective (rowY T e) := by
  intro j j' h
  simp only [rowY, Sigma.mk.inj_iff] at h
  exact e.symm.injective h.1

theorem card_Y (hε1 : ∀ i, T.ε i = 1) : Fintype.card (Σ i, Fin (T.ε i)) = T.k := by
  rw [Fintype.card_sigma]
  simp [hε1]

theorem colX_bijective (hε1 : ∀ i, T.ε i = 1) (hz0 : T.z0 = 0) {n : ℕ} (e : Fin T.k ≃ Fin n) :
    Function.Bijective (colX T e) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨colX_injective e, ?_⟩
  have hn := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_fin] at hn
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fin, hz0]
  simp [hε1]
  omega

theorem rowY_bijective (hε1 : ∀ i, T.ε i = 1) {n : ℕ} (e : Fin T.k ≃ Fin n) : Function.Bijective (rowY T e) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨rowY_injective e, ?_⟩
  have hn := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_fin] at hn
  rw [Fintype.card_fin, card_Y hε1]
  omega

/-- **The padded form in the reordered bases**: `(⊕ L₁)(x, y) = (x I  y I)`. -/
theorem Lpad_reindex {n : ℕ} (e : Fin T.k ≃ Fin n) (x y : K) :
    (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0).submatrix (rowY T e) (colX T e) =
      Matrix.fromCols (x • (1 : Matrix (Fin n) (Fin n) K)) (y • 1) := by
  ext j c
  rcases c with c | c
  · simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, LpadX, LpadY, rowY, colX,
      Matrix.fromCols_apply_inl, blockDiagonal'_LBx_apply, blockDiagonal'_LBy_apply, Matrix.one_apply,
      e.symm.injective.eq_iff]
    by_cases h : j = c <;> simp [h]
  · simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, LpadX, LpadY, rowY, colX,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, blockDiagonal'_LBx_apply, blockDiagonal'_LBy_apply,
      Matrix.one_apply, e.symm.injective.eq_iff]
    by_cases h : j = c <;> simp [h]

/-- **The terminal block in the reordered bases**: the first `s = 2n` columns of `M(t, x, y)` are `Q°(t, x, y)`. -/
theorem Mt_reindex {n : ℕ} (e : Fin T.k ≃ Fin n) (eX : Fin n ⊕ Fin n ≃ (Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0)
    (heX : ∀ c, eX c = colX T e c) (eY : Fin n ≃ Σ i, Fin (T.ε i)) (heY : ∀ j, eY j = rowY T e j) (t x y : K) :
    (Mt T t x y).submatrix (Equiv.sumCongr eX eY) (fun c => Sum.inl (eX c)) =
      Syz.Qcirc (T.Pst₁.submatrix eX eX) (T.Pst₂.submatrix eX eX) t x y := by
  ext r c
  rcases r with a | j
  · simp only [Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl, Mt, Matrix.fromBlocks_apply₁₁,
      Syz.Qcirc, Matrix.fromRows_apply_inl, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      eX.injective.eq_iff]
    ring
  · have h := congrFun (congrFun (Lpad_reindex (K := K) e x y) j) c
    simp only [Matrix.submatrix_apply] at h
    simp only [Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inr, Mt, Matrix.fromBlocks_apply₂₁,
      Syz.Qcirc, Matrix.fromRows_apply_inr, heX, heY]
    exact h

end Explicit

end StageN
end KDV
