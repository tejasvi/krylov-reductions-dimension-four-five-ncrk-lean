import KDV.Krylov

/-!
# Lemma 2.2(1): the explicit terminal configuration of the Krylov loop

For a normalized standalone space `Q'` with a `Setup` (members `t A + x B₁ + y B₂`), the Krylov loop terminates at
an admissible `X ⊆ K^{r_Q}` whose stacked pencil is `⊕ L_ε ⊕ 0` in suitable bases. In those bases
(`KrylovTerminal`):

* `ΞX` is a basis of `X` (`s = Σ (ε_i + 1) + z₀` columns: the columns of the blocks `L_ε` and the zero columns);
* `ΞY` spans the `r₁ = Σ ε_i` rows of the blocks `L_ε` (pulled back to `K^{r_Q} ⊕ K^{c'}`);
* `(ΞX ⊕ 0 | ΞY)` has a left inverse `Λ`;
* on the columns `X`, `B_i = (P_i Q_i; R_i 0)` acts as `(P_i ΞX; R_i ΞX) = (ΞX; 0) P*_i + ΞY L_i`, with `L_1, L_2`
  the `x`- and `y`-parts of `(⊕ L_ε | 0)` (`hX₁`, `hX₂`);
* `Q_i = ΞX Q*_i` (`hQ₁`, `hQ₂`) and `(⊕ L_ε | 0) Q_Q* = 0` identically in `(x, y)` (`hLQ`);
* `r_{Q_Q} + r₁ ≤ s` (`hrQQ`).

This is the block form `Q₁₂ = (t I_s + P*, Q_Q*; (⊕ L_ε | 0), 0)` of Lemma 2.2(1). `exists_terminal` runs the
loop.
-/

namespace KDV
namespace Krylov

open Matrix Module MLNC

variable {K : Type} [Field K] {rq c' b' : ℕ}

/-- The `x`-part of the padded right-singular pencil `(⊕ L_ε | 0)`. -/
def LpadX {k : ℕ} (ε : Fin k → ℕ) (z0 : ℕ) : Matrix (Σ i, Fin (ε i)) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K :=
  Matrix.fromCols (Matrix.blockDiagonal' fun i => LBx (ε i)) 0

/-- The `y`-part of the padded right-singular pencil `(⊕ L_ε | 0)`. -/
def LpadY {k : ℕ} (ε : Fin k → ℕ) (z0 : ℕ) : Matrix (Σ i, Fin (ε i)) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K :=
  Matrix.fromCols (Matrix.blockDiagonal' fun i => LBy (ε i)) 0

variable {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

/-- **The terminal configuration of the Krylov loop** (Lemma 2.2(1)). -/
structure KrylovTerminal (S : Setup Q') where
  k : ℕ
  ε : Fin k → ℕ
  z0 : ℕ
  hε : ∀ i, 1 ≤ ε i
  ΞX : Matrix (Fin rq) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K
  ΞY : Matrix (Fin rq ⊕ Fin c') (Σ i, Fin (ε i)) K
  Λ : Matrix (((Σ i, Fin (ε i + 1)) ⊕ Fin z0) ⊕ (Σ i, Fin (ε i))) (Fin rq ⊕ Fin c') K
  hΛ : Λ * Matrix.fromCols (Matrix.fromRows ΞX 0) ΞY = 1
  Pst₁ : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K
  Pst₂ : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K
  Qst₁ : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Fin b') K
  Qst₂ : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Fin b') K
  hX₁ : Matrix.fromRows (S.B₁.toBlocks₁₁ * ΞX) (S.B₁.toBlocks₂₁ * ΞX) =
    Matrix.fromRows ΞX 0 * Pst₁ + ΞY * LpadX (K := K) ε z0
  hX₂ : Matrix.fromRows (S.B₂.toBlocks₁₁ * ΞX) (S.B₂.toBlocks₂₁ * ΞX) =
    Matrix.fromRows ΞX 0 * Pst₂ + ΞY * LpadY (K := K) ε z0
  hQ₁ : S.B₁.toBlocks₁₂ = ΞX * Qst₁
  hQ₂ : S.B₂.toBlocks₁₂ = ΞX * Qst₂
  hLQ : LpadX (K := K) ε z0 * Qst₁ = 0 ∧ LpadY (K := K) ε z0 * Qst₂ = 0 ∧
    LpadX (K := K) ε z0 * Qst₂ + LpadY (K := K) ε z0 * Qst₁ = 0
  hrQQ : sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' Q') +
    Fintype.card (Σ i, Fin (ε i)) ≤ Fintype.card ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)

/-! ### Auxiliary identities -/

theorem gen_mul_gen {l m n : Type} [Fintype m] (M₁ M₂ : Matrix l m K) (N₁ N₂ : Matrix m n K)
    (h : gen M₁ M₂ * gen N₁ N₂ = 0) : M₁ * N₁ = 0 ∧ M₂ * N₂ = 0 ∧ M₁ * N₂ + M₂ * N₁ = 0 := by
  have hP : genP M₁ M₂ * genP N₁ N₂ = 0 := by
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (congrFun h i) j
    rw [gen_eq_map, gen_eq_map, ← Matrix.map_mul] at h1
    exact (IsFractionRing.injective (MvPolynomial (Fin 2) K) (GF K)) (by simpa using h1)
  have e : ∀ pt : Fin 2 → K, (pt 0 • M₁ + pt 1 • M₂) * (pt 0 • N₁ + pt 1 • N₂) = 0 := by
    intro pt
    have := congrArg (fun Z => Z.map (MvPolynomial.eval pt)) hP
    simp only [Matrix.map_mul, eval_genP, Matrix.map_zero _ (map_zero _)] at this
    exact this
  have e10 := e ![1, 0]
  have e01 := e ![0, 1]
  have e11 := e ![1, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero, zero_add] at e10 e01 e11
  refine ⟨e10, e01, ?_⟩
  calc M₁ * N₂ + M₂ * N₁ = (M₁ + M₂) * (N₁ + N₂) - M₁ * N₁ - M₂ * N₂ := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        abel
    _ = 0 := by rw [e11, e10, e01, sub_zero, sub_zero]

/-- With an empty first block of column indices, products can be read off the second block. -/
theorem mul_reindex_empty {m n s : Type} [Fintype s] {ι : Type} [Fintype ι] (e : s ≃ Fin 0 ⊕ ι)
    (A : Matrix m s K) (Z : Matrix s n K) :
    A * Z = A.submatrix id (fun j => e.symm (Sum.inr j)) * Z.submatrix (fun j => e.symm (Sum.inr j)) id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  simp

theorem sub_rows_mul {l m n o : Type} [Fintype m] (M : Matrix l m K) (N : Matrix m n K) (f : o → l) :
    (M * N).submatrix f id = M.submatrix f id * N := by
  ext i j
  rfl

theorem sub_cols_mul {l m n o : Type} [Fintype m] (M : Matrix l m K) (N : Matrix m n K) (f : o → n) :
    (M * N).submatrix id f = M * N.submatrix id f := by
  ext i j
  rfl

/-- The selection of the `L`-rows. -/
def Sel {m a zr k : ℕ} {ε : Fin k → ℕ} (eR : Fin m ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)) :
    Matrix (Fin m) (Σ i, Fin (ε i)) K :=
  (Matrix.fromRows (0 : Matrix (Fin a) (Σ i, Fin (ε i)) K)
    (Matrix.fromRows (1 : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i)) K) 0)).submatrix eR id

theorem Sel_transpose_mul {m a zr k : ℕ} {ε : Fin k → ℕ} (eR : Fin m ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)) :
    (Sel (K := K) eR)ᵀ * Sel (K := K) eR = 1 := by
  unfold Sel
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.transpose_fromRows, Matrix.transpose_fromRows,
    Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows]
  simp

/-- The block form gives `U M_i V = Sel · (⊕ L_ε | 0)` on the non-injective columns. -/
theorem block_cols {m s a zr z0 k : ℕ} {ε : Fin k → ℕ} {eR : Fin m ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {N : Matrix (Fin m) (Fin s) K}
    {A' : Matrix (Fin a) (Fin 0) K} {BD : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K}
    (h : N.reindex eR eC = Matrix.fromBlocks A' 0 0 (Matrix.fromBlocks BD 0 0 0)) :
    N.submatrix id (fun j => eC.symm (Sum.inr j)) = Sel (K := K) eR * Matrix.fromCols BD 0 := by
  have hN : N = (N.reindex eR eC).submatrix eR eC := by
    ext i j
    simp
  rw [hN, h, Sel, ← sub_rows_mul, Matrix.fromRows_mul, Matrix.fromRows_mul, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.one_mul]
  ext i j
  simp only [Matrix.submatrix_apply, id, Equiv.apply_symm_apply]
  rcases eR i with x | (σ | z) <;> rcases j with τ | z' <;> rfl

end Krylov
end KDV
