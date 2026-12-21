import KDV.SpecKry
import KDV.KCFMain

/-!
# Lemma 2.2(2), the Krylov-space step: the terminal configuration

At an admissible subspace `X ⊆ K^{r_Q}` (`Krylov.Inv`, `X ⊗ K(x, y) ⊇ 𝒦`) with adapted coordinates
`E₁ T₁ + E₂ T₂ = 1` whose stacked pencil has no injective part (`U (M_X) V = (0; (⊕ L_ε | 0); 0)`):

* `stackedNF_eq`: in the conjugation `C = (V⁻¹ T₁; T₂)` (inverse `(E₁ V | E₂)`), the stacked block of a member is
  `(T₂ P E₁ V; R E₁ V)`, i.e. the stacked pencil `M_X` times `V` (`concl_terminal`, `hst`);
* `term_form`: the `a` rows of the (column-free) injective part become zero rows, so `U M* = ((⊕ L_ε | 0); 0)`;
* `rank_gen_blockL`: the generic `⊕ L_{ε_i}` has rank `r₁ = Σ ε_i`, so `dim ker M* = s − r₁`;
* the Krylov vectors `v ∈ 𝒦 ⊆ X ⊗ K(x, y)` vanish on `S_col` (`T₂ v = 0`), and `v ↦ V⁻¹ T₁ v` maps `𝒦` injectively
  (`E₁ T₁ v = v`) into `ker M*` (`Krylov.pencil_kills_krylov`), so `dim 𝒦 ≤ dim ker M*`;
* `r_{Q_Q} ≤ rank Q_Q(x, y) ≤ dim 𝒦`.
-/

namespace KDV
namespace KryK

open Matrix Module MLNC Krylov

variable {K : Type} [Field K]

/-! ### Generic lemmas -/

theorem rmr {l m n o p q : Type} [Fintype m] [Fintype p] (A : Matrix l m K) (B : Matrix m n K)
    (e₁ : l ≃ o) (e₂ : m ≃ p) (e₃ : n ≃ q) : A.reindex e₁ e₂ * B.reindex e₂ e₃ = (A * B).reindex e₁ e₃ := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem rank_fromRows_zero' {F : Type} [Field F] {m n m₂ : Type} [Fintype m] [Fintype n] [Fintype m₂]
    [DecidableEq m] (X : Matrix m n F) : (Matrix.fromRows X (0 : Matrix m₂ n F)).rank = X.rank := by
  have e1 : Matrix.fromRows X (0 : Matrix m₂ n F) =
      Matrix.fromRows (1 : Matrix m m F) (0 : Matrix m₂ m F) * X := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have e2 : X = Matrix.fromCols (1 : Matrix m m F) (0 : Matrix m m₂ F) * Matrix.fromRows X (0 : Matrix m₂ n F) := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  apply le_antisymm
  · rw [e1]
    exact Matrix.rank_mul_le_right _ _
  · calc X.rank = _ := congrArg Matrix.rank e2
      _ ≤ _ := Matrix.rank_mul_le_right _ _

theorem rank_fromCols_zero' {F : Type} [Field F] {m n n₂ : Type} [Fintype m] [Fintype n] [Fintype n₂]
    [DecidableEq n] (X : Matrix m n F) : (Matrix.fromCols X (0 : Matrix m n₂ F)).rank = X.rank := by
  have e1 : Matrix.fromCols X (0 : Matrix m n₂ F) = X * Matrix.fromCols (1 : Matrix n n F) (0 : Matrix n n₂ F) := by
    rw [Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e2 : X = Matrix.fromCols X (0 : Matrix m n₂ F) * Matrix.fromRows (1 : Matrix n n F) (0 : Matrix n₂ n F) := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  apply le_antisymm
  · rw [e1]
    exact Matrix.rank_mul_le_left _ _
  · calc X.rank = _ := congrArg Matrix.rank e2
      _ ≤ _ := Matrix.rank_mul_le_left _ _

theorem gen_fromCols {m n₁ n₂ : Type} (A₁ B₁ : Matrix m n₁ K) (A₂ B₂ : Matrix m n₂ K) :
    gen (Matrix.fromCols A₁ A₂) (Matrix.fromCols B₁ B₂) = Matrix.fromCols (gen A₁ B₁) (gen A₂ B₂) := by
  ext i (j | j) <;> simp [gen]

/-- **The generic `⊕ L_{ε_i}` has rank `Σ ε_i`.** -/
theorem rank_gen_blockL {k : ℕ} (ε : Fin k → ℕ) :
    (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))).rank =
      Fintype.card (Σ i, Fin (ε i)) := by
  obtain ⟨H, hH⟩ := exists_rightInv_blockL (K := K) ε
  apply le_antisymm (Matrix.rank_le_card_height _)
  have := Matrix.rank_mul_le_left (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))) H
  rw [hH, Matrix.rank_one] at this
  exact this

/-- `Fin a ⊕ (α ⊕ Fin zr) ≃ α ⊕ Fin (a + zr)`: the rows of the injective part join the zero rows. -/
def rowE {α : Type} (a zr : ℕ) : Fin a ⊕ (α ⊕ Fin zr) ≃ α ⊕ Fin (a + zr) where
  toFun
    | .inl i => .inr (finSumFinEquiv (.inl i))
    | .inr (.inl x) => .inl x
    | .inr (.inr z) => .inr (finSumFinEquiv (.inr z))
  invFun
    | .inl x => .inr (.inl x)
    | .inr m => Sum.elim Sum.inl (fun z => Sum.inr (Sum.inr z)) (finSumFinEquiv.symm m)
  left_inv x := by rcases x with i | x | z <;> simp
  right_inv y := by
    rcases y with x | m
    · rfl
    · obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective m
      rcases u with i | z <;> simp

/-- `Fin 0 ⊕ β ≃ β`. -/
def colE0 {β : Type} : Fin 0 ⊕ β ≃ β where
  toFun x := Sum.elim (fun i => i.elim0) id x
  invFun := Sum.inr
  left_inv x := by
    rcases x with i | b
    · exact i.elim0
    · rfl
  right_inv _ := rfl

theorem rowE_symm_inl {α : Type} {a zr : ℕ} (i : Fin a) :
    (rowE (α := α) a zr).symm (Sum.inr (finSumFinEquiv (Sum.inl i))) = Sum.inl i := by
  show Sum.elim Sum.inl (fun z => Sum.inr (Sum.inr z)) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inl]

theorem rowE_symm_inr {α : Type} {a zr : ℕ} (z : Fin zr) :
    (rowE (α := α) a zr).symm (Sum.inr (finSumFinEquiv (Sum.inr z))) = Sum.inr (Sum.inr z) := by
  show Sum.elim Sum.inl (fun z => Sum.inr (Sum.inr z)) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr z))) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inr]

/-- **The terminal form**: without injective columns, `U M V = (0; (⊕ L_ε | 0); 0)` becomes `((⊕ L_ε | 0); 0)`. -/
theorem term_form {m s a zr z0 k : ℕ} {ε : Fin k → ℕ} (BD : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K)
    (M : Matrix (Fin m) (Fin s) K) (eR : Fin m ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr))
    (eC : Fin s ≃ Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)) (A : Matrix (Fin a) (Fin 0) K)
    (h : M.reindex eR eC = Matrix.fromBlocks A 0 0 (Matrix.fromBlocks BD 0 0 0)) :
    M.reindex (eR.trans (rowE a zr)) (eC.trans colE0) =
      Matrix.fromRows (Matrix.fromCols BD (0 : Matrix (Σ i, Fin (ε i)) (Fin z0) K))
        (0 : Matrix (Fin (a + zr)) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K) := by
  have key : ∀ r c, M (eR.symm r) (eC.symm c) = Matrix.fromBlocks A 0 0 (Matrix.fromBlocks BD 0 0 0) r c := by
    intro r c
    rw [← h]
    rfl
  ext i j
  have e : (M.reindex (eR.trans (rowE a zr)) (eC.trans colE0)) i j =
      M (eR.symm ((rowE a zr).symm i)) (eC.symm (Sum.inr j)) := rfl
  rw [e, key]
  rcases i with σ | m
  · rcases j with τ | z <;> rfl
  · obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective m
    rcases u with i | z
    · rw [rowE_symm_inl]
      rfl
    · rw [rowE_symm_inr]
      rcases j with τ | z' <;> rfl

omit [Field K] in
theorem reindex_reindex_trans {α β γ n n' : Type} (e : α ≃ β) (E : β ≃ γ) (F : n ≃ n') (X : Matrix β n K) :
    (X.reindex e.symm (Equiv.refl n)).reindex (e.trans E) F = X.reindex E F := by
  ext i j
  simp [Matrix.reindex_apply]

theorem gen_reindex {m n m' n' : Type} (M₁ M₂ : Matrix m n K) (e : m ≃ m') (f : n ≃ n') :
    gen (M₁.reindex e f) (M₂.reindex e f) = (gen M₁ M₂).reindex e f := by
  simp only [Matrix.reindex_apply]
  exact gen_submatrix M₁ M₂ _ _

/-! ### The conjugation of the terminal configuration -/

variable {rq c' b' : ℕ}

/-- In the conjugation `C = Rw` (rows `S_row ⊕ S_col`) with right inverse `Cl`, the stacked block of `B`. -/
theorem stackedNF_eq {s q : ℕ} (eS : Fin rq ≃ Fin s ⊕ Fin q) (Rw : Matrix (Fin s ⊕ Fin q) (Fin rq) K)
    (Cl : Matrix (Fin rq) (Fin s ⊕ Fin q) K) (h : Rw * Cl = 1) (B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) :
    stackedNF eS (Rw.reindex eS.symm (Equiv.refl _)) B =
      Matrix.fromRows (Rw * B.toBlocks₁₁ * Cl).toBlocks₂₁ (B.toBlocks₂₁ * Cl).toCols₁ := by
  have hCC : Rw.reindex eS.symm (Equiv.refl _) * Cl.reindex (Equiv.refl _) eS.symm = 1 := by
    rw [rmr, h, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  rw [stackedNF, Matrix.inv_eq_right_inv hCC]
  congr 1
  · congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, Equiv.refl_symm, Equiv.refl_apply]
  · congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, Equiv.refl_symm, Equiv.refl_apply]

end KryK
end KDV
