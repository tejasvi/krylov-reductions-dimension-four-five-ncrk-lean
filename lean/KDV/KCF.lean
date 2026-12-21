import KDV.SpecK
import KDV.ResidualLA
import Mathlib.Data.Matrix.PEquiv

/-!
# The Kronecker reduction of the singular part of a pencil (`H_KCF'` by induction on the number of columns)

Two pencils `(M₁, M₂)` and `(N₁, N₂)` are strictly equivalent (`SE`) if `N_t = P M_t Q` with `P`, `Q` invertible.
`KCFOf M₁ M₂` says that the pencil is strictly equivalent to the canonical pencil
`A_t ⊕ (⊕_i L_{ε_i}) ⊕ 0_{0 × z₀}` (`canon`), with `ε_i ≥ 1` and `x₀ A₁ + y₀ A₂` of full column rank at some point.

`kcfOf_all` proves `KCFOf` for every pencil over an infinite field, by strong induction on the number `s` of columns:

* if the pencil has a nonzero polynomial kernel vector, let `ε` be its minimal degree;
  * `ε = 0`: a common kernel vector exists, and the common kernel `W ≠ 0` splits off as zero columns
    (`M_t (E₂ | E₁) = (M_t E₂ | 0)` in adapted coordinates for `W`); recurse on `M_t E₂` (`s − dim W` columns);
  * `ε ≥ 1`: the pencil is strictly equivalent to `L_ε ⊕ Â` (`stmt_kcf_split`); recurse on `Â`
    (`s − ε − 1` columns) and prepend the block `L_ε` (`canon_cons`);
* otherwise the pencil has full column rank at some point (`stmt_kcf_gen`) and is its own injective part.

`kcf'_of` converts `KCFOf` to the shape of `H_KCF'` (`P`, `Q` give the row and column equivalences and invertible
`U`, `V`), and `kcf_of'` specializes to algebraically closed (hence infinite) fields.
-/

namespace KDV.KCF

open Matrix Module

variable {K : Type} [Field K]

/-! ### Strict equivalence -/

/-- Strict equivalence of pencils: `N_t = P M_t Q` (`t = 1, 2`) with `P`, `Q` invertible. -/
def SE {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq ι'] [DecidableEq κ'] (M₁ M₂ : Matrix ι κ K) (N₁ N₂ : Matrix ι' κ' K) : Prop :=
  ∃ (P : Matrix ι' ι K) (P' : Matrix ι ι' K) (Q : Matrix κ κ' K) (Q' : Matrix κ' κ K),
    P * P' = 1 ∧ P' * P = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧ P * M₁ * Q = N₁ ∧ P * M₂ * Q = N₂

section SE

variable {ι κ ι' κ' ι'' κ'' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype ι'']
  [Fintype κ''] [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq ι'']
  [DecidableEq κ'']

theorem SE.refl (M₁ M₂ : Matrix ι κ K) : SE M₁ M₂ M₁ M₂ :=
  ⟨1, 1, 1, 1, Matrix.mul_one 1, Matrix.mul_one 1, Matrix.mul_one 1, Matrix.mul_one 1, by simp, by simp⟩

theorem SE.trans {M₁ M₂ : Matrix ι κ K} {N₁ N₂ : Matrix ι' κ' K} {O₁ O₂ : Matrix ι'' κ'' K}
    (h : SE M₁ M₂ N₁ N₂) (h' : SE N₁ N₂ O₁ O₂) : SE M₁ M₂ O₁ O₂ := by
  obtain ⟨P, P', Q, Q', h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨R, R', S, S', g1, g2, g3, g4, g5, g6⟩ := h'
  refine ⟨R * P, P' * R', Q * S, S' * Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, h1, Matrix.one_mul, g1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R', g2, Matrix.one_mul, h2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, g3, Matrix.one_mul, h3]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q', h4, Matrix.one_mul, g4]
  · rw [← g5, ← h5]
    simp only [Matrix.mul_assoc]
  · rw [← g6, ← h6]
    simp only [Matrix.mul_assoc]

theorem SE.reindex (M₁ M₂ : Matrix ι κ K) (eR : ι ≃ ι') (eC : κ ≃ κ') :
    SE M₁ M₂ (M₁.reindex eR eC) (M₂.reindex eR eC) := by
  have hR : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β),
      (e.symm.toPEquiv.toMatrix : Matrix β α K) * (e.toPEquiv.toMatrix : Matrix α β K) = 1 := by
    intro α β _ _ _ _ e
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl]
  have hM : ∀ M : Matrix ι κ K,
      (eR.symm.toPEquiv.toMatrix : Matrix ι' ι K) * M * (eC.toPEquiv.toMatrix : Matrix κ κ' K) =
        M.reindex eR eC := by
    intro M
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix,
      Matrix.reindex_apply]
    rfl
  exact ⟨eR.symm.toPEquiv.toMatrix, eR.toPEquiv.toMatrix, eC.toPEquiv.toMatrix, eC.symm.toPEquiv.toMatrix,
    hR eR, hR eR.symm, hR eC.symm, hR eC, hM M₁, hM M₂⟩

theorem SE.of_units (M₁ M₂ : Matrix ι κ K) (U : Matrix ι ι K) (V : Matrix κ κ K) (hU : IsUnit U.det)
    (hV : IsUnit V.det) : SE M₁ M₂ (U * M₁ * V) (U * M₂ * V) :=
  ⟨U, U⁻¹, V, V⁻¹, Matrix.mul_nonsing_inv U hU, Matrix.nonsing_inv_mul U hU, Matrix.mul_nonsing_inv V hV,
    Matrix.nonsing_inv_mul V hV, rfl, rfl⟩

/-- A relabelling of rows and columns is a strict equivalence. -/
theorem SE.of_submatrix {M₁ M₂ : Matrix ι κ K} {N₁ N₂ : Matrix ι' κ' K} (eR : ι ≃ ι') (eC : κ ≃ κ')
    (h₁ : N₁.submatrix eR eC = M₁) (h₂ : N₂.submatrix eR eC = M₂) : SE M₁ M₂ N₁ N₂ := by
  subst h₁ h₂
  have e : ∀ N : Matrix ι' κ' K, (N.submatrix eR eC).reindex eR eC = N := fun N => by
    ext i j
    simp [Matrix.reindex_apply]
  have h := SE.reindex (N₁.submatrix eR eC) (N₂.submatrix eR eC) eR eC
  rwa [e, e] at h

/-- Direct sums of strict equivalences. -/
theorem SE.blocks {ι₂ κ₂ ι₂' κ₂' : Type} [Fintype ι₂] [Fintype κ₂] [Fintype ι₂'] [Fintype κ₂'] [DecidableEq ι₂]
    [DecidableEq κ₂] [DecidableEq ι₂'] [DecidableEq κ₂'] {X₁ X₂ : Matrix ι κ K} {X₁' X₂' : Matrix ι' κ' K}
    {Y₁ Y₂ : Matrix ι₂ κ₂ K} {Y₁' Y₂' : Matrix ι₂' κ₂' K} (hX : SE X₁ X₂ X₁' X₂') (hY : SE Y₁ Y₂ Y₁' Y₂') :
    SE (fromBlocks X₁ 0 0 Y₁) (fromBlocks X₂ 0 0 Y₂) (fromBlocks X₁' 0 0 Y₁') (fromBlocks X₂' 0 0 Y₂') := by
  obtain ⟨P, P', Q, Q', h1, h2, h3, h4, h5, h6⟩ := hX
  obtain ⟨R, R', S, S', g1, g2, g3, g4, g5, g6⟩ := hY
  refine ⟨fromBlocks P 0 0 R, fromBlocks P' 0 0 R', fromBlocks Q 0 0 S, fromBlocks Q' 0 0 S', ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h1, h2, h3, h4,
      h5, h6, g1, g2, g3, g4, g5, g6, Matrix.fromBlocks_one]

/-- Adjoining zero columns to strictly equivalent pencils. -/
theorem SE.cols {ρ : Type} [Fintype ρ] [DecidableEq ρ] {X₁ X₂ : Matrix ι κ K} {X₁' X₂' : Matrix ι' κ' K}
    (hX : SE X₁ X₂ X₁' X₂') :
    SE (fromCols X₁ (0 : Matrix ι ρ K)) (fromCols X₂ 0) (fromCols X₁' (0 : Matrix ι' ρ K)) (fromCols X₂' 0) := by
  obtain ⟨P, P', Q, Q', h1, h2, h3, h4, h5, h6⟩ := hX
  refine ⟨P, P', fromBlocks Q 0 0 1, fromBlocks Q' 0 0 1, h1, h2, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, h3, h4, h5, h6, Matrix.fromBlocks_one]

/-- Invertible matrices are square up to relabelling. -/
theorem card_eq_of_inv (P : Matrix ι' ι K) (P' : Matrix ι ι' K) (h1 : P * P' = 1) (h2 : P' * P = 1) :
    Fintype.card ι = Fintype.card ι' := by
  let e : (ι → K) ≃ₗ[K] (ι' → K) := LinearEquiv.ofLinearMap P.mulVecLin P'.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, h1, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, h2, Matrix.mulVecLin_one])
  have h := e.finrank_eq
  rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h

/-- A strict equivalence in the form `(U M_t V).reindex eR eC = N_t` with `U`, `V` invertible. -/
theorem SE.exists_units {M₁ M₂ : Matrix ι κ K} {N₁ N₂ : Matrix ι' κ' K} (h : SE M₁ M₂ N₁ N₂) :
    ∃ (eR : ι ≃ ι') (eC : κ ≃ κ') (U : Matrix ι ι K) (V : Matrix κ κ K), IsUnit U.det ∧ IsUnit V.det ∧
      (U * M₁ * V).reindex eR eC = N₁ ∧ (U * M₂ * V).reindex eR eC = N₂ := by
  obtain ⟨P, P', Q, Q', h1, h2, h3, h4, h5, h6⟩ := h
  let eR : ι ≃ ι' := Fintype.equivOfCardEq (card_eq_of_inv P P' h1 h2)
  let eC : κ ≃ κ' := Fintype.equivOfCardEq (card_eq_of_inv Q' Q h4 h3)
  have key : ∀ M : Matrix ι κ K, (P.submatrix eR id * M * Q.submatrix id eC).reindex eR eC = P * M * Q := by
    intro M
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, id, Equiv.apply_symm_apply]
  refine ⟨eR, eC, P.submatrix eR id, Q.submatrix id eC, ?_, ?_, by rw [key, h5], by rw [key, h6]⟩
  · refine Matrix.isUnit_det_of_right_inverse (B := P'.submatrix id eR) ?_
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h1, Matrix.submatrix_one_equiv]
  · refine Matrix.isUnit_det_of_right_inverse (B := Q'.submatrix eC id) ?_
    rw [← Matrix.submatrix_mul _ _ _ _ _ eC.bijective, h3, Matrix.submatrix_id_id]

end SE

/-! ### The canonical pencil -/

/-- `γ 0 ⊕ Σ i, γ (i + 1) ≃ Σ i, γ i`. -/
def sigmaCons {k : ℕ} (γ : Fin (k + 1) → Type) : (γ 0 ⊕ Σ i : Fin k, γ i.succ) ≃ Σ i, γ i where
  toFun := Sum.elim (fun x => ⟨0, x⟩) fun p => ⟨p.1.succ, p.2⟩
  invFun p := Fin.cases (motive := fun i => γ i → γ 0 ⊕ Σ i : Fin k, γ i.succ) Sum.inl
    (fun j x => Sum.inr ⟨j, x⟩) p.1 p.2
  left_inv := by rintro (x | ⟨j, x⟩) <;> rfl
  right_inv := by
    rintro ⟨i, x⟩
    cases i using Fin.cases <;> rfl

theorem sigmaCons_inl {k : ℕ} (γ : Fin (k + 1) → Type) (x : γ 0) : sigmaCons γ (Sum.inl x) = ⟨0, x⟩ := rfl

theorem sigmaCons_inr {k : ℕ} (γ : Fin (k + 1) → Type) (j : Fin k) (x : γ j.succ) :
    sigmaCons γ (Sum.inr ⟨j, x⟩) = ⟨j.succ, x⟩ := rfl

/-- Moving a new first block `X₀` of the singular part past the injective part `A`. -/
def shuffle {X₀ S' S A Z : Type} (σ : X₀ ⊕ S' ≃ S) : X₀ ⊕ (A ⊕ (S' ⊕ Z)) ≃ A ⊕ (S ⊕ Z) :=
  (((Equiv.sumAssoc X₀ A (S' ⊕ Z)).symm.trans (Equiv.sumCongr (Equiv.sumComm X₀ A) (Equiv.refl _))).trans
    (Equiv.sumAssoc A X₀ (S' ⊕ Z))).trans
    (Equiv.sumCongr (Equiv.refl A) ((Equiv.sumAssoc X₀ S' Z).symm.trans (Equiv.sumCongr σ (Equiv.refl Z))))

section shuffle

variable {X₀ S' S A Z : Type} (σ : X₀ ⊕ S' ≃ S)

theorem shuffle_inl (x : X₀) : shuffle (A := A) (Z := Z) σ (Sum.inl x) = Sum.inr (Sum.inl (σ (Sum.inl x))) := rfl

theorem shuffle_inr_inl (a : A) : shuffle (Z := Z) σ (Sum.inr (Sum.inl a)) = Sum.inl a := rfl

theorem shuffle_inr_inr_inl (p : S') :
    shuffle (A := A) (Z := Z) σ (Sum.inr (Sum.inr (Sum.inl p))) = Sum.inr (Sum.inl (σ (Sum.inr p))) := rfl

theorem shuffle_inr_inr_inr (z : Z) : shuffle (A := A) σ (Sum.inr (Sum.inr (Sum.inr z))) = Sum.inr (Sum.inr z) :=
  rfl

end shuffle

/-- The canonical pencil `A ⊕ (⊕_i L(ε_i)) ⊕ 0_{0 × z₀}`. -/
def canon (z0 : ℕ) {a b k : ℕ} (ε : Fin k → ℕ) (A : Matrix (Fin a) (Fin b) K)
    (L : ∀ e : ℕ, Matrix (Fin e) (Fin (e + 1)) K) :
    Matrix (Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin 0)) (Fin b ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)) K :=
  Matrix.fromBlocks A 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => L (ε i)) 0 0 0)

/-- Splitting off the first block `L(ε₀)` of the canonical pencil. -/
theorem canon_cons (z0 : ℕ) {a b k : ℕ} (ε : Fin (k + 1) → ℕ) (A : Matrix (Fin a) (Fin b) K)
    (L : ∀ e : ℕ, Matrix (Fin e) (Fin (e + 1)) K) :
    (canon z0 ε A L).submatrix (shuffle (sigmaCons fun i => Fin (ε i)))
      (shuffle (sigmaCons fun i => Fin (ε i + 1))) = fromBlocks (L (ε 0)) 0 0 (canon z0 (fun i => ε i.succ) A L) := by
  ext r c
  rcases r with x | i | ⟨j, x⟩ | z <;> rcases c with y | jb | ⟨j', y⟩ | z' <;>
    simp only [Matrix.submatrix_apply, shuffle_inl, shuffle_inr_inl, shuffle_inr_inr_inl, shuffle_inr_inr_inr,
      sigmaCons_inl, sigmaCons_inr, canon, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · exact Matrix.blockDiagonal'_apply_eq _ _ _ _
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ (Fin.succ_ne_zero _).symm
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ (Fin.succ_ne_zero _)
  · by_cases hj : j = j'
    · subst hj
      exact (Matrix.blockDiagonal'_apply_eq (fun i => L (ε i)) j.succ x y).trans
        (Matrix.blockDiagonal'_apply_eq (fun i => L (ε i.succ)) j x y).symm
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ fun h => hj (Fin.succ_injective _ h),
        Matrix.blockDiagonal'_apply_ne _ _ _ hj]

/-- `L(ε₀) ⊕ canon(ε₁, …, ε_k)` is a relabelling of `canon(ε₀, …, ε_k)`. -/
theorem SE_cons (z0 : ℕ) {a b k : ℕ} (ε : Fin (k + 1) → ℕ) (A₁ A₂ : Matrix (Fin a) (Fin b) K)
    (L₁ L₂ : ∀ e : ℕ, Matrix (Fin e) (Fin (e + 1)) K) :
    SE (fromBlocks (L₁ (ε 0)) 0 0 (canon z0 (fun i => ε i.succ) A₁ L₁))
      (fromBlocks (L₂ (ε 0)) 0 0 (canon z0 (fun i => ε i.succ) A₂ L₂)) (canon z0 ε A₁ L₁) (canon z0 ε A₂ L₂) :=
  SE.of_submatrix _ _ (canon_cons z0 ε A₁ L₁) (canon_cons z0 ε A₂ L₂)

/-- The pencil is strictly equivalent to a canonical pencil `A_t ⊕ (⊕_i L_{ε_i}) ⊕ 0` with `ε_i ≥ 1` and
`x₀ A₁ + y₀ A₂` of full column rank. -/
def KCFOf {m s : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) : Prop :=
  ∃ (a b z0 k : ℕ) (ε : Fin k → ℕ) (A₁ A₂ : Matrix (Fin a) (Fin b) K), (∀ i, 1 ≤ ε i) ∧
    (∃ x₀ y₀ : K, (x₀ • A₁ + y₀ • A₂).rank = b) ∧
    SE M₁ M₂ (canon z0 ε A₁ fun e => LBx e) (canon z0 ε A₂ fun e => LBy e)

/-! ### The three cases of the induction -/

/-- A pencil of full column rank at some point is its own injective part. -/
theorem kcfOf_gen {m s : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (x₀ y₀ : K)
    (h : (x₀ • M₁ + y₀ • M₂).rank = s) : KCFOf M₁ M₂ := by
  refine ⟨m, s, 0, 0, fun _ => 1, M₁, M₂, fun _ => le_rfl, ⟨x₀, y₀, h⟩, ?_⟩
  have hR : IsEmpty ((Σ i : Fin 0, Fin 1) ⊕ Fin 0) := ⟨fun x => by rcases x with ⟨i, -⟩ | i <;> exact i.elim0⟩
  have hC : IsEmpty ((Σ i : Fin 0, Fin (1 + 1)) ⊕ Fin 0) :=
    ⟨fun x => by rcases x with ⟨i, -⟩ | i <;> exact i.elim0⟩
  exact SE.of_submatrix (Equiv.sumEmpty (Fin m) _).symm (Equiv.sumEmpty (Fin s) _).symm
    (by ext i j; rfl) (by ext i j; rfl)

/-- Splitting off zero columns. -/
theorem kcfOf_zero {m s p r : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (X₁ X₂ : Matrix (Fin m) (Fin p) K)
    (h : SE M₁ M₂ (fromCols X₁ (0 : Matrix (Fin m) (Fin r) K)) (fromCols X₂ 0)) (hX : KCFOf X₁ X₂) :
    KCFOf M₁ M₂ := by
  obtain ⟨a, b, z0, k, ε, A₁, A₂, hε, hxy, hSE⟩ := hX
  let eC : (Fin b ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)) ⊕ Fin r ≃ Fin b ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin (z0 + r)) :=
    (Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))
  have hc : ∀ (A : Matrix (Fin a) (Fin b) K) (L : ∀ e : ℕ, Matrix (Fin e) (Fin (e + 1)) K),
      (canon (z0 + r) ε A L).submatrix (Equiv.refl _) eC = fromCols (canon z0 ε A L) 0 := by
    intro A L
    ext i c
    rcases i with i | σ | z <;> rcases c with (jb | σ' | z') | w <;> rfl
  exact ⟨a, b, z0 + r, k, ε, A₁, A₂, hε, hxy,
    h.trans (hSE.cols.trans (SE.of_submatrix (Equiv.refl _) eC (hc A₁ _) (hc A₂ _)))⟩

/-- Splitting off a block `L_e`. -/
theorem kcfOf_split {m s m' s' e : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (A₁ A₂ : Matrix (Fin m') (Fin s') K)
    (he : 1 ≤ e) (h : SE M₁ M₂ (fromBlocks (LBx e) 0 0 A₁) (fromBlocks (LBy e) 0 0 A₂)) (hA : KCFOf A₁ A₂) :
    KCFOf M₁ M₂ := by
  obtain ⟨a, b, z0, k, ε, B₁, B₂, hε, hxy, hSE⟩ := hA
  exact ⟨a, b, z0, k + 1, Fin.cons e ε, B₁, B₂, fun i => Fin.cases he (fun j => hε j) i, hxy,
    h.trans ((SE.blocks (SE.refl _ _) hSE).trans
      (SE_cons z0 (Fin.cons e ε : Fin (k + 1) → ℕ) B₁ B₂ (fun e => LBx e) fun e => LBy e))⟩

/-- A matrix killing every vector is zero. -/
theorem mat_eq_zero {m n : Type} [Fintype n] [DecidableEq n] (M : Matrix m n K) (h : ∀ w, M *ᵥ w = 0) : M = 0 :=
  Matrix.ext fun i j => by
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this

/-- A kernel vector of degree `0` is a common kernel vector. -/
theorem ker_of_toep0 {m s : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (0 + 1) × Fin s → K)
    (hv : toep 0 M₁ M₂ *ᵥ v = 0) (hv0 : v ≠ 0) :
    ∃ v₀ : Fin s → K, v₀ ≠ 0 ∧ M₁ *ᵥ v₀ = 0 ∧ M₂ *ᵥ v₀ = 0 := by
  refine ⟨fun b => v (0, b), fun h => hv0 ?_, ?_, ?_⟩
  · funext p
    obtain ⟨⟨j, hj⟩, b⟩ := p
    obtain rfl : j = 0 := by omega
    exact congrFun h b
  · funext i
    have h := congrFun hv (0, i)
    simpa [Matrix.mulVec, dotProduct, toep, Fintype.sum_prod_type, Fin.sum_univ_succ] using h
  · funext i
    have h := congrFun hv (1, i)
    simpa [Matrix.mulVec, dotProduct, toep, Fintype.sum_prod_type, Fin.sum_univ_succ] using h

/-- A common kernel vector: split off the common kernel as zero columns and recurse. -/
theorem kcfOf_of_ker {m s : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v₀ : Fin s → K) (hv₀ : v₀ ≠ 0)
    (h₁ : M₁ *ᵥ v₀ = 0) (h₂ : M₂ *ᵥ v₀ = 0)
    (ih : ∀ p < s, ∀ X₁ X₂ : Matrix (Fin m) (Fin p) K, KCFOf X₁ X₂) : KCFOf M₁ M₂ := by
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin s → K), W = LinearMap.ker M₁.mulVecLin ⊓ LinearMap.ker M₂.mulVecLin :=
    ⟨_, rfl⟩
  obtain ⟨p, E₁, E₂, T₁, T₂, hE, h11, h12, h21, h22, -, hE₁, hp⟩ := Residual.exists_adapted W
  have hW0 : finrank K W ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]
    intro hb
    have hmem : v₀ ∈ W := hW.ge (Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr h₁, LinearMap.mem_ker.mpr h₂⟩)
    rw [hb, Submodule.mem_bot] at hmem
    exact hv₀ hmem
  have hker : ∀ α, M₁ *ᵥ (E₁ *ᵥ α) = 0 ∧ M₂ *ᵥ (E₁ *ᵥ α) = 0 := fun α => by
    have h := hW.le (hE₁ α)
    exact ⟨LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).1, LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2⟩
  have hM₁ : M₁ * E₁ = 0 := mat_eq_zero _ fun α => by
    rw [← Matrix.mulVec_mulVec]
    exact (hker α).1
  have hM₂ : M₂ * E₁ = 0 := mat_eq_zero _ fun α => by
    rw [← Matrix.mulVec_mulVec]
    exact (hker α).2
  have hps : p < s := by
    rw [Fintype.card_fin] at hp
    omega
  refine kcfOf_zero (r := finrank K W) M₁ M₂ (M₁ * E₂) (M₂ * E₂) ?_ (ih p hps _ _)
  refine ⟨1, 1, fromCols E₂ E₁, fromRows T₂ T₁, Matrix.mul_one 1, Matrix.mul_one 1, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.fromCols_mul_fromRows, add_comm, hE]
  · rw [Matrix.fromRows_mul_fromCols, h22, h21, h12, h11, Matrix.fromBlocks_one]
  · rw [Matrix.one_mul, Matrix.mul_fromCols, hM₁]
  · rw [Matrix.one_mul, Matrix.mul_fromCols, hM₂]

/-! ### The induction -/

/-- Every pencil over an infinite field is strictly equivalent to a canonical pencil. -/
theorem kcfOf_all [Infinite K] (hsplit : stmt_kcf_split) (hgen : stmt_kcf_gen) :
    ∀ (s m : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin s) K), KCFOf M₁ M₂ := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro m M₁ M₂
  by_cases hex : ∃ d, ∃ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 ∧ w ≠ 0
  · have hspec := Nat.find_spec hex
    have hmin : ∀ d < Nat.find hex, ∀ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 → w = 0 :=
      fun d hd w hw => by
        by_contra hw0
        exact Nat.find_min hex hd ⟨w, hw, hw0⟩
    generalize Nat.find hex = ε at hspec hmin
    obtain ⟨v, hv, hv0⟩ := hspec
    rcases ε with _ | e
    · obtain ⟨v₀, hv₀, h₁, h₂⟩ := ker_of_toep0 M₁ M₂ v hv hv0
      exact kcfOf_of_ker M₁ M₂ v₀ hv₀ h₁ h₂ fun p hp X₁ X₂ => ih p hp m X₁ X₂
    · obtain ⟨m', s', eR, eC, U, V, A₁, A₂, hU, hV, h₁, h₂⟩ :=
        hsplit K m s M₁ M₂ (e + 1) v (by omega) hv hv0 hmin
      have hs := Fintype.card_congr eC
      rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hs
      have hSE : SE M₁ M₂ (fromBlocks (LBx (e + 1)) 0 0 A₁) (fromBlocks (LBy (e + 1)) 0 0 A₂) := by
        have h := (SE.of_units M₁ M₂ U V hU hV).trans (SE.reindex (U * M₁ * V) (U * M₂ * V) eR eC)
        rwa [h₁, h₂] at h
      exact kcfOf_split M₁ M₂ A₁ A₂ (by omega) hSE (ih s' (by omega) m' A₁ A₂)
  · obtain ⟨x₀, y₀, h⟩ := hgen K m s M₁ M₂ fun d w hw =>
      Classical.byContradiction fun h0 => hex ⟨d, w, hw, h0⟩
    exact kcfOf_gen M₁ M₂ x₀ y₀ h

/-! ### `H_KCF'` and `H_KCF` -/

/-- **`H_KCF'`** from the splitting step and the generic step. -/
theorem kcf'_of' (hsplit : stmt_kcf_split) (hgen : stmt_kcf_gen) : H_KCF' := by
  intro K _ _ m s M₁ M₂
  obtain ⟨a, b, z0, k, ε, A₁, A₂, hε, hxy, hSE⟩ := kcfOf_all hsplit hgen s m M₁ M₂
  obtain ⟨eR, eC, U, V, hU, hV, h₁, h₂⟩ := hSE.exists_units
  exact ⟨a, b, 0, z0, k, ε, eR, eC, U, V, A₁, A₂, hε, hU, hV, h₁, h₂, hxy⟩

/-- **`H_KCF'`** from the three steps (the minimal-degree step enters only through the splitting step). -/
theorem kcf'_of (_hmin : stmt_kcf_min) (hsplit : stmt_kcf_split) (hgen : stmt_kcf_gen) : H_KCF' :=
  kcf'_of' hsplit hgen

/-- **`H_KCF`** from `H_KCF'`: algebraically closed fields are infinite. -/
theorem kcf_of' (h : H_KCF') : H_KCF := by
  intro K _ _ m s M₁ M₂
  exact h K m s M₁ M₂

end KDV.KCF
