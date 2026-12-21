import KDV.KrylovGen
import KDV.ResidualLA

/-!
# The Krylov loop: setup, invariant and the key computation

Let `Q'` be a space of `(r_Q + c') × (r_Q + b')` matrices containing `A = diag(I, 0)` with every member
`t A + x B₁ + y B₂` (`Setup`). Write `P_i, Q_i, R_i` for the blocks of `B_i` and `P, Q_Q, R` for the generic blocks
`x P₁ + y P₂` etc. over `K(x, y)`. Lemma 3.1(1) gives `R P^j Q_Q = 0` generically (`gen_higher_id`).

A constant subspace `X ⊆ K^{r_Q}` is *admissible* (`Inv`) if `X ⊗ K(x, y)` contains the Krylov space, i.e. the
columns of `P^j Q_Q` for all `j`. In adapted coordinates `(E₁, E₂, T₁, T₂)` of `X`, the stacked pencil
`M_X = (T₂ P E₁; R E₁)` (`pencil`) annihilates `T₁ v` for every Krylov vector `v` (`pencil_kills`).
-/

namespace KDV
namespace Krylov

open Matrix Module MLNC

variable {K : Type} [Field K] {rq c' b' : ℕ}

/-- `A = diag(I, 0)`. -/
abbrev Aq (K : Type) [Field K] (rq c' b' : ℕ) : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K :=
  Matrix.fromBlocks 1 0 0 0

/-- Two members `B₁, B₂` with every member of the form `t A + x B₁ + y B₂`. -/
structure Setup (Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)) where
  B₁ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K
  B₂ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K
  hB₁ : B₁ ∈ Q'
  hB₂ : B₂ ∈ Q'
  hspan : ∀ B ∈ Q', ∃ t x y : K, B = t • Aq K rq c' b' + x • B₁ + y • B₂

variable {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

/-- The generic `P`-block `x P₁ + y P₂`. -/
noncomputable def Pg (S : Setup Q') : Matrix (Fin rq) (Fin rq) (GF K) := gen S.B₁.toBlocks₁₁ S.B₂.toBlocks₁₁

/-- The generic `Q_Q`-block. -/
noncomputable def QQg (S : Setup Q') : Matrix (Fin rq) (Fin b') (GF K) := gen S.B₁.toBlocks₁₂ S.B₂.toBlocks₁₂

/-- The generic `R`-block. -/
noncomputable def Rg (S : Setup Q') : Matrix (Fin c') (Fin rq) (GF K) := gen S.B₁.toBlocks₂₁ S.B₂.toBlocks₂₁

theorem toBlocks₁₁_lin (x y : K) (B₁ B₂ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) :
    (x • B₁ + y • B₂).toBlocks₁₁ = x • B₁.toBlocks₁₁ + y • B₂.toBlocks₁₁ := by
  ext i j
  rfl

theorem toBlocks₁₂_lin (x y : K) (B₁ B₂ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) :
    (x • B₁ + y • B₂).toBlocks₁₂ = x • B₁.toBlocks₁₂ + y • B₂.toBlocks₁₂ := by
  ext i j
  rfl

theorem toBlocks₂₁_lin (x y : K) (B₁ B₂ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) :
    (x • B₁ + y • B₂).toBlocks₂₁ = x • B₁.toBlocks₂₁ + y • B₂.toBlocks₂₁ := by
  ext i j
  rfl

/-- **Lemma 3.1(1) generically**: `R P^j Q_Q = 0` over `K(x, y)`. -/
theorem gen_higher_id [Infinite K] (S : Setup Q')
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0) (j : ℕ) :
    Rg S * Pg S ^ j * QQg S = 0 := by
  have hZ : genP S.B₁.toBlocks₂₁ S.B₂.toBlocks₂₁ * genP S.B₁.toBlocks₁₁ S.B₂.toBlocks₁₁ ^ j *
      genP S.B₁.toBlocks₁₂ S.B₂.toBlocks₁₂ = 0 := by
    apply eq_zero_of_eval
    intro pt
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_pow, eval_genP, eval_genP, eval_genP, ← toBlocks₁₁_lin,
      ← toBlocks₁₂_lin, ← toBlocks₂₁_lin]
    exact hHI _ (Q'.add_mem (Q'.smul_mem _ S.hB₁) (Q'.smul_mem _ S.hB₂)) j
  have h := congrArg (fun Z => Z.map (algebraMap (MvPolynomial (Fin 2) K) (GF K))) hZ
  simp only [Matrix.map_mul, Matrix.map_pow, Matrix.map_zero _ (map_zero _)] at h
  rw [Rg, Pg, QQg, gen_eq_map, gen_eq_map, gen_eq_map]
  exact h

/-- **Admissible subspaces**: `X ⊗ K(x, y)` contains the Krylov space. -/
def Inv (S : Setup Q') (X : Submodule K (Fin rq → K)) : Prop :=
  ∀ (j : ℕ) (w : Fin b' → GF K), (Pg S ^ j * QQg S) *ᵥ w ∈ bcSp X

theorem bcSp_top {n : Type} [Fintype n] [DecidableEq n] (w : n → GF K) : w ∈ bcSp (⊤ : Submodule K (n → K)) := by
  rw [pi_eq_sum_univ' w]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have h := mem_bcSp_of (X := (⊤ : Submodule K (n → K))) (Pi.single i 1) Submodule.mem_top
  convert h using 1
  funext r
  by_cases hr : r = i
  · subst hr
    simp
  · simp [hr]

theorem inv_top (S : Setup Q') : Inv S ⊤ := fun _ _ => bcSp_top _

/-! ### The stacked pencil -/

/-- The stacked pencil `M_X = (T₂ P_i E₁; R_i E₁)` of a member, rows reindexed by `Fin (p' + c')`. -/
noncomputable def pencil {s p' : ℕ} (E₁ : Matrix (Fin rq) (Fin s) K) (T₂ : Matrix (Fin p') (Fin rq) K)
    (B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) : Matrix (Fin (p' + c')) (Fin s) K :=
  (Matrix.fromRows (T₂ * B.toBlocks₁₁ * E₁) (B.toBlocks₂₁ * E₁)).submatrix finSumFinEquiv.symm id

theorem gen_pencil {s p' : ℕ} (S : Setup Q') (E₁ : Matrix (Fin rq) (Fin s) K) (T₂ : Matrix (Fin p') (Fin rq) K) :
    gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂) =
      (Matrix.fromRows (T₂.map (cst K) * Pg S * E₁.map (cst K)) (Rg S * E₁.map (cst K))).submatrix
        finSumFinEquiv.symm id := by
  rw [pencil, pencil, gen_submatrix, gen_fromRows, gen_mul_right, gen_mul_right, gen_mul_left]
  rfl

theorem submatrix_id_mulVec {F : Type} [Field F] {m m' n : Type} [Fintype n] (M : Matrix m n F) (f : m' → m)
    (v : n → F) : M.submatrix f id *ᵥ v = (M *ᵥ v) ∘ f := by
  funext i
  rfl

/-- **The stacked pencil kills the Krylov vectors**: if `v ∈ X ⊗ K(x, y)`, `P v ∈ X ⊗ K(x, y)` and `R v = 0`, then
`M_X (T₁ v) = 0`. -/
theorem pencil_kills {s p' : ℕ} (S : Setup Q') {X : Submodule K (Fin rq → K)} {E₁ : Matrix (Fin rq) (Fin s) K}
    {E₂ : Matrix (Fin rq) (Fin p') K} {T₁ : Matrix (Fin s) (Fin rq) K} {T₂ : Matrix (Fin p') (Fin rq) K}
    (hE : E₁ * T₁ + E₂ * T₂ = 1) (hV : ∀ v ∈ X, T₂ *ᵥ v = 0) {v : Fin rq → GF K} (hv : v ∈ bcSp X)
    (hPv : Pg S *ᵥ v ∈ bcSp X) (hRv : Rg S *ᵥ v = 0) :
    gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂) *ᵥ (T₁.map (cst K) *ᵥ v) = 0 := by
  obtain ⟨-, hv1⟩ := bcSp_coords hE hV hv
  obtain ⟨hPv0, -⟩ := bcSp_coords hE hV hPv
  rw [gen_pencil, submatrix_id_mulVec, Matrix.fromRows_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hv1, hPv0, hRv]
  funext i
  simp only [Function.comp_apply, Pi.zero_apply]
  rcases h : finSumFinEquiv.symm i with a | a <;> simp

/-- For a Krylov vector `v = P^j Q_Q w`: `M_X (T₁ v) = 0`. -/
theorem pencil_kills_krylov [Infinite K] {s p' : ℕ} (S : Setup Q')
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0)
    {X : Submodule K (Fin rq → K)} (hX : Inv S X) {E₁ : Matrix (Fin rq) (Fin s) K}
    {E₂ : Matrix (Fin rq) (Fin p') K} {T₁ : Matrix (Fin s) (Fin rq) K} {T₂ : Matrix (Fin p') (Fin rq) K}
    (hE : E₁ * T₁ + E₂ * T₂ = 1) (hV : ∀ v ∈ X, T₂ *ᵥ v = 0) (j : ℕ) (w : Fin b' → GF K) :
    gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂) *ᵥ (T₁.map (cst K) *ᵥ ((Pg S ^ j * QQg S) *ᵥ w)) = 0 := by
  refine pencil_kills S hE hV (hX j w) ?_ ?_
  · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    exact hX (j + 1) w
  · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, gen_higher_id S hHI j, Matrix.zero_mulVec]

end Krylov
end KDV
