import MLNC.Popcount

/-!
# Covers and equivalences for compressions

* `hasComp_cover`: if every member of `S` vanishes outside the rows `R` and the columns `C` (i.e. on `Rᶜ × Cᶜ`), then
  `S` has a compression of size `|R| + |C|`: `U = {u : u|_C = 0}` and `V = {v : v|_{Rᶜ} = 0}`.
* `hasComp_cover_of_mul`: the same after a fixed transform `M ↦ P M Q` with `P` left invertible and `Q` right
  invertible (`Popcount.HasComp.of_mul`).
* `mul_inv_of_sq_zero`, `inv_mul_of_sq_zero`: `1 ± N` are mutually inverse when `N² = 0` (elementary block operations);
  `mul_left_inv_comp`, `mul_right_inv_comp`: one-sided inverses compose.
-/

namespace KDV
namespace R9Comp

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- **The cover lemma**: vanishing on `Rᶜ × Cᶜ` gives a compression of size `|R| + |C|`. -/
theorem hasComp_cover {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (S : Set (Matrix m n K)) (R : Finset m) (C : Finset n) (h : ∀ M ∈ S, ∀ i ∉ R, ∀ j ∉ C, M i j = 0) :
    Popcount.HasComp S (R.card + C.card) := by
  let ψ : (n → K) →ₗ[K] (C → K) := LinearMap.funLeft K K (fun j : C => (j : n))
  let φ : (R → K) →ₗ[K] (m → K) :=
    { toFun := fun f i => if hi : i ∈ R then f ⟨i, hi⟩ else 0
      map_add' := fun f g => by
        funext i
        by_cases hi : i ∈ R <;> simp [hi]
      map_smul' := fun a f => by
        funext i
        by_cases hi : i ∈ R <;> simp [hi] }
  have hφ : Function.Injective φ := by
    intro f g hfg
    funext i
    have := congrFun hfg i.1
    simpa [φ, i.2] using this
  have hψ : Function.Surjective ψ := by
    intro f
    refine ⟨fun j => if hj : j ∈ C then f ⟨j, hj⟩ else 0, ?_⟩
    funext j
    simp [ψ, j.2]
  refine ⟨LinearMap.ker ψ, LinearMap.range φ, fun M hM u hu => ?_, ?_⟩
  · refine ⟨fun i => (M *ᵥ u) i, ?_⟩
    funext i
    show (if hi : i ∈ R then (M *ᵥ u) i else 0) = (M *ᵥ u) i
    split_ifs with hi
    · rfl
    · symm
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ C
      · have hu' : u j = 0 := congrFun (LinearMap.mem_ker.mp hu) ⟨j, hj⟩
        rw [hu', mul_zero]
      · rw [h M hM i hi j hj, zero_mul]
  · have h1 : finrank K (LinearMap.range φ) = R.card := by
      rw [LinearMap.finrank_range_of_inj hφ, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have h2 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
    omega

/-- **The cover lemma after a transform** `M ↦ P M Q` (`Pl P = 1`, `Q Qr = 1`). -/
theorem hasComp_cover_of_mul {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m]
    [DecidableEq n] [DecidableEq m'] [DecidableEq n'] (S : Set (Matrix m n K)) (P : Matrix m' m K)
    (Q : Matrix n n' K) (Pl : Matrix m m' K) (Qr : Matrix n' n K) (hP : Pl * P = 1) (hQ : Q * Qr = 1)
    (R : Finset m') (C : Finset n') (h : ∀ M ∈ S, ∀ i ∉ R, ∀ j ∉ C, (P * M * Q) i j = 0) :
    Popcount.HasComp S (R.card + C.card) :=
  Popcount.HasComp.of_mul P Q Pl Qr hP hQ (S' := (fun M => P * M * Q) '' S) (fun M hM => ⟨M, hM, rfl⟩)
    (hasComp_cover _ R C (by
      rintro _ ⟨M, hM, rfl⟩ i hi j hj
      exact h M hM i hi j hj))

/-- `(1 − N)(1 + N) = 1` when `N² = 0`. -/
theorem inv_mul_of_sq_zero {m : Type} [Fintype m] [DecidableEq m] (N : Matrix m m K) (h : N * N = 0) :
    (1 - N) * (1 + N) = 1 := by
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, h, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- `(1 + N)(1 − N) = 1` when `N² = 0`. -/
theorem mul_inv_of_sq_zero {m : Type} [Fintype m] [DecidableEq m] (N : Matrix m m K) (h : N * N = 0) :
    (1 + N) * (1 - N) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, h, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- Left inverses compose: `(Pl₁ Pl₂)(P₂ P₁) = 1`. -/
theorem mul_left_inv_comp {m m' m'' : Type} [Fintype m] [Fintype m'] [Fintype m''] [DecidableEq m] [DecidableEq m']
    {P₁ : Matrix m' m K} {Pl₁ : Matrix m m' K} {P₂ : Matrix m'' m' K} {Pl₂ : Matrix m' m'' K}
    (h₁ : Pl₁ * P₁ = 1) (h₂ : Pl₂ * P₂ = 1) : (Pl₁ * Pl₂) * (P₂ * P₁) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pl₂, h₂, Matrix.one_mul, h₁]

/-- Right inverses compose: `(Q₁ Q₂)(Qr₂ Qr₁) = 1`. -/
theorem mul_right_inv_comp {n n' n'' : Type} [Fintype n] [Fintype n'] [Fintype n''] [DecidableEq n] [DecidableEq n']
    {Q₁ : Matrix n n' K} {Qr₁ : Matrix n' n K} {Q₂ : Matrix n' n'' K} {Qr₂ : Matrix n'' n' K}
    (h₁ : Q₁ * Qr₁ = 1) (h₂ : Q₂ * Qr₂ = 1) : (Q₁ * Q₂) * (Qr₂ * Qr₁) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₂, h₂, Matrix.one_mul, h₁]

end R9Comp
end KDV
