import KDV.KrylovStep

/-!
# The Krylov loop: shrinking and termination

Fix an admissible `X` with adapted coordinates and put the stacked pencil `M_X = x M₁ + y M₂` in Kronecker form
`U M_i V = A_i ⊕ (⊕ L_ε) ⊕ 0` (premise `H_KCF`).

* `shrink`: if the injective part has `b ≥ 1` columns, then generically `x A₁ + y A₂` is injective, so every
  Krylov vector has zero injective coordinates and lies in `X' = E₁ V (non-injective coordinates)`, of dimension
  `< dim X`; `X'` is admissible.
* `terminal`: if `b = 0`, the compression `U = X ⊕ K^{b'}`, `V = Π⁻¹(W)` (with `W ⊇` all images of the pencil,
  `dim W ≤ r₁ = Σ ε`) has `dim V ≤ dim X + r₁` and codimension `r_Q − dim X`; the Krylov vectors give
  `r_{Q_Q} ≤ dim ker M_X ≤ dim X − r₁` (the generic `L_ε` blocks have full row rank).
-/

namespace KDV
namespace Krylov

open Matrix Module MLNC

variable {K : Type} [Field K] {rq c' b' : ℕ}

/-! ### Spans of coordinate vectors -/

theorem mem_span_single {m ι : Type} [Fintype m] [Fintype ι] [DecidableEq m] (f : ι → m)
    (hf : Function.Injective f) (u : m → K) (hu : ∀ r, (∀ i, f i ≠ r) → u r = 0) :
    u ∈ Submodule.span K (Set.range fun i => Pi.single (f i) (1 : K)) := by
  have e : u = ∑ i, u (f i) • Pi.single (f i) (1 : K) := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : ∃ i, f i = r
    · obtain ⟨i, rfl⟩ := h
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hf.eq_iff, Ne.symm hj]
      · simp
    · push Not at h
      rw [hu r h]
      symm
      exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm (h i)]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem cst_single {n : Type} [DecidableEq n] (j : n) :
    (fun i => cst K ((Pi.single j (1 : K) : n → K) i)) = (Pi.single j 1 : n → GF K) := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- A generic vector `N β` with `β` vanishing on the `inl`-coordinates lies in the base change of the span of the
remaining columns of `N`. -/
theorem mem_bcSp_span {n s α γ : Type} [Fintype n] [Fintype s] [DecidableEq s] [Fintype α] [Fintype γ]
    (N : Matrix n s K) (e : s ≃ α ⊕ γ) (β : s → GF K) (hβ : ∀ i, β (e.symm (Sum.inl i)) = 0) :
    N.map (cst K) *ᵥ β ∈ bcSp (Submodule.span K (Set.range fun y => N *ᵥ Pi.single (e.symm (Sum.inr y)) 1)) := by
  rw [pi_eq_sum_univ' β, Matrix.mulVec_sum, ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  simp only [hβ, zero_smul, Matrix.mulVec_zero, Finset.sum_const_zero, zero_add]
  refine Submodule.sum_mem _ fun y _ => ?_
  rw [Matrix.mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← cst_single, cst_mulVec]
  exact mem_bcSp_of _ (Submodule.subset_span ⟨y, rfl⟩)

/-! ### The generic Kronecker form -/

variable {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

theorem gen_kcf {m s a bb zr z0 k : ℕ} {ε : Fin k → ℕ} {eR : Fin m ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin bb ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin m) (Fin m) K}
    {V : Matrix (Fin s) (Fin s) K} {A₁ A₂ : Matrix (Fin a) (Fin bb) K} {M₁ M₂ : Matrix (Fin m) (Fin s) K}
    (h₁ : (U * M₁ * V).reindex eR eC =
      Matrix.fromBlocks A₁ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 0 0))
    (h₂ : (U * M₂ * V).reindex eR eC =
      Matrix.fromBlocks A₂ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 0 0)) :
    (U.map (cst K) * gen M₁ M₂ * V.map (cst K)).reindex eR eC =
      Matrix.fromBlocks (gen A₁ A₂) 0 0
        (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))) 0 0 0) := by
  have h := congrArg₂ gen h₁ h₂
  rw [Matrix.reindex_apply, Matrix.reindex_apply, gen_submatrix, gen_mul_right, gen_mul_left] at h
  rw [Matrix.reindex_apply, h, gen_fromBlocks, gen_fromBlocks, gen_blockDiagonal']
  simp only [gen_zero]

theorem isUnit_det_map {n : Type} [Fintype n] [DecidableEq n] {V : Matrix n n K} (hV : IsUnit V.det) :
    IsUnit (V.map (cst K)).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact hV.map _

/-! ### Shrinking -/

/-- **Shrinking step**: with a nonempty injective part, the span of the non-injective columns is admissible. -/
theorem shrink [Infinite K] (S : Setup Q')
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0)
    {X : Submodule K (Fin rq → K)} (hX : Inv S X) {s p' : ℕ} {E₁ : Matrix (Fin rq) (Fin s) K}
    {E₂ : Matrix (Fin rq) (Fin p') K} {T₁ : Matrix (Fin s) (Fin rq) K} {T₂ : Matrix (Fin p') (Fin rq) K}
    (hE : E₁ * T₁ + E₂ * T₂ = 1) (hV : ∀ v ∈ X, T₂ *ᵥ v = 0)
    {a bb zr z0 k : ℕ} {ε : Fin k → ℕ} {eR : Fin (p' + c') ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin bb ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin (p' + c')) (Fin (p' + c')) K}
    {V : Matrix (Fin s) (Fin s) K} {A₁ A₂ : Matrix (Fin a) (Fin bb) K} (hVd : IsUnit V.det)
    (h₁ : (U * pencil E₁ T₂ S.B₁ * V).reindex eR eC =
      Matrix.fromBlocks A₁ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 0 0))
    (h₂ : (U * pencil E₁ T₂ S.B₂ * V).reindex eR eC =
      Matrix.fromBlocks A₂ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 0 0))
    {x₀ y₀ : K} (hxy : (x₀ • A₁ + y₀ • A₂).rank = bb) :
    Inv S (Submodule.span K (Set.range fun y => (E₁ * V) *ᵥ Pi.single (eC.symm (Sum.inr y)) 1)) := by
  intro j w
  set G := gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂) with hGdef
  set v := (Pg S ^ j * QQg S) *ᵥ w with hvdef
  have hv1 := (bcSp_coords hE hV (hX j w)).2
  have hk := pencil_kills_krylov S hHI hX hE hV j w
  rw [← hvdef, ← hGdef] at hk
  have hG := gen_kcf h₁ h₂
  rw [← hGdef] at hG
  have hV' := isUnit_det_map (K := K) hVd
  set α := T₁.map (cst K) *ᵥ v with hαdef
  set β := (V.map (cst K))⁻¹ *ᵥ α with hβdef
  have hαβ : V.map (cst K) *ᵥ β = α := by
    rw [hβdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV', Matrix.one_mulVec]
  have h0 : (U.map (cst K) * G * V.map (cst K)) *ᵥ β = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hαβ, hk, Matrix.mulVec_zero]
  have h0' : ((U.map (cst K) * G * V.map (cst K)).reindex eR eC) *ᵥ (β ∘ eC.symm) = 0 := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    have : (β ∘ eC.symm) ∘ eC.symm.symm = β := by
      funext x
      simp
    rw [this, h0]
    rfl
  rw [hG, Matrix.fromBlocks_mulVec] at h0'
  have hcomp : gen A₁ A₂ *ᵥ (fun i => β (eC.symm (Sum.inl i))) = 0 := by
    funext i
    have := congrFun h0' (Sum.inl i)
    simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero, Pi.zero_apply] at this
    exact this
  have hrank : Fintype.card (Fin bb) ≤ (gen A₁ A₂).rank := by
    have := rank_eval_le ![x₀, y₀] A₁ A₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact (Fintype.card_fin bb).trans_le (hxy.symm.trans_le this)
  have hinj := eq_zero_of_mulVec_eq_zero _ hrank hcomp
  have hβ : ∀ i, β (eC.symm (Sum.inl i)) = 0 := fun i => congrFun hinj i
  have hvE : v = (E₁ * V).map (cst K) *ᵥ β := by
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hαβ, hαdef, hv1]
  show v ∈ _
  rw [hvE]
  exact mem_bcSp_span (E₁ * V) eC β hβ

end Krylov
end KDV
