import KDV.Prop31Gen

/-!
# A compression for matrices `(0  (D | 0); (R; 0)  0)`

If, after fixed invertible row and column operations, every member of a set of matrices has the form
`(0  (D | 0); (R; 0)  0)` with `D` on `k'` columns and `R` on `k` rows (in fixed reindexings), the set has a
compression of size `k + k'`: the columns of `D` and the rows of `R` cover all nonzero entries (`hasComp_offdiag`).
-/

namespace KDV
namespace Syz

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- **The compression of size `k + k'`.** -/
theorem hasComp_offdiag {m n p q k k' a a' : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (e3 : Fin p ≃ ι) (eW₂ : Fin q ≃ Fin k' ⊕ Fin a') (eW : Fin m ≃ Fin k ⊕ Fin a)
    {S : Set (Matrix (Fin p ⊕ Fin m) (Fin n ⊕ Fin q) K)} {n' : Type} [Fintype n'] [DecidableEq n']
    (Pp : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) K) (Qq : Matrix (Fin n ⊕ Fin q) (n' ⊕ Fin q) K)
    (Pl : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) K) (Qr : Matrix (n' ⊕ Fin q) (Fin n ⊕ Fin q) K)
    (hP : Pl * Pp = 1) (hQ : Qq * Qr = 1)
    (h : ∀ M ∈ S, ∃ (Dc : Matrix ι (Fin k') K) (Rc : Matrix (Fin k) n' K),
      Pp * M * Qq = Matrix.fromBlocks 0 ((Matrix.fromCols Dc 0).submatrix e3 eW₂)
        ((Matrix.fromRows Rc 0).submatrix eW id) 0) :
    Popcount.HasComp S (k + k') := by
  let fU : (n' ⊕ Fin q → K) →ₗ[K] (Fin k' → K) :=
    LinearMap.funLeft K K (fun i : Fin k' => Sum.inr (eW₂.symm (Sum.inl i)))
  let fV : (Fin k → K) →ₗ[K] (Fin p ⊕ Fin m → K) :=
    { toFun := fun w => Sum.elim 0 ((Sum.elim w 0) ∘ eW)
      map_add' := fun w w' => by
        funext x
        rcases x with x | x
        · simp
        · simp only [Function.comp_apply, Sum.elim_inr, Pi.add_apply]
          rcases eW x with y | y <;> simp
      map_smul' := fun s w => by
        funext x
        rcases x with x | x
        · simp
        · simp only [Function.comp_apply, Sum.elim_inr, Pi.smul_apply, RingHom.id_apply]
          rcases eW x with y | y <;> simp }
  let S' : Set (Matrix (Fin p ⊕ Fin m) (n' ⊕ Fin q) K) :=
    {N | ∀ u ∈ LinearMap.ker fU, N *ᵥ u ∈ LinearMap.range fV}
  have hS' : Popcount.HasComp S' (k + k') := by
    refine ⟨LinearMap.ker fU, LinearMap.range fV, fun N hN u hu => hN u hu, ?_⟩
    have h1 : finrank K (LinearMap.range fV) ≤ k := by
      have := LinearMap.finrank_range_le fV
      rwa [Module.finrank_fin_fun] at this
    have h2 := LinearMap.finrank_range_add_finrank_ker fU
    have h3 : finrank K (LinearMap.range fU) ≤ k' := by
      have := Submodule.finrank_le (LinearMap.range fU)
      rwa [Module.finrank_fin_fun] at this
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  refine Popcount.HasComp.of_mul Pp Qq Pl Qr hP hQ (fun M hM => ?_) hS'
  obtain ⟨Dc, Rc, hM'⟩ := h M hM
  intro u hu
  have hu0 : ∀ i : Fin k', u (Sum.inr (eW₂.symm (Sum.inl i))) = 0 := fun i => congrFun hu i
  refine ⟨Rc *ᵥ (u ∘ Sum.inl), ?_⟩
  rw [hM']
  have hsplit : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by
    funext x
    rcases x with x | x <;> rfl
  conv_rhs => rw [hsplit]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, add_zero]
  have hY : (Matrix.fromCols Dc 0).submatrix e3 eW₂ *ᵥ (u ∘ Sum.inr) = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply, Function.comp_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases hx : eW₂ x with i | i
    · have : x = eW₂.symm (Sum.inl i) := by rw [← hx, Equiv.symm_apply_apply]
      rw [this, hu0 i, mul_zero]
    · simp [Matrix.fromCols_apply_inr]
  rw [hY]
  funext x
  rcases x with x | x
  · rfl
  · show _ = ((Matrix.fromRows Rc 0).submatrix eW id *ᵥ (u ∘ Sum.inl)) x
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, LinearMap.coe_mk, AddHom.coe_mk, fV,
      Function.comp_apply, Sum.elim_inr]
    rcases eW x with y | y
    · simp [Matrix.fromRows_apply_inl, Matrix.mulVec, dotProduct]
    · simp [Matrix.fromRows_apply_inr]

end Syz
end KDV
