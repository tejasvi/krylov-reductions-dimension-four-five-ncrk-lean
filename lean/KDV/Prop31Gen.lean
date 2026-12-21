import KDV.SpecSyz

/-!
# Generic lemmas for Proposition 3.1 on `L`

* `Qcirc_transpose`, `Rcirc_transpose`: `Q°ᵀ = C` and `R°ᵀ = D` with transposed data.
* `rq_zero`: the explicit stage identities `Q(w) F_x = F_r Q°`, `Wr R(w) F_r = (R°; 0)` and `R(w) Q(w) = 0` give
  `R° Q° = 0`.
* `eq_smul_of_finrank_le_one`, `three_le_finrank`: dimension facts.
* `isUnit_coeff`: the coefficient matrix of a linear map between spaces with independent spanning triples, which maps
  the first space onto the second, is invertible when both have dimension `3`.
-/

namespace KDV
namespace Syz

open Matrix Module

variable {K : Type} [Field K]

theorem Qcirc_transpose {k : ℕ} (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (t x y : K) :
    (Qcirc P₁ P₂ t x y)ᵀ = Ccirc P₁ᵀ P₂ᵀ t x y := by
  ext i j
  rcases i with i | i <;> rcases j with (j | j) | j <;> simp [Qcirc, Ccirc, Matrix.one_apply, eq_comm]

theorem Rcirc_transpose {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t x y : K) :
    (Rcirc B₁ B₂ t x y)ᵀ = Dcirc B₁ᵀ B₂ᵀ t x y := by
  ext i j
  rcases i with (i | i) | i <;> rcases j with j <;> simp [Rcirc, Dcirc, Matrix.one_apply, eq_comm]

/-- `R° Q° = 0` from the explicit stage identities. -/
theorem rq_zero {ρ β γ k γ' : ℕ} {Q : Matrix (Fin ρ) (Fin β) K} {R : Matrix (Fin γ) (Fin ρ) K}
    {Fx : Matrix (Fin β) (Fin k ⊕ Fin k) K} {Fr : Matrix (Fin ρ) ((Fin k ⊕ Fin k) ⊕ Fin k) K}
    {Wr : Matrix (Fin γ) (Fin γ) K} {eW : Fin γ ≃ Fin k ⊕ Fin γ'}
    {Qc : Matrix ((Fin k ⊕ Fin k) ⊕ Fin k) (Fin k ⊕ Fin k) K} {Rc : Matrix (Fin k) ((Fin k ⊕ Fin k) ⊕ Fin k) K}
    (hQ : Q * Fx = Fr * Qc) (hR : (Wr * R * Fr).reindex eW (Equiv.refl _) = Matrix.fromRows Rc 0)
    (hRQ : R * Q = 0) : Rc * Qc = 0 := by
  have h0 : Wr * R * Fr * Qc = 0 := by
    calc Wr * R * Fr * Qc = Wr * R * (Fr * Qc) := by rw [Matrix.mul_assoc]
      _ = Wr * (R * Q) * Fx := by rw [← hQ]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRQ, Matrix.mul_zero, Matrix.zero_mul]
  have h1 : Matrix.fromRows Rc (0 : Matrix (Fin γ') ((Fin k ⊕ Fin k) ⊕ Fin k) K) * Qc = 0 := by
    rw [← hR, Matrix.reindex_apply]
    have e : (Wr * R * Fr).submatrix eW.symm (Equiv.refl ((Fin k ⊕ Fin k) ⊕ Fin k)).symm * Qc =
        (Wr * R * Fr * Qc).submatrix eW.symm id := by
      ext i j
      rfl
    rw [e, h0]
    rfl
  rw [Matrix.fromRows_mul] at h1
  have h2 := congrArg Matrix.toRows₁ h1
  rw [Matrix.toRows₁_fromRows] at h2
  rw [h2]
  rfl

theorem eq_smul_of_finrank_le_one {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {P : Submodule K M} (h : finrank K P ≤ 1) {a b : M} (ha : a ∈ P) (ha0 : a ≠ 0) (hb : b ∈ P) :
    ∃ s : K, b = s • a := by
  have hle : K ∙ a ≤ P := (Submodule.span_singleton_le_iff_mem a P).mpr ha
  have h1 : finrank K (K ∙ a) = 1 := finrank_span_singleton ha0
  have heq : K ∙ a = P := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hb' : b ∈ K ∙ a := heq ▸ hb
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hb'
  exact ⟨s, hs.symm⟩

theorem three_le_finrank {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] {W : Submodule K M}
    {w : Fin 3 → M} (hw : ∀ i, w i ∈ W) (hli : LinearIndependent K w) : 3 ≤ finrank K W := by
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  have hle : Submodule.span K (Set.range w) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hw i
  have h2 := Submodule.finrank_mono hle
  omega

/-- **The coefficient matrix is invertible.** -/
theorem isUnit_coeff {M M' : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup M']
    [Module K M'] [FiniteDimensional K M'] (φ : M →ₗ[K] M') {W : Submodule K M} {w : Fin 3 → M}
    (hw : ∀ i, w i ∈ W) (hli : LinearIndependent K w) (hdim : finrank K W ≤ 3) {v : Fin 3 → M'}
    (hv : ∀ i, v i ∈ W.map φ) (hliv : LinearIndependent K v) (g : Matrix (Fin 3) (Fin 3) K)
    (hg : ∀ j, φ (w j) = ∑ i, g i j • v i) : IsUnit g.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have h3 := three_le_finrank hv hliv
  have hk := Residual.finrank_map_add_inf_ker_le φ W
  have hbot : W ⊓ LinearMap.ker φ = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    omega
  have key : ∀ c : Fin 3 → K, g *ᵥ c = 0 → c = 0 := by
    intro c hc
    have hmem : ∑ j, c j • w j ∈ W ⊓ LinearMap.ker φ := by
      refine ⟨W.sum_mem fun j _ => W.smul_mem _ (hw j), ?_⟩
      show φ (∑ j, c j • w j) = 0
      rw [map_sum]
      simp_rw [map_smul, hg, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have e : ∀ i, ∑ j, (c j * g i j) • v i = (g *ᵥ c) i • v i := by
        intro i
        rw [← Finset.sum_smul]
        congr 1
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp_rw [e, hc, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [hbot, Submodule.mem_bot] at hmem
    funext j
    exact Fintype.linearIndependent_iff.mp hli c hmem j
  intro c₁ c₂ h
  have := key (c₁ - c₂) (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

end Syz
end KDV
