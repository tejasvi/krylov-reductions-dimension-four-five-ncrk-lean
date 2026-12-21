import KDV.SpecSyzGen
import KDV.Prop31Comp
import KDV.Span1

/-!
# Generic lemmas for Proposition 3.1 on `L` (general blocks)

* `QcircG_transpose`, `RcircG_transpose`: `Q°ᵀ = C` and `R°ᵀ = D` with transposed data.
* `rq_zero_gen`: the explicit stage identities `Q(w) F_x = F_r Q°`, `Wr R(w) F_r = (R°; 0)` and `R(w) Q(w) = 0` give
  `R° Q° = 0`.
* `exists_isUnit_comp`: two linear maps `θ, ψ : K³ → M` with the same range satisfy `ψ ∘ g = θ` for an invertible
  `g`.
* `three_le_finrank_W₁`: if `3r < 2 ncrk(L)`, then `W₁ = {(Q(B), R(B))}` has dimension at least `3`
  (`[Tom26c, Theorem 1.4(1)]` via Theorem 1.3(1)).
* `hasComp_offdiag_gen`: matrices `(0  (D | 0); (R; 0)  0)` after fixed row and column operations have a
  compression of size `#rows(R) + #cols(D)`.
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

variable {K : Type} [Field K]

theorem QcircG_transpose {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (t x y : K) :
    (QcircG ε z0 P₁ P₂ t x y)ᵀ = CcircG ε z0 P₁ᵀ P₂ᵀ t x y := by
  rw [QcircG, CcircG, Matrix.transpose_fromRows]
  congr 1
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]

theorem RcircG_transpose {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (B₁ B₂ : Matrix (YI ε) (YI ε) K) (t x y : K) :
    (RcircG ε z0 B₁ B₂ t x y)ᵀ = DcircG ε z0 B₁ᵀ B₂ᵀ t x y := by
  rw [RcircG, DcircG, Matrix.transpose_fromCols]
  congr 1
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]

/-- `R° Q° = 0` from the explicit stage identities. -/
theorem rq_zero_gen {ρ β γ γ' : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {Q : Matrix (Fin ρ) (Fin β) K}
    {R : Matrix (Fin γ) (Fin ρ) K} {Fx : Matrix (Fin β) X K} {Fr : Matrix (Fin ρ) (X ⊕ Y) K}
    {Wr : Matrix (Fin γ) (Fin γ) K} {eW : Fin γ ≃ Y ⊕ Fin γ'} {Qc : Matrix (X ⊕ Y) X K} {Rc : Matrix Y (X ⊕ Y) K}
    (hQ : Q * Fx = Fr * Qc) (hR : (Wr * R * Fr).reindex eW (Equiv.refl _) = Matrix.fromRows Rc 0)
    (hRQ : R * Q = 0) : Rc * Qc = 0 := by
  have h0 : Wr * R * Fr * Qc = 0 := by
    calc Wr * R * Fr * Qc = Wr * R * (Fr * Qc) := by rw [Matrix.mul_assoc]
      _ = Wr * (R * Q) * Fx := by rw [← hQ]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRQ, Matrix.mul_zero, Matrix.zero_mul]
  have h1 : Matrix.fromRows Rc (0 : Matrix (Fin γ') (X ⊕ Y) K) * Qc = 0 := by
    rw [← hR, Matrix.reindex_apply]
    have e : (Wr * R * Fr).submatrix eW.symm (Equiv.refl (X ⊕ Y)).symm * Qc =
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

/-- **Coefficients**: maps `θ, ψ : K³ → M` with the same range satisfy `ψ (g c) = θ c` for an invertible `g`. -/
theorem exists_isUnit_comp {M : Type} [AddCommGroup M] [Module K M] (θ ψ : (Fin 3 → K) →ₗ[K] M)
    (h : LinearMap.range θ = LinearMap.range ψ) :
    ∃ g : Matrix (Fin 3) (Fin 3) K, IsUnit g.det ∧ ∀ c, ψ (g *ᵥ c) = θ c := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker θ)
  have hk : finrank K (LinearMap.ker θ) = finrank K (LinearMap.ker ψ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker θ
    have h2 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [h] at h1
    omega
  let κ : LinearMap.ker θ ≃ₗ[K] LinearMap.ker ψ := LinearEquiv.ofFinrankEq _ _ hk
  obtain ⟨σ, hσ⟩ := ψ.rangeRestrict.exists_rightInverse_of_surjective ψ.range_rangeRestrict
  let τ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := σ ∘ₗ (LinearEquiv.ofEq _ _ h).toLinearMap ∘ₗ θ.rangeRestrict
  have hτ : ∀ v, ψ (τ v) = θ v := by
    intro v
    have e := congrArg Subtype.val (LinearMap.congr_fun hσ ((LinearEquiv.ofEq _ _ h) (θ.rangeRestrict v)))
    simpa [τ] using e
  let G : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
    (LinearMap.ker ψ).subtype ∘ₗ κ.toLinearMap ∘ₗ (LinearMap.ker θ).projectionOnto C hC + τ
  have hG : ∀ v, ψ (G v) = θ v := by
    intro v
    have hz : ∀ u : LinearMap.ker ψ, ψ (u : Fin 3 → K) = 0 := fun u => u.2
    simp only [G, LinearMap.add_apply, map_add, LinearMap.comp_apply, Submodule.coe_subtype, hτ]
    rw [hz, zero_add]
  have hinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hθ : θ v = 0 := by rw [← hG v, LinearMap.mem_ker.mp hv, map_zero]
    have hvk : v ∈ LinearMap.ker θ := hθ
    have hτ0 : τ v = 0 := by
      have e : θ.rangeRestrict v = 0 := Subtype.ext hθ
      simp only [τ, LinearMap.comp_apply, e, map_zero]
    let v' : LinearMap.ker θ := ⟨v, hvk⟩
    have hp : (LinearMap.ker θ).projectionOnto C hC v = v' := Submodule.projectionOnto_apply_left hC v'
    have e : G v = (κ v' : Fin 3 → K) := by
      simp only [G, LinearMap.add_apply, LinearMap.comp_apply, hp, hτ0, add_zero]
      rfl
    have e2 : κ v' = 0 := by
      apply Subtype.ext
      rw [← e]
      exact LinearMap.mem_ker.mp hv
    have := κ.injective (e2.trans (map_zero κ).symm)
    exact congrArg Subtype.val this
  refine ⟨LinearMap.toMatrix' G, ?_, fun c => ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    apply hinj
    simpa [LinearMap.toMatrix'_mulVec] using hab
  · rw [LinearMap.toMatrix'_mulVec, hG]

/-- If `3r < 2 ncrk(L)`, then `W₁ = {(Q(B), R(B))}` has dimension at least `3`. -/
theorem three_le_finrank_W₁ (h2 : H_dim2) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : 3 * r < 2 * EightFifths.ncrkB L) :
    3 ≤ finrank K (L.map (Params.pr1 K r c b)) := by
  have hr : 1 ≤ r := Stage1.one_le_r L hrk (by omega)
  by_contra hlt
  have hle : Submodule.span K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)) ≤
      (L.map (Params.pr1 K r c b)).map (LinearMap.fst K _ _) := by
    rw [Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨Params.pr1 K r c b B, Submodule.mem_map_of_mem hB, rfl⟩
  have h1 := Submodule.finrank_mono hle
  have h3 := Submodule.finrank_map_le (LinearMap.fst K (Matrix (Fin r) (Fin b) K) (Matrix (Fin c) (Fin r) K))
    (L.map (Params.pr1 K r c b))
  have h4 := Span1.thm_4d_span1_of_dim2 h2 K r c b L hdim hr hA hrk (Or.inl (by omega))
  unfold EightFifths.ncrkB at hN
  omega

/-- **The compression of size `#κ + #κ'`.** -/
theorem hasComp_offdiag_gen {m n p q a a' : ℕ} {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype κ'] (e3 : Fin p ≃ ι) (eW₂ : Fin q ≃ κ' ⊕ Fin a') (eW : Fin m ≃ κ ⊕ Fin a)
    {S : Set (Matrix (Fin p ⊕ Fin m) (Fin n ⊕ Fin q) K)} {n' : Type} [Fintype n'] [DecidableEq n']
    (Pp : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) K) (Qq : Matrix (Fin n ⊕ Fin q) (n' ⊕ Fin q) K)
    (Pl : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) K) (Qr : Matrix (n' ⊕ Fin q) (Fin n ⊕ Fin q) K)
    (hP : Pl * Pp = 1) (hQ : Qq * Qr = 1)
    (h : ∀ M ∈ S, ∃ (Dc : Matrix ι κ' K) (Rc : Matrix κ n' K),
      Pp * M * Qq = Matrix.fromBlocks 0 ((Matrix.fromCols Dc 0).submatrix e3 eW₂)
        ((Matrix.fromRows Rc 0).submatrix eW id) 0) :
    Popcount.HasComp S (Fintype.card κ + Fintype.card κ') := by
  let fU : (n' ⊕ Fin q → K) →ₗ[K] (κ' → K) :=
    LinearMap.funLeft K K (fun i : κ' => Sum.inr (eW₂.symm (Sum.inl i)))
  let fV : (κ → K) →ₗ[K] (Fin p ⊕ Fin m → K) :=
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
  have hS' : Popcount.HasComp S' (Fintype.card κ + Fintype.card κ') := by
    refine ⟨LinearMap.ker fU, LinearMap.range fV, fun N hN u hu => hN u hu, ?_⟩
    have h1 : finrank K (LinearMap.range fV) ≤ Fintype.card κ := by
      have := LinearMap.finrank_range_le fV
      rwa [Module.finrank_fintype_fun_eq_card] at this
    have h2 := LinearMap.finrank_range_add_finrank_ker fU
    have h3 : finrank K (LinearMap.range fU) ≤ Fintype.card κ' := by
      have := Submodule.finrank_le (LinearMap.range fU)
      rwa [Module.finrank_fintype_fun_eq_card] at this
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  refine Popcount.HasComp.of_mul Pp Qq Pl Qr hP hQ (fun M hM => ?_) hS'
  obtain ⟨Dc, Rc, hM'⟩ := h M hM
  intro u hu
  have hu0 : ∀ i : κ', u (Sum.inr (eW₂.symm (Sum.inl i))) = 0 := fun i => congrFun hu i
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

end SyzGen
end KDV
