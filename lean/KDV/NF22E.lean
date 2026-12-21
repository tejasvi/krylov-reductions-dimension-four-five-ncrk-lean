import KDV.NF22D
import KDV.StageR
import KDV.Stage1

/-!
# Lemma 2.2(3): the row form, auxiliary results

For completions `C_w` of `E` and `C_r` of `F` (left-invertible), the blocks of `(S_w; S_w') R (F | F₂)`
(`blocks_row`), the columns `R F` of `R (S_r)⁻¹` (`R1_gen`), the block `S₂ Q G₂` of the normal form
(`Q21_gen`) and `R₂bot Q₂₁ = 0` (`bot_mul_zero`). For the column span `C = Σ_B im(R(B) F_r)`: the bounds
`dim C ≤ rank(R(B₀) F_r)`, `dim C ≤ |YI|` (`kt_bounds`), `crk = dim C` (`crk_eq`) and `ncrk = dim C` (`ncrk_eq`).
-/

namespace KDV.NF22

open Matrix Module MLNC StageN Krylov

variable {K : Type} [Field K]

/-- The completion of `E₁` given by an adapted splitting of `C`. -/
noncomputable def compOfAdapted {c : ℕ} {C : Submodule K (Fin c → K)} (DC : Stage1.AdaptedC C) :
    Comp DC.E₁ where
  p := DC.p'
  F₂ := DC.E₂
  S₁ := DC.T₁
  S₂ := DC.T₂
  h1 := DC.hE
  h11 := DC.hT₁E₁
  h12 := DC.hT₁E₂
  h21 := DC.hT₂E₁
  h22 := DC.hT₂E₂
  hcard := by
    have := DC.hp
    rw [Fintype.card_fin] at this ⊢
    exact this

section Blocks

variable {n m : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem blocks_row {E : Matrix (Fin n) ι K} {F : Matrix (Fin m) κ K} (Cw : Comp E) (Cf : Comp F)
    (R : Matrix (Fin n) (Fin m) K) :
    (Cw.Srow * R * Cf.Srow⁻¹).reindex Cw.e Cf.e =
      Matrix.fromBlocks (Cw.S₁ * R * F) (Cw.S₁ * R * Cf.F₂) (Cw.S₂ * R * F) (Cw.S₂ * R * Cf.F₂) := by
  rw [Cf.Srow_inv, Matrix.reindex_apply, Comp.Srow, Comp.Fcol, ← Popcount.submatrix_mul_mul,
    Matrix.submatrix_submatrix]
  simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols]
  simp only [Matrix.mul_assoc]

theorem R1_gen {F : Matrix (Fin m) κ K} (Cf : Comp F) {c : ℕ} (R : Matrix (Fin c) (Fin m) K) :
    ((R * Cf.Srow⁻¹).reindex (Equiv.refl _) Cf.e).toCols₁ = R * F := by
  rw [Cf.Srow_inv]
  ext i j
  simp only [Matrix.toCols₁_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Comp.Fcol,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.apply_symm_apply, Matrix.fromCols_apply_inl, id_eq]

theorem Q21_gen {F : Matrix (Fin m) κ K} {G : Matrix (Fin n) ι K} (Cf : Comp F) (Cg : Comp G)
    (Q : Matrix (Fin m) (Fin n) K) :
    ((Cf.Srow * Q * (Matrix.fromCols Cg.F₂ G).submatrix id (Cg.e.trans (Equiv.sumComm _ _))).reindex Cf.e
        (Cg.e.trans (Equiv.sumComm _ _))).toBlocks₂₁ = Cf.S₂ * Q * Cg.F₂ := by
  rw [Matrix.reindex_apply, Comp.Srow, ← Popcount.submatrix_mul_mul, Matrix.submatrix_submatrix]
  simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.toBlocks_fromBlocks₂₁,
    Matrix.mul_assoc]

end Blocks

theorem mul_eq_zero_of_mulVec {p ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix p ι K)
    (M : Matrix ι κ K) (h : ∀ v, X *ᵥ (M *ᵥ v) = 0) : X * M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at this

/-- `R₂bot Q₂₁ = T₂ R F₂ S₂ Q G = T₂ R (1 - F S₁) Q G = 0` once `R Q = 0` and `T₂ R F = 0`. -/
theorem bot_mul_zero {c r b n p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {F : Matrix (Fin r) ι K}
    (Cf : Comp F) (T₂ : Matrix (Fin p) (Fin c) K) (R : Matrix (Fin c) (Fin r) K) (Q : Matrix (Fin r) (Fin b) K)
    (G : Matrix (Fin b) (Fin n) K) (hRQ : R * Q = 0) (hlow : T₂ * R * F = 0) :
    T₂ * R * Cf.F₂ * (Cf.S₂ * Q * G) = 0 := by
  have h : Cf.F₂ * Cf.S₂ = 1 - F * Cf.S₁ := by rw [← Cf.h1, add_sub_cancel_left]
  have e1 : T₂ * R * Q * G = 0 := by rw [Matrix.mul_assoc T₂ R Q, hRQ, Matrix.mul_zero, Matrix.zero_mul]
  have e2 : T₂ * R * F * Cf.S₁ * Q * G = 0 := by rw [hlow, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  calc T₂ * R * Cf.F₂ * (Cf.S₂ * Q * G) = T₂ * R * (Cf.F₂ * Cf.S₂) * Q * G := by simp only [Matrix.mul_assoc]
    _ = T₂ * R * Q * G - T₂ * R * F * Cf.S₁ * Q * G := by
      rw [h]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = 0 := by rw [e1, e2, sub_zero]

section Span

variable {r c b : ℕ} {ι : Type} [Fintype ι]

/-- The column span `Σ_{B ∈ L} im(R(B) F)`. -/
noncomputable def Cspan (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (F : Matrix (Fin r) ι K) :
    Submodule K (Fin c → K) :=
  Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    Set.range (B.toBlocks₂₁ * F).mulVecLin)

variable {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)} {F : Matrix (Fin r) ι K}

theorem mem_Cspan {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) (v : ι → K) :
    (B.toBlocks₂₁ * F) *ᵥ v ∈ Cspan L F :=
  Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨B, hB, v, rfl⟩)

theorem low_zero [DecidableEq ι] {C : Submodule K (Fin c → K)} (DC : Stage1.AdaptedC C) (hC : Cspan L F ≤ C)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) : DC.T₂ * B.toBlocks₂₁ * F = 0 := by
  rw [Matrix.mul_assoc]
  exact mul_eq_zero_of_mulVec _ _ fun v => DC.hC _ (hC (mem_Cspan hB v))

theorem rank_le_Cspan {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    (B.toBlocks₂₁ * F).rank ≤ finrank K (Cspan L F) := by
  show finrank K (LinearMap.range (B.toBlocks₂₁ * F).mulVecLin) ≤ _
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact mem_Cspan hB v

/-- `crk(R F) = dim C` once some member attains `dim C`. -/
theorem crk_eq {B₀ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (h₀ : B₀ ∈ L)
    (hk : finrank K (Cspan L F) ≤ (B₀.toBlocks₂₁ * F).rank) :
    sSup ((fun B => (B.toBlocks₂₁ * F).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) =
      finrank K (Cspan L F) := by
  have hbdd : ∀ n ∈ (fun B => (B.toBlocks₂₁ * F).rank) ''
      (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)), n ≤ finrank K (Cspan L F) := by
    rintro _ ⟨B, hB, rfl⟩
    exact rank_le_Cspan hB
  exact le_antisymm (csSup_le ⟨_, B₀, h₀, rfl⟩ hbdd) (hk.trans (le_csSup ⟨_, hbdd⟩ ⟨B₀, h₀, rfl⟩))

/-- `ncrk(R F) = dim C` once some member attains `dim C`. -/
theorem ncrk_eq {m' : ℕ} (e : ι ≃ Fin m') {B₀ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (h₀ : B₀ ∈ L)
    (hk : finrank K (Cspan L F) ≤ (B₀.toBlocks₂₁ * F).rank) :
    ncrkOver K ((fun B => (B.toBlocks₂₁ * F).reindex (Equiv.refl _) e) ''
      (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = finrank K (Cspan L F) := by
  refine le_antisymm (Popcount.ncrk_le_of_hasComp _ ⟨⊤, Cspan L F, ?_, ?_⟩) ?_
  · rintro _ ⟨B, hB, rfl⟩ u -
    dsimp only
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id]
    exact mem_Cspan hB _
  · rw [finrank_top, Module.finrank_fin_fun, Fintype.card_fin, Nat.sub_self, add_zero]
  · obtain ⟨U, V, hUV, hc⟩ := Popcount.hasComp_ncrk ((fun B => (B.toBlocks₂₁ * F).reindex (Equiv.refl _) e) ''
      (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
    have h1 := CrkS.rank_le_of_maps _ U V (hUV _ ⟨B₀, h₀, rfl⟩)
    rw [Matrix.rank_reindex] at h1
    have h2 := Submodule.finrank_le U
    rw [Module.finrank_fin_fun] at h2
    rw [Fintype.card_fin] at h1 hc
    omega

end Span

end KDV.NF22
