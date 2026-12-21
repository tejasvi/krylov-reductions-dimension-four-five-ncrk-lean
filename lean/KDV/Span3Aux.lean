import KDV.KrylovX3
import KDV.Stage1
import KDV.Thm11
import KDV.Dim2

/-!
# Tools for `[Tom26c, Theorem 1.4(3)]` from the Kronecker canonical form

Let `Q'` be a space of `(r_Q + c') × (r_Q + b')` matrices containing `A = diag(I_{r_Q}, 0)`, all of rank `≤ r_Q`,
written `B = (P Q_Q; R 0)`.

* `pencilLin`: the stacked pencil `B ↦ M_X(B) = (T₂ P E₁; R E₁)` of `KDV.Krylov` as a linear map.
* `inv_const`: an admissible `X` (the Krylov space of the generic pencil lies in `X ⊗ K(x, y)`) contains
  `Q_Q(B) u` and `P(B) Q_Q(B) u` for every `B ∈ Q'`.
* `stack_bound`: if `X` contains every `Q_Q(B) u` and `P(B) Q_Q(B) u`, then `ncrk(Q') + r_{Q_Q} ≤ r_Q + dim X`. A
  compression `(U_M, V_M)` of `M_X(Q')` gives the compression `(E₁ U_M ⊕ K^{b'}, (T₂ ⊕ 1)⁻¹ V_M)` of `Q'`, of size
  `≤ r_Q + ncrk M_X(Q')`; `M_X(Q')` has dimension `≤ 2`, so `ncrk = crk` (`H_dim2`); and at a common generic point
  `M_X(B) T₁ Q_Q(B) = 0`, so `crk M_X(Q') + r_{Q_Q} ≤ dim X`.
* `mem_W`, `kcf_dcolR`, `kcf_rankR`: for the Kronecker form `U M_i V = A_i ⊕ (⊕ L_ε) ⊕ 0` of the pencil of `R`,
  `d_col(R) ≤ dim(im A₁ + im A₂) + Σ ε ≤ 2b + Σ ε`, and some member has `rank R(B) ≥ b + Σ ε`.
-/

namespace KDV.Span3

open Matrix Module MLNC KDV.Krylov KDV.EightFifths KDV.Alpha5 KDV.Stage1

variable {K : Type} [Field K] {rq c' b' : ℕ}

/-! ### The stacked pencil as a linear map -/

/-- `B ↦ M_X(B)`. -/
noncomputable def pencilLin {s p' : ℕ} (E₁ : Matrix (Fin rq) (Fin s) K) (T₂ : Matrix (Fin p') (Fin rq) K) :
    Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K →ₗ[K] Matrix (Fin (p' + c')) (Fin s) K where
  toFun B := pencil E₁ T₂ B
  map_add' A B := by
    have e1 : (A + B).toBlocks₁₁ = A.toBlocks₁₁ + B.toBlocks₁₁ := rfl
    have e2 : (A + B).toBlocks₂₁ = A.toBlocks₂₁ + B.toBlocks₂₁ := rfl
    show pencil E₁ T₂ (A + B) = pencil E₁ T₂ A + pencil E₁ T₂ B
    unfold pencil
    rw [e1, e2, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply]
    generalize finSumFinEquiv.symm i = x
    rcases x with i' | i' <;> simp
  map_smul' t A := by
    have e1 : (t • A).toBlocks₁₁ = t • A.toBlocks₁₁ := rfl
    have e2 : (t • A).toBlocks₂₁ = t • A.toBlocks₂₁ := rfl
    show pencil E₁ T₂ (t • A) = t • pencil E₁ T₂ A
    unfold pencil
    rw [e1, e2, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply]
    generalize finSumFinEquiv.symm i = x
    rcases x with i' | i' <;> simp

theorem pencil_A {s p' : ℕ} (E₁ : Matrix (Fin rq) (Fin s) K) (T₂ : Matrix (Fin p') (Fin rq) K)
    (h21 : T₂ * E₁ = 0) :
    pencil E₁ T₂ (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) = 0 := by
  unfold pencil
  rw [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_one, h21, Matrix.zero_mul,
    Matrix.fromRows_zero]
  rfl

theorem pencil_mulVec {s p' : ℕ} (E₁ : Matrix (Fin rq) (Fin s) K) (T₂ : Matrix (Fin p') (Fin rq) K)
    (B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) (v : Fin s → K) :
    pencil E₁ T₂ B *ᵥ v =
      (Sum.elim ((T₂ * B.toBlocks₁₁ * E₁) *ᵥ v) ((B.toBlocks₂₁ * E₁) *ᵥ v)) ∘ finSumFinEquiv.symm := by
  rw [pencil, submatrix_id_mulVec, Matrix.fromRows_mulVec]

/-! ### Admissible subspaces, pointwise -/

/-- **An admissible `X` contains `Q_Q(B) u` and `P(B) Q_Q(B) u`.** -/
theorem inv_const [Infinite K] {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)} (S : Setup Q')
    {X : Submodule K (Fin rq → K)} (hX : Inv S X) :
    (∀ B ∈ Q', ∀ u, B.toBlocks₁₂ *ᵥ u ∈ X) ∧ (∀ B ∈ Q', ∀ u, B.toBlocks₁₁ *ᵥ (B.toBlocks₁₂ *ᵥ u) ∈ X) := by
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, -, -, -, -, hV, hE₁, -⟩ := Residual.exists_adapted X
  have hmem : ∀ v, T₂ *ᵥ v = 0 → v ∈ X := by
    intro v hv
    have e : v = E₁ *ᵥ (T₁ *ᵥ v) + E₂ *ᵥ (T₂ *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hE, Matrix.one_mulVec]
    rw [e, hv, Matrix.mulVec_zero, add_zero]
    exact hE₁ _
  have h0 : T₂.map (cst K) * gen S.B₁.toBlocks₁₂ S.B₂.toBlocks₁₂ = 0 := by
    apply mat_eq_zero_of_mulVec
    intro w
    rw [← Matrix.mulVec_mulVec]
    have h := hX 0 w
    rw [pow_zero, Matrix.one_mul] at h
    exact (bcSp_coords hE hV h).1
  rw [← gen_mul_left] at h0
  obtain ⟨hQ1, hQ2⟩ := gen_eq_zero h0
  have h1 : T₂.map (cst K) * gen S.B₁.toBlocks₁₁ S.B₂.toBlocks₁₁ ^ 1 * gen S.B₁.toBlocks₁₂ S.B₂.toBlocks₁₂ = 0 := by
    apply mat_eq_zero_of_mulVec
    intro w
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact (bcSp_coords hE hV (hX 1 w)).1
  have hP := eval_of_gen_mul_zero T₂ _ _ _ _ 1 h1
  have hTQ : ∀ x y : K, T₂ * (x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂) = 0 := fun x y => by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hQ1, hQ2, smul_zero, smul_zero, add_zero]
  have hblk : ∀ B ∈ Q', ∃ t x y : K, B.toBlocks₁₂ = x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂ ∧
      B.toBlocks₁₁ = t • 1 + (x • S.B₁.toBlocks₁₁ + y • S.B₂.toBlocks₁₁) := by
    intro B hB
    obtain ⟨t, x, y, rfl⟩ := S.hspan B hB
    refine ⟨t, x, y, ?_, ?_⟩
    · ext i j
      simp [Matrix.toBlocks₁₂, Aq]
    · ext i j
      simp [Matrix.toBlocks₁₁, Aq, add_assoc]
  constructor
  · intro B hB u
    obtain ⟨t, x, y, hQ, -⟩ := hblk B hB
    apply hmem
    rw [Matrix.mulVec_mulVec, hQ, hTQ, Matrix.zero_mulVec]
  · intro B hB u
    obtain ⟨t, x, y, hQ, hP'⟩ := hblk B hB
    apply hmem
    have e : T₂ * (t • (1 : Matrix (Fin rq) (Fin rq) K) + (x • S.B₁.toBlocks₁₁ + y • S.B₂.toBlocks₁₁)) *
        (x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂) = t • (T₂ * (x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂)) +
        T₂ * (x • S.B₁.toBlocks₁₁ + y • S.B₂.toBlocks₁₁) * (x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂) := by
      rw [Matrix.mul_add T₂, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have h3 := hP x y
    rw [pow_one] at h3
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, hP', e, hTQ, smul_zero, zero_add, h3, Matrix.zero_mulVec]

/-! ### The bound `ncrk(Q') + r_{Q_Q} ≤ r_Q + dim X` -/

/-- **`ncrk(Q') + r_{Q_Q} ≤ r_Q + dim X`** for `X` containing every `Q_Q(B) u` and `P(B) Q_Q(B) u`. -/
theorem stack_bound [IsAlgClosed K] (h2 : H_dim2) (Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K))
    (hdim : finrank K Q' ≤ 3) (hA : Matrix.fromBlocks 1 0 0 0 ∈ Q') (hrk : ∀ B ∈ Q', B.rank ≤ rq) (hr : 1 ≤ rq)
    (X : Submodule K (Fin rq → K)) (ha : ∀ B ∈ Q', ∀ u, B.toBlocks₁₂ *ᵥ u ∈ X)
    (hb : ∀ B ∈ Q', ∀ u, B.toBlocks₁₁ *ᵥ (B.toBlocks₁₂ *ᵥ u) ∈ X) :
    ncrkB Q' + crk (Qsp Q') ≤ rq + finrank K X := by
  have hHI := fun B (hB : B ∈ Q') => MLNC.lem_higher_id K rq c' b' Q' hA hrk B hB
  have hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hRQ : ∀ B ∈ Q', B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 0
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, h11, -, h21, h22, hV, -, hp⟩ := Residual.exists_adapted X
  rw [Fintype.card_fin] at hp
  have hET : ∀ v ∈ X, E₁ *ᵥ (T₁ *ᵥ v) = v := fun v hv => by
    have h : (E₁ * T₁ + E₂ * T₂) *ᵥ v = v := by rw [hE, Matrix.one_mulVec]
    rwa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hV v hv, Matrix.mulVec_zero,
      add_zero] at h
  -- `dim M_X(Q') ≤ 2`, so `ncrk = crk`
  have hdimM : finrank K (Q'.map (pencilLin (c' := c') (b' := b') E₁ T₂)) ≤ 2 := by
    have h := finrank_map_succ_le Q' (pencilLin E₁ T₂) hA (A_ne_zero hr) (pencil_A E₁ T₂ h21)
    omega
  have hM2 : ncrkS (Q'.map (pencilLin (c' := c') (b' := b') E₁ T₂)) =
      crk (Q'.map (pencilLin (c' := c') (b' := b') E₁ T₂)) := h2 K (p' + c') (finrank K X) _ hdimM
  -- `crk M_X + r_{Q_Q} ≤ dim X` at a common generic point
  have hcrk : crk (Q'.map (pencilLin (c' := c') (b' := b') E₁ T₂)) + crk (Qsp Q') ≤ finrank K X := by
    obtain ⟨Y₁, hY₁, hr₁⟩ := exists_crk (Q'.map (pencilLin (c' := c') (b' := b') E₁ T₂))
    obtain ⟨B₁, hB₁, rfl⟩ := Submodule.mem_map.mp hY₁
    obtain ⟨Y₂, hY₂, hr₂⟩ := exists_crk (Qsp Q')
    obtain ⟨B₂, hB₂, rfl⟩ := hY₂
    obtain ⟨B₀, hB₀, g1, g2, -⟩ := Residual.exists_generic3 Q' (pencilLin E₁ T₂) Residual.blk₁₂ Residual.blk₁₂
      hB₁ hB₂ hB₂ hr₁.symm.le (show crk (Qsp Q') ≤ (Residual.blk₁₂ B₂).rank from hr₂.symm.le) le_rfl
    have g1' : crk (Q'.map (pencilLin (c' := c') (b' := b') E₁ T₂)) ≤ (pencil E₁ T₂ B₀).rank := g1
    have g2' : crk (Qsp Q') ≤ B₀.toBlocks₁₂.rank := g2
    have hzero : pencil E₁ T₂ B₀ * (T₁ * B₀.toBlocks₁₂) = 0 := by
      apply mat_eq_zero_of_mulVec
      intro w
      have e1 : E₁ *ᵥ (T₁ *ᵥ (B₀.toBlocks₁₂ *ᵥ w)) = B₀.toBlocks₁₂ *ᵥ w := hET _ (ha B₀ hB₀ w)
      have e2 : (T₂ * B₀.toBlocks₁₁ * E₁) *ᵥ (T₁ *ᵥ (B₀.toBlocks₁₂ *ᵥ w)) = 0 := by
        rw [← Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec]
        exact hV _ (hb B₀ hB₀ w)
      have e3 : (B₀.toBlocks₂₁ * E₁) *ᵥ (T₁ *ᵥ (B₀.toBlocks₁₂ *ᵥ w)) = 0 := by
        rw [← Matrix.mulVec_mulVec, e1, Matrix.mulVec_mulVec, hRQ B₀ hB₀, Matrix.zero_mulVec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pencil_mulVec, e2, e3]
      funext i
      simp
    have hsyl := Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
    rw [Fintype.card_fin] at hsyl
    have hEQ : E₁ * (T₁ * B₀.toBlocks₁₂) = B₀.toBlocks₁₂ := by
      have h0 := mat_eq_zero_of_mulVec (E₁ * (T₁ * B₀.toBlocks₁₂) - B₀.toBlocks₁₂) fun w => by
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hET _ (ha B₀ hB₀ w), sub_self]
      exact sub_eq_zero.mp h0
    have hQ : B₀.toBlocks₁₂.rank ≤ (T₁ * B₀.toBlocks₁₂).rank := by
      calc B₀.toBlocks₁₂.rank = (E₁ * (T₁ * B₀.toBlocks₁₂)).rank := by rw [hEQ]
        _ ≤ (T₁ * B₀.toBlocks₁₂).rank := Matrix.rank_mul_le_right _ _
    omega
  -- the compression
  obtain ⟨UM, VM, hUVM, hk⟩ := Popcount.hasComp_ncrk ((Q'.map (pencilLin (c' := c') (b' := b') E₁ T₂) :
    Submodule K _) : Set (Matrix (Fin (p' + c')) (Fin (finrank K X)) K))
  rw [Fintype.card_fin] at hk
  let J : (Fin (finrank K X) → K) × (Fin b' → K) →ₗ[K] (Fin rq ⊕ Fin b' → K) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin rq) (Fin b') K K).symm.toLinearMap ∘ₗ
      E₁.mulVecLin.prodMap LinearMap.id
  have hJ : ∀ u w, J (u, w) = Sum.elim (E₁ *ᵥ u) w := fun u w => by
    funext i
    rcases i with i | i <;> rfl
  have hJinj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, w⟩ h
    rw [hJ] at h
    have hu : E₁ *ᵥ u = 0 := funext fun i => congrFun h (Sum.inl i)
    have hw : w = 0 := funext fun i => congrFun h (Sum.inr i)
    have hu' : u = 0 := by
      have := congrArg (T₁ *ᵥ ·) hu
      simpa [Matrix.mulVec_mulVec, h11] using this
    rw [hu', hw]
    rfl
  let Φ : (Fin rq ⊕ Fin c' → K) →ₗ[K] (Fin (p' + c') → K) :=
    (LinearMap.funLeft K K finSumFinEquiv.symm) ∘ₗ
      (LinearEquiv.sumArrowLequivProdArrow (Fin p') (Fin c') K K).symm.toLinearMap ∘ₗ
        ((T₂.mulVecLin ∘ₗ LinearMap.funLeft K K Sum.inl).prod (LinearMap.funLeft K K Sum.inr))
  have hΦ : ∀ f, Φ f = (Sum.elim (T₂ *ᵥ (f ∘ Sum.inl)) (f ∘ Sum.inr)) ∘ finSumFinEquiv.symm := fun f => rfl
  have hUV : ∀ B ∈ (Q' : Set (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)),
      ∀ x ∈ (UM.prod (⊤ : Submodule K (Fin b' → K))).map J, B *ᵥ x ∈ VM.comap Φ := by
    intro B hB x hx
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := Submodule.mem_map.mp hx
    have hu : u ∈ UM := (Submodule.mem_prod.mp huw).1
    rw [Submodule.mem_comap, hJ]
    have hB' : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks B).symm
    have hl : (B *ᵥ Sum.elim (E₁ *ᵥ u) w) ∘ Sum.inl = B.toBlocks₁₁ *ᵥ (E₁ *ᵥ u) + B.toBlocks₁₂ *ᵥ w := by
      conv_lhs => rw [hB']
      rw [Matrix.fromBlocks_mulVec]
      rfl
    have hr' : (B *ᵥ Sum.elim (E₁ *ᵥ u) w) ∘ Sum.inr = B.toBlocks₂₁ *ᵥ (E₁ *ᵥ u) := by
      conv_lhs => rw [hB']
      rw [Matrix.fromBlocks_mulVec, hS B hB]
      funext i
      simp
    have e : Φ (B *ᵥ Sum.elim (E₁ *ᵥ u) w) = pencil E₁ T₂ B *ᵥ u := by
      rw [hΦ, pencil_mulVec, hl, hr', Matrix.mulVec_add, hV _ (ha B hB w), add_zero]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e]
    exact hUVM _ ⟨B, hB, rfl⟩ u hu
  have h1 := HigherId2.ncrk_reindex_le (Q' : Set _) ((UM.prod (⊤ : Submodule K (Fin b' → K))).map J)
    (VM.comap Φ) hUV
  have hdU : finrank K ((UM.prod (⊤ : Submodule K (Fin b' → K))).map J) = finrank K UM + b' := by
    rw [← (Submodule.equivMapOfInjective J hJinj _).finrank_eq, HigherId2.finrank_prod', finrank_top,
      Module.finrank_fin_fun]
  have hdV : finrank K (VM.comap Φ) ≤ finrank K VM + finrank K X := by
    have k1 := Residual.finrank_comap_le Φ VM
    have k2 := Submodule.finrank_mono (inf_le_left : VM ⊓ LinearMap.range Φ ≤ VM)
    have k3 : finrank K (LinearMap.ker Φ) ≤ finrank K X := by
      let ι₀ : (Fin rq → K) →ₗ[K] (Fin rq ⊕ Fin c' → K) :=
        (LinearEquiv.sumArrowLequivProdArrow (Fin rq) (Fin c') K K).symm.toLinearMap ∘ₗ LinearMap.inl K _ _
      have hle : LinearMap.ker Φ ≤ (LinearMap.ker T₂.mulVecLin).map ι₀ := by
        intro f hf
        rw [LinearMap.mem_ker, hΦ] at hf
        have hf' : Sum.elim (T₂ *ᵥ (f ∘ Sum.inl)) (f ∘ Sum.inr) = 0 := by
          funext s
          have := congrFun hf (finSumFinEquiv s)
          simpa using this
        refine ⟨f ∘ Sum.inl, ?_, ?_⟩
        · show T₂ *ᵥ (f ∘ Sum.inl) = 0
          exact funext fun i => congrFun hf' (Sum.inl i)
        · funext s
          rcases s with i | i
          · rfl
          · exact (congrFun hf' (Sum.inr i)).symm
      have k4 := Submodule.finrank_mono hle
      have k5 := Submodule.finrank_map_le ι₀ (LinearMap.ker T₂.mulVecLin)
      have k6 := LinearMap.finrank_range_add_finrank_ker T₂.mulVecLin
      rw [Module.finrank_fin_fun] at k6
      have k7 : p' ≤ T₂.rank := by
        have e1 := Matrix.rank_mul_le_left T₂ E₂
        rw [h22, Matrix.rank_one, Fintype.card_fin] at e1
        exact e1
      have e2 : T₂.rank = finrank K (LinearMap.range T₂.mulVecLin) := rfl
      omega
    omega
  have hUMle := Submodule.finrank_le UM
  rw [Module.finrank_fin_fun] at hUMle
  unfold ncrkB
  unfold ncrkS at hM2
  omega

/-! ### The Kronecker form of `R` -/

/-- `f ↦ (Sum.elim f 0) ∘ e_R`. -/
noncomputable def ιa {m a : ℕ} {ι : Type} (eR : Fin m ≃ Fin a ⊕ ι) : (Fin a → K) →ₗ[K] (Fin m → K) :=
  (LinearMap.funLeft K K eR) ∘ₗ (LinearEquiv.sumArrowLequivProdArrow (Fin a) ι K K).symm.toLinearMap ∘ₗ
    LinearMap.inl K _ _

theorem ιa_apply {m a : ℕ} {ι : Type} (eR : Fin m ≃ Fin a ⊕ ι) (f : Fin a → K) (r : Fin m) :
    ιa eR f r = Sum.elim f 0 (eR r) :=
  rfl

/-- **Images of a pencil in Kronecker form**: `U M z ∈ ι_A(im A') + span(L-rows)`. -/
theorem mem_W {m s a bb zr z0 k : ℕ} {ε : Fin k → ℕ} {eR : Fin m ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin bb ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin m) (Fin m) K}
    {V : Matrix (Fin s) (Fin s) K} {A' : Matrix (Fin a) (Fin bb) K}
    {BD : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K} {M : Matrix (Fin m) (Fin s) K} (hVd : IsUnit V.det)
    (h : (U * M * V).reindex eR eC = Matrix.fromBlocks A' 0 0 (Matrix.fromBlocks BD 0 0 0)) (z : Fin s → K) :
    U *ᵥ (M *ᵥ z) ∈ (LinearMap.range A'.mulVecLin).map (ιa eR) ⊔
      Submodule.span K (Set.range fun σ : (Σ i, Fin (ε i)) => Pi.single (eR.symm (Sum.inr (Sum.inl σ))) (1 : K)) := by
  set γ := V⁻¹ *ᵥ z with hγ
  have hVγ : V *ᵥ γ = z := by
    rw [hγ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVd, Matrix.one_mulVec]
  have hz : U *ᵥ (M *ᵥ z) = (U * M * V) *ᵥ γ := by
    rw [← hVγ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hN : ∀ ρ, ((U * M * V) *ᵥ γ) (eR.symm ρ) = ((U * M * V).reindex eR eC *ᵥ (γ ∘ eC.symm)) ρ := by
    intro ρ
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    have : (γ ∘ eC.symm) ∘ eC.symm.symm = γ := by
      funext x
      simp
    rw [this]
    rfl
  rw [hz]
  have hsplit : (U * M * V) *ᵥ γ = ιa eR (A' *ᵥ ((γ ∘ eC.symm) ∘ Sum.inl)) +
      ((U * M * V) *ᵥ γ - ιa eR (A' *ᵥ ((γ ∘ eC.symm) ∘ Sum.inl))) := by abel
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨A' *ᵥ ((γ ∘ eC.symm) ∘ Sum.inl),
    ⟨(γ ∘ eC.symm) ∘ Sum.inl, rfl⟩, rfl⟩) (Submodule.mem_sup_right ?_)
  refine mem_span_single (fun σ => eR.symm (Sum.inr (Sum.inl σ)))
    (fun σ τ hστ => Sum.inl_injective (Sum.inr_injective (eR.symm.injective hστ))) _ fun r hr => ?_
  have hr' : r = eR.symm (eR r) := (eR.symm_apply_apply r).symm
  rw [Pi.sub_apply, ιa_apply, hr', hN, h, Matrix.fromBlocks_mulVec, eR.apply_symm_apply]
  rcases hρ : eR r with i | (σ | j)
  · simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero]
    exact sub_self _
  · exact absurd (by rw [← hρ, eR.symm_apply_apply]) (hr σ)
  · simp [Matrix.fromBlocks_mulVec]

variable {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

/-- `R(B) = x R₁ + y R₂` and `Q_Q(B) = x Q₁ + y Q₂` for `B = t A + x B₁ + y B₂`. -/
theorem blocks_lin (S : Setup Q') {B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K} (hB : B ∈ Q') :
    ∃ x y : K, B.toBlocks₂₁ = x • S.B₁.toBlocks₂₁ + y • S.B₂.toBlocks₂₁ := by
  obtain ⟨t, x, y, rfl⟩ := S.hspan B hB
  refine ⟨x, y, ?_⟩
  ext i j
  simp [Matrix.toBlocks₂₁, Aq]

/-- **`d_col R(Q') ≤ 2b + Σ ε`.** -/
theorem kcf_dcolR (S : Setup Q') {s p' : ℕ} {E₁ : Matrix (Fin rq) (Fin s) K}
    {T₁ : Matrix (Fin s) (Fin rq) K} {T₂ : Matrix (Fin p') (Fin rq) K} (hET : E₁ * T₁ = 1)
    {a bb zr z0 k : ℕ} {ε : Fin k → ℕ} {eR : Fin (p' + c') ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin bb ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin (p' + c')) (Fin (p' + c')) K}
    {V : Matrix (Fin s) (Fin s) K} {A₁ A₂ : Matrix (Fin a) (Fin bb) K} (hU : IsUnit U.det) (hVd : IsUnit V.det)
    (h₁ : (U * pencil E₁ T₂ S.B₁ * V).reindex eR eC =
      Matrix.fromBlocks A₁ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 0 0))
    (h₂ : (U * pencil E₁ T₂ S.B₂ * V).reindex eR eC =
      Matrix.fromBlocks A₂ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 0 0)) :
    dcol (Rsp Q') ≤ 2 * bb + Fintype.card (Σ i, Fin (ε i)) := by
  set W : Submodule K (Fin (p' + c') → K) :=
    (LinearMap.range A₁.mulVecLin ⊔ LinearMap.range A₂.mulVecLin).map (ιa eR) ⊔
      Submodule.span K (Set.range fun σ : (Σ i, Fin (ε i)) => Pi.single (eR.symm (Sum.inr (Sum.inl σ))) (1 : K))
    with hW
  have hWdim : finrank K W ≤ 2 * bb + Fintype.card (Σ i, Fin (ε i)) := by
    have k1 := Submodule.finrank_add_le_finrank_add_finrank
      ((LinearMap.range A₁.mulVecLin ⊔ LinearMap.range A₂.mulVecLin).map (ιa eR))
      (Submodule.span K (Set.range fun σ : (Σ i, Fin (ε i)) => Pi.single (eR.symm (Sum.inr (Sum.inl σ))) (1 : K)))
    have k2 := Submodule.finrank_map_le (ιa eR) (LinearMap.range A₁.mulVecLin ⊔ LinearMap.range A₂.mulVecLin)
    have k3 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range A₁.mulVecLin)
      (LinearMap.range A₂.mulVecLin)
    have k4 : A₁.rank ≤ bb := by simpa using A₁.rank_le_card_width
    have k5 : A₂.rank ≤ bb := by simpa using A₂.rank_le_card_width
    have k6 : finrank K (Submodule.span K (Set.range fun σ : (Σ i, Fin (ε i)) =>
        (Pi.single (eR.symm (Sum.inr (Sum.inl σ))) (1 : K) : Fin (p' + c') → K))) ≤ Fintype.card (Σ i, Fin (ε i)) :=
      finrank_range_le_card _
    have e1 : A₁.rank = finrank K (LinearMap.range A₁.mulVecLin) := rfl
    have e2 : A₂.rank = finrank K (LinearMap.range A₂.mulVecLin) := rfl
    rw [hW]
    omega
  have hmemW : ∀ (A' : Matrix (Fin a) (Fin bb) K) (BD : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K)
      (M : Matrix (Fin (p' + c')) (Fin s) K),
      (U * M * V).reindex eR eC = Matrix.fromBlocks A' 0 0 (Matrix.fromBlocks BD 0 0 0) →
      LinearMap.range A'.mulVecLin ≤ LinearMap.range A₁.mulVecLin ⊔ LinearMap.range A₂.mulVecLin →
      ∀ z, U *ᵥ (M *ᵥ z) ∈ W := by
    intro A' BD M hM hA' z
    have hle : (LinearMap.range A'.mulVecLin).map (ιa eR) ⊔ Submodule.span K (Set.range fun σ : (Σ i, Fin (ε i)) =>
        (Pi.single (eR.symm (Sum.inr (Sum.inl σ))) (1 : K) : Fin (p' + c') → K)) ≤ W :=
      sup_le_sup_right (Submodule.map_mono hA') _
    exact hle (mem_W hVd hM z)
  let π : (Fin (p' + c') → K) →ₗ[K] (Fin c' → K) :=
    LinearMap.funLeft K K (fun j : Fin c' => (finSumFinEquiv (Sum.inr j) : Fin (p' + c')))
  have hR : ∀ (Bi : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) (A' : Matrix (Fin a) (Fin bb) K)
      (BD : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K),
      (U * pencil E₁ T₂ Bi * V).reindex eR eC = Matrix.fromBlocks A' 0 0 (Matrix.fromBlocks BD 0 0 0) →
      LinearMap.range A'.mulVecLin ≤ LinearMap.range A₁.mulVecLin ⊔ LinearMap.range A₂.mulVecLin →
      ∀ z, Bi.toBlocks₂₁ *ᵥ z ∈ (W.map U⁻¹.mulVecLin).map π := by
    intro Bi A' BD hM hA' z
    have hW' := hmemW A' BD _ hM hA' (T₁ *ᵥ z)
    refine ⟨U⁻¹ *ᵥ (U *ᵥ (pencil E₁ T₂ Bi *ᵥ (T₁ *ᵥ z))), Submodule.mem_map_of_mem hW', ?_⟩
    rw [Matrix.mulVec_mulVec (M := U⁻¹), Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
    funext j
    show (pencil E₁ T₂ Bi *ᵥ (T₁ *ᵥ z)) (finSumFinEquiv (Sum.inr j)) = (Bi.toBlocks₂₁ *ᵥ z) j
    rw [pencil_mulVec]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := E₁), hET, Matrix.one_mulVec]
  have hR₁ := hR S.B₁ A₁ _ h₁ le_sup_left
  have hR₂ := hR S.B₂ A₂ _ h₂ le_sup_right
  have hle : Submodule.span K (⋃ X ∈ (Rsp Q' : Set (Matrix (Fin c') (Fin rq) K)), Set.range X.mulVecLin) ≤
      (W.map U⁻¹.mulVecLin).map π := by
    rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_iUnion] at hv
    obtain ⟨X, hX, z, rfl⟩ := hv
    obtain ⟨B, hB, rfl⟩ := hX
    obtain ⟨x, y, hxy⟩ := blocks_lin S hB
    show (Span1.TR K rq c' b' B) *ᵥ z ∈ _
    rw [Span1.TR_apply, hxy, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hR₁ z)) (Submodule.smul_mem _ _ (hR₂ z))
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_map_le π (W.map U⁻¹.mulVecLin)
  have h3 := Submodule.finrank_map_le U⁻¹.mulVecLin W
  unfold dcol
  omega

/-- **Some member has `rank R(B) ≥ b + Σ ε`.** -/
theorem kcf_rankR [Infinite K] (S : Setup Q') {s p' : ℕ} {E₁ : Matrix (Fin rq) (Fin s) K}
    {T₂ : Matrix (Fin p') (Fin rq) K} (hT₂ : T₂ = 0)
    {a bb zr z0 k : ℕ} {ε : Fin k → ℕ} {eR : Fin (p' + c') ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin bb ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin (p' + c')) (Fin (p' + c')) K}
    {V : Matrix (Fin s) (Fin s) K} {A₁ A₂ : Matrix (Fin a) (Fin bb) K}
    (h₁ : (U * pencil E₁ T₂ S.B₁ * V).reindex eR eC =
      Matrix.fromBlocks A₁ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 0 0))
    (h₂ : (U * pencil E₁ T₂ S.B₂ * V).reindex eR eC =
      Matrix.fromBlocks A₂ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 0 0))
    {x₀ y₀ : K} (hxy : (x₀ • A₁ + y₀ • A₂).rank = bb) :
    ∃ B ∈ Q', bb + Fintype.card (Σ i, Fin (ε i)) ≤ B.toBlocks₂₁.rank := by
  -- a point `(x, y₀)` with `x ≠ 0` and `rank(x A₁ + y₀ A₂) ≥ b`
  have hfin := HigherId2.finite_rank_lt (y₀ • A₂) A₁ x₀ (s := bb) (by rw [add_comm]; exact hxy.ge)
  obtain ⟨x, hxS⟩ := (hfin.union (Set.finite_singleton (0 : K))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_lt] at hxS
  obtain ⟨hxw, hx0⟩ := hxS
  obtain ⟨X, Y, hXY⟩ := HigherId2.exists_mul_mul_eq_one (x • A₁ + y₀ • A₂) (s := bb) (by rw [add_comm]; exact hxw)
  obtain ⟨Rr, hRr⟩ := Dim2.exists_rightInv_block ε hx0 y₀
  have hrk := Dim2.rank_blocks_ge (ζr := Fin zr) (ζ0 := Fin z0) (x • A₁ + y₀ • A₂)
    (x • Matrix.blockDiagonal' (fun i => LBx (ε i) (K := K)) + y₀ • Matrix.blockDiagonal' (fun i => LBy (ε i) (K := K)))
    X Y hXY Rr hRr
  rw [Fintype.card_fin] at hrk
  have hNxy : (U * (x • pencil E₁ T₂ S.B₁ + y₀ • pencil E₁ T₂ S.B₂) * V).reindex eR eC =
      Matrix.fromBlocks (x • A₁ + y₀ • A₂) 0 0
        (Matrix.fromBlocks (x • Matrix.blockDiagonal' (fun i => LBx (ε i) (K := K)) +
          y₀ • Matrix.blockDiagonal' (fun i => LBy (ε i) (K := K))) 0 0 0) := by
    have e : U * (x • pencil E₁ T₂ S.B₁ + y₀ • pencil E₁ T₂ S.B₂) * V =
        x • (U * pencil E₁ T₂ S.B₁ * V) + y₀ • (U * pencil E₁ T₂ S.B₂ * V) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    have e2 : (x • (U * pencil E₁ T₂ S.B₁ * V) + y₀ • (U * pencil E₁ T₂ S.B₂ * V)).reindex eR eC =
        x • (U * pencil E₁ T₂ S.B₁ * V).reindex eR eC + y₀ • (U * pencil E₁ T₂ S.B₂ * V).reindex eR eC := rfl
    rw [e, e2, h₁, h₂]
    simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, smul_zero, add_zero]
  refine ⟨x • S.B₁ + y₀ • S.B₂, Q'.add_mem (Q'.smul_mem x S.hB₁) (Q'.smul_mem y₀ S.hB₂), ?_⟩
  have hpen : pencil E₁ T₂ (x • S.B₁ + y₀ • S.B₂) = x • pencil E₁ T₂ S.B₁ + y₀ • pencil E₁ T₂ S.B₂ := by
    have := map_add (pencilLin (c' := c') (b' := b') E₁ T₂) (x • S.B₁) (y₀ • S.B₂)
    rw [map_smul, map_smul] at this
    exact this
  have hle1 : ((U * (x • pencil E₁ T₂ S.B₁ + y₀ • pencil E₁ T₂ S.B₂) * V).reindex eR eC).rank ≤
      (pencil E₁ T₂ (x • S.B₁ + y₀ • S.B₂)).rank := by
    rw [Matrix.rank_reindex, hpen]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle2 : (pencil E₁ T₂ (x • S.B₁ + y₀ • S.B₂)).rank ≤ (x • S.B₁ + y₀ • S.B₂).toBlocks₂₁.rank := by
    set B := x • S.B₁ + y₀ • S.B₂
    have e : pencil E₁ T₂ B = ((Matrix.fromRows (0 : Matrix (Fin p') (Fin c') K) (1 : Matrix (Fin c') (Fin c') K)) *
        (B.toBlocks₂₁ * E₁)).submatrix finSumFinEquiv.symm id := by
      rw [Matrix.fromRows_mul, Matrix.zero_mul, Matrix.one_mul]
      unfold pencil
      rw [hT₂, Matrix.zero_mul, Matrix.zero_mul]
    rw [e]
    calc (((Matrix.fromRows (0 : Matrix (Fin p') (Fin c') K) (1 : Matrix (Fin c') (Fin c') K)) *
          (B.toBlocks₂₁ * E₁)).submatrix finSumFinEquiv.symm id).rank
        = ((Matrix.fromRows (0 : Matrix (Fin p') (Fin c') K) (1 : Matrix (Fin c') (Fin c') K)) *
          (B.toBlocks₂₁ * E₁)).rank := Matrix.rank_submatrix _ finSumFinEquiv.symm (Equiv.refl _)
      _ ≤ (B.toBlocks₂₁ * E₁).rank := Matrix.rank_mul_le_right _ _
      _ ≤ B.toBlocks₂₁.rank := Matrix.rank_mul_le_left _ _
  rw [hNxy] at hle1
  omega

end KDV.Span3
