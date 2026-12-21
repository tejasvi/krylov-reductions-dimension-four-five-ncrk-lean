import KDV.KryKA

/-!
# Lemma 2.2(2), the Krylov-space step (`stmt_krylov_kernel`)

`concl_terminal` derives the conclusion at a terminal admissible subspace (stacked pencil without injective part);
`concl_loop` runs the Krylov loop (strong induction on `dim X`, shrinking by `Krylov.shrink`) from `X = K^{r_Q}`,
with the Kronecker canonical form `KDV.kcf`; `krylov_kernel` proves `stmt_krylov_kernel`.
-/

namespace KDV
namespace KryK

open Matrix Module MLNC Krylov

variable {K : Type} [Field K] {rq c' b' : ℕ}

/-- The conclusion of `stmt_krylov_kernel` for `Q'` and the coordinates `B₁, B₂`. -/
def KerConcl (Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K))
    (B₁ B₂ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) : Prop :=
  ∃ (s q : ℕ) (eS : Fin rq ≃ Fin s ⊕ Fin q) (C : Matrix (Fin rq) (Fin rq) K) (k z0 zr : ℕ) (ε : Fin k → ℕ)
    (eC : Fin s ≃ (Σ i, Fin (ε i + 1)) ⊕ Fin z0) (eR : Fin q ⊕ Fin c' ≃ (Σ i, Fin (ε i)) ⊕ Fin zr)
    (U : Matrix (Fin q ⊕ Fin c') (Fin q ⊕ Fin c') K),
    (∀ i, 1 ≤ ε i) ∧ IsUnit C.det ∧ IsUnit U.det ∧
    (U * stackedNF eS C B₁).reindex eR eC =
      Matrix.fromRows (Krylov.LpadX ε z0) (0 : Matrix (Fin zr) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K) ∧
    (U * stackedNF eS C B₂).reindex eR eC =
      Matrix.fromRows (Krylov.LpadY ε z0) (0 : Matrix (Fin zr) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K) ∧
    (∀ v ∈ krylovSp B₁ B₂, ∀ i : Fin q, (C.map (Krylov.cst K) *ᵥ v) (eS.symm (Sum.inr i)) = 0) ∧
    finrank (Krylov.GF K) (LinearMap.ker (Krylov.gen (stackedNF eS C B₁) (stackedNF eS C B₂)).mulVecLin) +
      Fintype.card (Σ i, Fin (ε i)) = s ∧
    finrank (Krylov.GF K) (krylovSp B₁ B₂) ≤
      finrank (Krylov.GF K) (LinearMap.ker (Krylov.gen (stackedNF eS C B₁) (stackedNF eS C B₂)).mulVecLin) ∧
    sSup ((fun X : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => X.toBlocks₁₂.rank) '' Q') ≤
      finrank (Krylov.GF K) (krylovSp B₁ B₂)

variable {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

/-- **The conclusion at a terminal admissible subspace.** -/
theorem concl_terminal [Infinite K] (S : Setup Q') (hA : Aq K rq c' b' ∈ Q')
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0)
    {X : Submodule K (Fin rq → K)} (hX : Inv S X) {s p' : ℕ} {E₁ : Matrix (Fin rq) (Fin s) K}
    {E₂ : Matrix (Fin rq) (Fin p') K} {T₁ : Matrix (Fin s) (Fin rq) K} {T₂ : Matrix (Fin p') (Fin rq) K}
    (hE : E₁ * T₁ + E₂ * T₂ = 1) (hT₁E₁ : T₁ * E₁ = 1) (hT₁E₂ : T₁ * E₂ = 0) (hT₂E₁ : T₂ * E₁ = 0)
    (hT₂E₂ : T₂ * E₂ = 1) (hV : ∀ v ∈ X, T₂ *ᵥ v = 0) (hp : s + p' = rq)
    {a zr z0 k : ℕ} {ε : Fin k → ℕ} {eR : Fin (p' + c') ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin (p' + c')) (Fin (p' + c')) K}
    {V : Matrix (Fin s) (Fin s) K} {A₁ A₂ : Matrix (Fin a) (Fin 0) K} (hε : ∀ i, 1 ≤ ε i) (hU : IsUnit U.det)
    (hVd : IsUnit V.det)
    (h₁ : (U * pencil E₁ T₂ S.B₁ * V).reindex eR eC =
      Matrix.fromBlocks A₁ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 0 0))
    (h₂ : (U * pencil E₁ T₂ S.B₂ * V).reindex eR eC =
      Matrix.fromBlocks A₂ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 0 0)) :
    KerConcl Q' S.B₁ S.B₂ := by
  -- the conjugation `C = (V⁻¹ T₁; T₂)`, with inverse `(E₁ V | E₂)`
  obtain ⟨eS⟩ : Nonempty (Fin rq ≃ Fin s ⊕ Fin p') := ⟨(finSumFinEquiv.trans (finCongr hp)).symm⟩
  have hRC : Matrix.fromRows (V⁻¹ * T₁) T₂ * Matrix.fromCols (E₁ * V) E₂ = 1 := by
    rw [Matrix.fromRows_mul_fromCols]
    have e1 : V⁻¹ * T₁ * (E₁ * V) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc T₁, hT₁E₁, Matrix.one_mul, Matrix.nonsing_inv_mul _ hVd]
    have e2 : V⁻¹ * T₁ * E₂ = 0 := by rw [Matrix.mul_assoc, hT₁E₂, Matrix.mul_zero]
    have e3 : T₂ * (E₁ * V) = 0 := by rw [← Matrix.mul_assoc, hT₂E₁, Matrix.zero_mul]
    rw [e1, e2, e3, hT₂E₂, Matrix.fromBlocks_one]
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin rq) (Fin rq) K,
      C = (Matrix.fromRows (V⁻¹ * T₁) T₂).reindex eS.symm (Equiv.refl _) := ⟨_, rfl⟩
  have hCC : C * (Matrix.fromCols (E₁ * V) E₂).reindex (Equiv.refl _) eS.symm = 1 := by
    rw [hC, rmr, hRC, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  have hCd : IsUnit C.det := Matrix.isUnit_det_of_right_inverse hCC
  -- the stacked block is the stacked pencil `M_X` times `V`
  have hst : ∀ B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K, stackedNF eS C B =
      (pencil E₁ T₂ B * V).reindex finSumFinEquiv.symm (Equiv.refl _) := by
    intro B
    rw [hC, stackedNF_eq eS _ _ hRC B, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_fromCols, Matrix.toCols₁_fromCols]
    ext r j
    have e : ((pencil E₁ T₂ B * V).reindex finSumFinEquiv.symm (Equiv.refl _)) r j =
        (Matrix.fromRows (T₂ * B.toBlocks₁₁ * E₁) (B.toBlocks₂₁ * E₁) * V)
          (finSumFinEquiv.symm (finSumFinEquiv r)) j := rfl
    rw [e, Equiv.symm_apply_apply, Matrix.fromRows_mul]
    simp only [Matrix.mul_assoc]
  have hgst : gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂) =
      (gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂) * V.map (cst K)).reindex finSumFinEquiv.symm (Equiv.refl _) := by
    rw [hst, hst, gen_reindex, gen_mul_right]
  -- the Krylov space
  have hKX : krylovSp S.B₁ S.B₂ ≤ bcSp X := by
    rw [krylovSp, Submodule.span_le]
    intro v hv
    obtain ⟨j, w, rfl⟩ := Set.mem_iUnion.1 hv
    exact hX j w
  have hkill : ∀ v ∈ krylovSp S.B₁ S.B₂,
      gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂) *ᵥ (T₁.map (cst K) *ᵥ v) = 0 := by
    intro v hv
    have hle : krylovSp S.B₁ S.B₂ ≤ LinearMap.ker ((gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂)).mulVecLin ∘ₗ
        (T₁.map (cst K)).mulVecLin) := by
      rw [krylovSp, Submodule.span_le]
      intro u hu
      obtain ⟨j, w, rfl⟩ := Set.mem_iUnion.1 hu
      exact pencil_kills_krylov S hHI hX hE hV j w
    exact hle hv
  -- `(I2)`: the Krylov vectors vanish on `S_col`
  have hI2 : ∀ v ∈ krylovSp S.B₁ S.B₂, ∀ i : Fin p', (C.map (cst K) *ᵥ v) (eS.symm (Sum.inr i)) = 0 := by
    intro v hv i
    have e : (C.map (cst K) *ᵥ v) (eS.symm (Sum.inr i)) =
        ((Matrix.fromRows (V⁻¹ * T₁) T₂).map (cst K) *ᵥ v) (eS (eS.symm (Sum.inr i))) := by
      subst hC
      rfl
    rw [e, Equiv.apply_symm_apply]
    exact congrFun (bcSp_coords hE hV (hKX hv)).1 i
  -- `v ↦ V⁻¹ T₁ v` maps `𝒦` injectively into `ker M*`
  have hφ : ∀ v ∈ krylovSp S.B₁ S.B₂, ((V⁻¹ * T₁).map (cst K)).mulVecLin v ∈
      LinearMap.ker (gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂)).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker]
    show gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂) *ᵥ ((V⁻¹ * T₁).map (cst K) *ᵥ v) = 0
    have h0 : (gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂) * V.map (cst K)) *ᵥ ((V⁻¹ * T₁).map (cst K) *ᵥ v) = 0 := by
      rw [Matrix.map_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc (V.map (cst K)),
        ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hVd, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
        ← Matrix.mulVec_mulVec, hkill v hv]
    rw [hgst]
    funext r
    exact congrFun h0 (finSumFinEquiv r)
  let f : krylovSp S.B₁ S.B₂ →ₗ[GF K]
      LinearMap.ker (gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂)).mulVecLin :=
    (((V⁻¹ * T₁).map (cst K)).mulVecLin.domRestrict (krylovSp S.B₁ S.B₂)).codRestrict _ (fun v => hφ v v.2)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : (V⁻¹ * T₁).map (cst K) *ᵥ (v : Fin rq → GF K) = 0 := congrArg Subtype.val hv
    have h2 : T₁.map (cst K) *ᵥ (v : Fin rq → GF K) = 0 := by
      have e : T₁.map (cst K) = V.map (cst K) * (V⁻¹ * T₁).map (cst K) := by
        rw [← Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVd, Matrix.one_mul]
      rw [e, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    have h3 := (bcSp_coords hE hV (hKX v.2)).2
    rw [h2, Matrix.mulVec_zero] at h3
    exact Subtype.ext h3.symm
  have hKker := LinearMap.finrank_le_finrank_of_injective hinj
  -- the terminal form
  have hUM : ∀ B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K,
      U.reindex finSumFinEquiv.symm finSumFinEquiv.symm * stackedNF eS C B =
        (U * pencil E₁ T₂ B * V).reindex finSumFinEquiv.symm (Equiv.refl _) := by
    intro B
    rw [hst B, rmr, Matrix.mul_assoc]
  have hf₁ : (U.reindex finSumFinEquiv.symm finSumFinEquiv.symm * stackedNF eS C S.B₁).reindex
      (finSumFinEquiv.trans (eR.trans (rowE a zr))) (eC.trans colE0) =
      Matrix.fromRows (Krylov.LpadX ε z0) (0 : Matrix (Fin (a + zr)) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K) := by
    rw [hUM, reindex_reindex_trans, term_form _ _ eR eC A₁ h₁]
    rfl
  have hf₂ : (U.reindex finSumFinEquiv.symm finSumFinEquiv.symm * stackedNF eS C S.B₂).reindex
      (finSumFinEquiv.trans (eR.trans (rowE a zr))) (eC.trans colE0) =
      Matrix.fromRows (Krylov.LpadY ε z0) (0 : Matrix (Fin (a + zr)) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K) := by
    rw [hUM, reindex_reindex_trans, term_form _ _ eR eC A₂ h₂]
    rfl
  have hUn : IsUnit (U.reindex finSumFinEquiv.symm finSumFinEquiv.symm).det := by
    rwa [Matrix.det_reindex_self]
  -- `dim ker M* = s − r₁`
  have hrank : (gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂)).rank = Fintype.card (Σ i, Fin (ε i)) := by
    have e1 : ((U.reindex finSumFinEquiv.symm finSumFinEquiv.symm).map (cst K) *
        gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂)).reindex
          (finSumFinEquiv.trans (eR.trans (rowE a zr))) (eC.trans colE0) =
        Matrix.fromRows (Matrix.fromCols (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K)))
          (0 : Matrix (Σ i, Fin (ε i)) (Fin z0) (GF K)))
          (0 : Matrix (Fin (a + zr)) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (GF K)) := by
      rw [← gen_mul_left, ← gen_reindex, hf₁, hf₂, gen_fromRows, gen_zero, LpadX, LpadY, gen_fromCols,
        gen_blockDiagonal', gen_zero]
    have e2 := congrArg Matrix.rank e1
    rw [Matrix.rank_reindex, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map hUn), rank_fromRows_zero',
      rank_fromCols_zero', rank_gen_blockL] at e2
    exact e2
  have hkerdim : finrank (GF K) (LinearMap.ker (gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂)).mulVecLin) +
      Fintype.card (Σ i, Fin (ε i)) = s := by
    have k := LinearMap.finrank_range_add_finrank_ker (gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂)).mulVecLin
    rw [Module.finrank_fin_fun] at k
    have e : (gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂)).rank =
        finrank (GF K) (LinearMap.range (gen (stackedNF eS C S.B₁) (stackedNF eS C S.B₂)).mulVecLin) := rfl
    omega
  -- `r_{Q_Q} ≤ rank Q_Q(x, y) ≤ dim 𝒦`
  have hbdd : BddAbove ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) ''
      (Q' : Set _)) :=
    ⟨b', by rintro _ ⟨Y, -, rfl⟩; simpa using Y.toBlocks₁₂.rank_le_card_width⟩
  obtain ⟨Y₃, hY₃, hY₃r⟩ := Nat.sSup_mem
    (s := (fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' (Q' : Set _))
    ⟨_, _, hA, rfl⟩ hbdd
  have hrQQ : sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' (Q' : Set _)) ≤
      (QQg S).rank := by
    rw [← hY₃r]
    obtain ⟨t, x, y, rfl⟩ := S.hspan Y₃ hY₃
    have e : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂ = x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂ := by
      ext i j
      simp [Matrix.toBlocks₁₂, Aq]
    show (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂.rank ≤ _
    rw [e]
    have := rank_eval_le ![x, y] S.B₁.toBlocks₁₂ S.B₂.toBlocks₁₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact this
  have hQK : (QQg S).rank ≤ finrank (GF K) (krylovSp S.B₁ S.B₂) := by
    apply Submodule.finrank_mono
    rintro _ ⟨w, rfl⟩
    apply Submodule.subset_span
    refine Set.mem_iUnion.2 ⟨0, w, ?_⟩
    show (gen S.B₁.toBlocks₁₁ S.B₂.toBlocks₁₁ ^ 0 * gen S.B₁.toBlocks₁₂ S.B₂.toBlocks₁₂) *ᵥ w = QQg S *ᵥ w
    rw [pow_zero, Matrix.one_mul]
    rfl
  exact ⟨s, p', eS, C, k, z0, a + zr, ε, eC.trans colE0, finSumFinEquiv.trans (eR.trans (rowE a zr)),
    U.reindex finSumFinEquiv.symm finSumFinEquiv.symm, hε, hCd, hUn, hf₁, hf₂, hI2, hkerdim, hKker,
    hrQQ.trans hQK⟩

/-- **The Krylov loop** down to a terminal admissible subspace. -/
theorem concl_loop [IsAlgClosed K] (S : Setup Q') (hA : Aq K rq c' b' ∈ Q')
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0) :
    ∀ (n : ℕ) (X : Submodule K (Fin rq → K)), finrank K X = n → Inv S X → KerConcl Q' S.B₁ S.B₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hXn hX
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, h11, h12, h21, h22, hV, -, hp⟩ := Residual.exists_adapted X
  rw [Fintype.card_fin] at hp
  obtain ⟨a, bb, zr, z0, k, ε, eR, eC, U, V, A₁, A₂, hε, hU, hVd, h₁, h₂, x₀, y₀, hxy⟩ :=
    KDV.kcf K (p' + c') (finrank K X) (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂)
  rcases Nat.eq_zero_or_pos bb with hb | hb
  · subst hb
    exact concl_terminal S hA hHI hX hE h11 h12 h21 h22 hV hp hε hU hVd h₁ h₂
  · refine ih _ ?_ _ rfl (shrink S hHI hX hE hV hVd h₁ h₂ hxy)
    have h1 : finrank K (Submodule.span K (Set.range fun y : (Σ i, Fin (ε i + 1)) ⊕ Fin z0 =>
        (E₁ * V) *ᵥ (Pi.single (eC.symm (Sum.inr y)) (1 : K) : Fin (finrank K X) → K))) ≤
        Fintype.card ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) :=
      finrank_range_le_card _
    have h2 := Fintype.card_congr eC
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at h2
    omega

/-- **Lemma 2.2(2), the Krylov-space step** (`stmt_krylov_kernel`). -/
theorem krylov_kernel : stmt_krylov_kernel := by
  intro K _ _ rq c' b' Q' hA hrk B₁ B₂ hB₁ hB₂ hspan
  have hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0 :=
    fun B hB => (MLNC.lem_higher_id K rq c' b' Q' hA hrk B hB).2
  let S : Setup Q' := ⟨B₁, B₂, hB₁, hB₂, hspan⟩
  exact concl_loop S hA hHI rq ⊤ (by rw [finrank_top, Module.finrank_fin_fun]) (inv_top S)

end KryK
end KDV
