import KDV.Span3Aux

/-!
# `[Tom26c, Theorem 1.4(3)]` from the Kronecker canonical form (`H_span3`)

For a matrix space `L` of dimension `≤ 3` over an algebraically closed field with maximal rank `r_Q`:
`d_col(L) ≤ 3 (2 r_Q − ncrk L)` and `d_row(L) ≤ 3 (2 r_Q − ncrk L)` ([Tom26c, Theorem 1.4(3)]).

If `r_Q = 0`, then `L = 0`. Otherwise normalize a member of rank `r_Q` to `A = diag(I_{r_Q}, 0)`
(`d_col` and `ncrk` can only grow, `Thm11`), write `B = (P Q_Q; R 0)` and `r_{Q_Q} = crk Q_Q(L)`. Put the pencil of
`R` in Kronecker form `A_i ⊕ (⊕ L_ε) ⊕ 0` with injective part of width `b` and `r₁ = Σ ε` (`H_KCF`, applied to the
stacked pencil of `X = K^{r_Q}`):

* (I) `ncrk L ≤ r_Q + r_{Q_Q}` (Lemma 3.1(2) and `H_dim2` for `Q_Q(L)`), and `r_{Q_Q} ≤ r_Q − b − r₁`, since some
  member has `rank R ≥ b + r₁` and `R Q_Q = 0` (at a common generic point);
* (II) `ncrk L + r_{Q_Q} ≤ 2 r_Q − b`: generically the injective part kills the Krylov vectors, so the non-injective
  columns span an admissible `X` of dimension `≤ r_Q − b` (`Krylov.shrink`) containing all `Q_Q(B) u` and
  `P(B) Q_Q(B) u` (`inv_const`), and `stack_bound` applies;
* `d_col(L) ≤ r_Q + d_col(R) ≤ r_Q + 2b + r₁` (`Stage1.ineq_col`, `kcf_dcolR`).

Then `3 ncrk L ≤ 2 (r_Q + r_{Q_Q}) + (2 r_Q − b − r_{Q_Q}) ≤ 5 r_Q − 2b − r₁`, i.e.
`3 (2 r_Q − ncrk L) ≥ r_Q + 2b + r₁ ≥ d_col(L)`. The row bound is the column bound for `Lᵀ`.
-/

namespace KDV.Span3

open Matrix Module MLNC MLNC.Popcount KDV.Krylov KDV.EightFifths KDV.Alpha5 KDV.Stage1

variable {K : Type} [Field K]

/-- **The column bound for a normalized space.** -/
theorem col_bound_norm [IsAlgClosed K] (hK : H_KCF) (h2 : H_dim2) {rq c' b' : ℕ}
    (Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)) (hdim : finrank K Q' ≤ 3)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ Q') (hrk : ∀ B ∈ Q', B.rank ≤ rq) (hr : 1 ≤ rq) :
    (finrank K (Submodule.span K (⋃ B ∈ (Q' : Set (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)),
      Set.range B.mulVecLin)) : ℤ) ≤ 3 * (2 * rq - ncrkB Q') := by
  have hHI := fun B (hB : B ∈ Q') => MLNC.lem_higher_id K rq c' b' Q' hA hrk B hB
  have hHI' : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0 := fun B hB => (hHI B hB).2
  have hRQ : ∀ B ∈ Q', B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 0
  obtain ⟨S⟩ := exists_setup hA (A_ne_zero hr) hdim
  -- the Kronecker form of the pencil of `R`, through the stacked pencil of `X = K^{r_Q}`
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, -, -, -, -, hV, -, -⟩ :=
    Residual.exists_adapted (⊤ : Submodule K (Fin rq → K))
  have hT₂ : T₂ = 0 := mat_eq_zero_of_mulVec T₂ fun w => hV w Submodule.mem_top
  have hET : E₁ * T₁ = 1 := by rw [← hE, hT₂, Matrix.mul_zero, add_zero]
  obtain ⟨a, bb, zr, z0, k, ε, eR, eC, U, V, A₁, A₂, -, hU, hVd, h₁, h₂, x₀, y₀, hxy⟩ :=
    hK K (p' + c') (finrank K (⊤ : Submodule K (Fin rq → K))) (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂)
  -- (II): the admissible subspace of the non-injective columns
  obtain ⟨X', hX', hXdim⟩ : ∃ X' : Submodule K (Fin rq → K), Inv S X' ∧ finrank K X' + bb ≤ rq :=
    ⟨_, shrink S hHI' (inv_top S) hE hV hVd h₁ h₂ hxy, by
      refine le_trans (Nat.add_le_add_right (finrank_range_le_card _) bb) ?_
      have h2' := Fintype.card_congr eC
      rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, finrank_top, Module.finrank_fin_fun] at h2'
      omega⟩
  obtain ⟨ha, hb⟩ := inv_const S hX'
  have hII := stack_bound h2 Q' hdim hA hrk hr X' ha hb
  -- (I): `ncrk ≤ r_Q + r_{Q_Q}`
  have hdQ : finrank K (Qsp Q') ≤ 2 := by
    have h := finrank_map_succ_le Q' (Span1.TQ K rq c' b') hA (A_ne_zero hr) (by ext i j; rfl)
    show finrank K (Q'.map (Span1.TQ K rq c' b')) ≤ 2
    omega
  have hQQ : ncrkS (Qsp Q') = crk (Qsp Q') := h2 K rq b' (Qsp Q') hdQ
  have hH2 : ncrkB Q' ≤ rq + min (ncrkS (Qsp Q')) (ncrkS (Rsp Q')) := (lem_higher_id_2 K rq c' b' Q' hA hrk).2
  have hI : ncrkB Q' ≤ rq + crk (Qsp Q') := by
    have := hH2.trans (Nat.add_le_add_left (min_le_left _ _) _)
    omega
  -- `r_{Q_Q} ≤ r_Q − b − r₁`
  obtain ⟨BR, hBR, hrkR⟩ := kcf_rankR S hT₂ h₁ h₂ hxy
  obtain ⟨Y₂, hY₂, hr₂⟩ := exists_crk (Qsp Q')
  obtain ⟨BQ, hBQ, rfl⟩ := hY₂
  obtain ⟨B₀, hB₀, g1, g2, -⟩ := Residual.exists_generic3 Q' Residual.blk₂₁ Residual.blk₁₂ Residual.blk₁₂
    hBR hBQ hBQ (show bb + Fintype.card (Σ i, Fin (ε i)) ≤ (Residual.blk₂₁ BR).rank from hrkR)
    (show crk (Qsp Q') ≤ (Residual.blk₁₂ BQ).rank from hr₂.symm.le) le_rfl
  have g1' : bb + Fintype.card (Σ i, Fin (ε i)) ≤ B₀.toBlocks₂₁.rank := g1
  have g2' : crk (Qsp Q') ≤ B₀.toBlocks₁₂.rank := g2
  have hsyl := Matrix.rank_add_rank_le_card_of_mul_eq_zero (hRQ B₀ hB₀)
  rw [Fintype.card_fin] at hsyl
  -- `d_col ≤ r_Q + d_col R ≤ r_Q + 2b + r₁`
  have hC := kcf_dcolR S hET hU hVd h₁ h₂
  have hcol := ineq_col Q' hA hrk
  omega

/-- The span of the column spaces does not shrink under `M ↦ P M Q` with `Pl P = 1`, `Q Qr = 1`. -/
theorem dcol_le_mul {c b : ℕ} {m n : Type} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix (Fin c) (Fin b) K)) (P : Matrix m (Fin c) K)
    (Q : Matrix (Fin b) n K) (Pl : Matrix (Fin c) m K) (Qr : Matrix n (Fin b) K)
    (hPl : Pl * P = 1) (hQr : Q * Qr = 1) (L₂ : Set (Matrix m n K))
    (hL₂ : ∀ B ∈ L, P * B * Q ∈ L₂) :
    dcol L ≤ finrank K (Submodule.span K (⋃ B ∈ L₂, Set.range B.mulVecLin)) := by
  have hinj : Function.Injective P.mulVecLin := by
    intro x y hxy
    have h := congrArg (fun z => Pl *ᵥ z) hxy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPl, Matrix.one_mulVec] at h
    exact h
  have hle : (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range B.mulVecLin)).map
      P.mulVecLin ≤ Submodule.span K (⋃ B ∈ L₂, Set.range B.mulVecLin) := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro x hx
    obtain ⟨B, hB, w, rfl⟩ := Set.mem_iUnion₂.mp hx
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span (Set.mem_biUnion (hL₂ B hB) ⟨Qr *ᵥ w, ?_⟩)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQr, Matrix.mul_one]
  calc dcol L = finrank K ((Submodule.span K
        (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range B.mulVecLin)).map P.mulVecLin) :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)
    _ ≤ _ := Submodule.finrank_mono hle

/-- **The column bound** `d_col(L) ≤ 3 (2 crk L − ncrk L)` for `dim L ≤ 3`. -/
theorem col_bound [IsAlgClosed K] (hK : H_KCF) (h2 : H_dim2) {c b : ℕ} (L : Submodule K (Matrix (Fin c) (Fin b) K))
    (hdim : finrank K L ≤ 3) : (dcol L : ℤ) ≤ 3 * (2 * crk L - ncrkS L) := by
  rcases Nat.eq_zero_or_pos (crk L) with h0 | hpos
  · -- every member vanishes
    have hB0 : ∀ B ∈ L, B = 0 := by
      intro B hB
      have h := le_crk L hB
      rw [h0] at h
      have hr0 : finrank K (LinearMap.range B.mulVecLin) = 0 := Nat.le_zero.mp h
      rw [Submodule.finrank_eq_zero] at hr0
      exact mat_eq_zero_of_mulVec B fun w => by
        have hw : B *ᵥ w ∈ LinearMap.range B.mulVecLin := ⟨w, rfl⟩
        rwa [hr0, Submodule.mem_bot] at hw
    have hd : dcol L = 0 := by
      unfold dcol
      rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot]
      intro x hx
      obtain ⟨B, hB, w, rfl⟩ := Set.mem_iUnion₂.mp hx
      rw [hB0 B hB]
      simp
    have hn : ncrkS L = 0 := by
      have h := ncrk_le_of_hasComp (L : Set (Matrix (Fin c) (Fin b) K)) (k := 0) ⟨⊤, ⊥, fun B hB u _ => by
        rw [hB0 B hB, Matrix.zero_mulVec]
        exact Submodule.zero_mem _, by
        rw [finrank_bot, finrank_top, Module.finrank_fintype_fun_eq_card]
        omega⟩
      exact Nat.le_zero.mp h
    omega
  · have hbdd : BddAbove ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) :=
      ⟨b, by rintro _ ⟨X, -, rfl⟩; simpa using X.rank_le_card_width⟩
    obtain ⟨A, hA, hAr⟩ := Nat.sSup_mem
      (s := (fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) ⟨0, 0, L.zero_mem, Matrix.rank_zero⟩ hbdd
    have hAr' : A.rank = crk L := hAr
    have hL : ∀ M ∈ L, M.rank ≤ A.rank := fun M hM => by
      rw [hAr']
      exact le_crk L hM
    obtain ⟨ρ, c', P, Q, Pl, Qr, hρ, hPl, hQr, hPAQ⟩ := normal_form A
    let Φ : Matrix (Fin c) (Fin b) K →ₗ[K] Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K :=
      { toFun := fun M => P * M * Q
        map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun a M => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    let L₂ := L.map Φ
    have hA₂ : Matrix.fromBlocks 1 0 0 0 ∈ L₂ := Submodule.mem_map.mpr ⟨A, hA, hPAQ⟩
    have hrank₂ : ∀ M ∈ L₂, M.rank ≤ ρ := by
      intro M' hM'
      obtain ⟨M, hM, rfl⟩ := Submodule.mem_map.mp hM'
      have h1 : (P * M * Q).rank ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      have h3 := hL M hM
      show (P * M * Q).rank ≤ ρ
      omega
    have hdim₂ : finrank K L₂ ≤ 3 := (Submodule.finrank_map_le Φ L).trans hdim
    -- `ncrk(L) ≤ ncrk(L₂)`
    have hS₂ := hasComp_ncrk ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _))
    have hL₁ : HasComp (L : Set (Matrix (Fin c) (Fin b) K)) (ncrkB L₂) := by
      refine HasComp.of_mul (P.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id)
        (Q.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
        (Pl.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
        (Qr.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id) ?_ ?_ ?_ hS₂
      · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hPl]
      · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hQr]
      · intro M hM
        refine ⟨P * M * Q, Submodule.mem_map.mpr ⟨M, hM, rfl⟩, ?_⟩
        show Matrix.reindex finSumFinEquiv finSumFinEquiv (P * M * Q) = _
        rw [Matrix.reindex_apply, submatrix_mul_mul]
    have hfin : ncrkS L ≤ ncrkB L₂ := ncrk_le_of_hasComp _ hL₁
    -- `d_col(L) ≤ d_col(L₂)`
    have hdc := dcol_le_mul L P Q Pl Qr hPl hQr (L₂ : Set (Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K))
      (fun M hM => Submodule.mem_map.mpr ⟨M, hM, rfl⟩)
    have hN := col_bound_norm hK h2 L₂ hdim₂ hA₂ hrank₂ (by omega)
    omega

/-- **The row bound** `d_row(L) ≤ 3 (2 crk L − ncrk L)` for `dim L ≤ 3`: the column bound for `Lᵀ`. -/
theorem row_bound [IsAlgClosed K] (hK : H_KCF) (h2 : H_dim2) {c b : ℕ} (L : Submodule K (Matrix (Fin c) (Fin b) K))
    (hdim : finrank K L ≤ 3) : (drow L : ℤ) ≤ 3 * (2 * crk L - ncrkS L) := by
  have hc := Thm11.crk_tt L
  have hn := Thm11.ncrk_tt L
  have hd := Thm11.dcol_tt L
  have h := col_bound hK h2 (L.map (Span1.TT K (Fin c) (Fin b))) ((Submodule.finrank_map_le _ _).trans hdim)
  omega

/-- **`[Tom26c, Theorem 1.4(3)]`** from the Kronecker canonical form and `[Tom26c, Theorem 1.4(1)]`. -/
theorem h_span3_of_kcf' (hK : H_KCF) (h2 : H_dim2) : H_span3 := by
  intro K _ _ c b L hdim
  exact ⟨col_bound hK h2 L hdim, row_bound hK h2 L hdim⟩

/-- **`[Tom26c, Theorem 1.4(3)]` from the Kronecker canonical form alone.** -/
theorem h_span3_of_kcf (hK : H_KCF) : H_span3 :=
  h_span3_of_kcf' hK (Dim2.h_dim2_of_kcf hK)

end KDV.Span3
