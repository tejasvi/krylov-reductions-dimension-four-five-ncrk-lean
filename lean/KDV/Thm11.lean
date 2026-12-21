import KDV.Spec5
import KDV.Alpha5

/-!
# Theorems 1.1(1) and 1.3(2) from the parameters of the Krylov reduction

`stmt_krylov_params` provides, for a normalized space (`diag(I_r, 0) ∈ L`, all ranks `≤ r`, `dim L ≤ 4`) over an
algebraically closed field with `r < 2N`, `N = ncrk(L) − r`, integers satisfying the inequalities of the proofs of
Theorems 1.1(1) and 1.3(2) (`KrylovIneqs`) and `d_col(L) ≤ r + d_col(R)`.

* `thm_alpha4_of`: over `F̄` and after normalization (as in `EightFifths`), either `2N ≤ r`, so
  `162 ncrk ≤ 243 r`, or the first `17` inequalities and `LP.alpha4` give `162 N ≤ 97 r`.
* `thm_4d_span2_of`: for `L ⊆ Mat_{c×b}(K)` with maximal rank `r` and `r < 2N`, normalize a member of rank `r`:
  `L₂ = P L Q ∋ diag(I_r, 0)` (`Pl P = 1`, `Q Qr = 1`). Then `ncrk(L) ≤ ncrk(L₂)` and `d_col(L) ≤ d_col(L₂)`
  (`P` is injective and `P B w = (P B Q)(Qr w)`), and `LP.span4` with `d_col(L₂) ≤ r + d_col(R)` gives the column
  bound. The row bound is the column bound for `Lᵀ`: `d_col(Lᵀ) = d_row(L)`, `crk(Lᵀ) = crk(L)` and
  `ncrk(L) ≤ ncrk(Lᵀ)`.
-/

namespace KDV.Thm11

open MLNC MLNC.Popcount Matrix Module KDV.EightFifths KDV.Alpha5

variable {K : Type} [Field K]

/-! ### Theorem 1.1(1) -/

/-- `162 ncrk(L) ≤ 259 ρ` for `dim L ≤ 4`, `L ∋ diag(I_ρ, 0)` and all ranks `≤ ρ`. -/
theorem core4 [IsAlgClosed K] (hpar : stmt_krylov_params) {ρ c b : ℕ}
    (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ ρ) :
    162 * ncrkB L ≤ 259 * ρ := by
  by_cases hlt : (ρ : ℤ) < 2 * ((ncrkB L : ℤ) - ρ)
  · obtain ⟨rQ, rR, dQ, dR, dcR, rQQ, rRR, sQ, sR, r1Q, r1R, kQ, kR, rRp, z0Q, z0R, hI, -⟩ :=
      hpar K ρ c b L hdim hA hrk hlt
    unfold KrylovIneqs at hI
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, -⟩ := hI
    have h : 162 * ((ncrkB L : ℤ) - ρ) ≤ 97 * ρ :=
      LP.alpha4 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17
    omega
  · omega

/-- Over an algebraically closed field, a space `L` with `dim L ≤ 4` and all ranks `≤ r` has
`162 ncrk(L) ≤ 259 r`. -/
theorem ncrk_le4 [IsAlgClosed K] (hpar : stmt_krylov_params) {c b r : ℕ}
    (L : Submodule K (Matrix (Fin c) (Fin b) K)) (hdim : finrank K L ≤ 4) (hrk : ∀ B ∈ L, B.rank ≤ r) :
    162 * ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K)) ≤ 259 * r := by
  have hbdd : BddAbove ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) :=
    ⟨b, by rintro _ ⟨X, -, rfl⟩; simpa using X.rank_le_card_width⟩
  obtain ⟨A, hA, hAr⟩ := Nat.sSup_mem
    (s := (fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) ⟨0, 0, L.zero_mem, Matrix.rank_zero⟩ hbdd
  have hAr' : A.rank = sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) := hAr
  have hL : ∀ M ∈ L, M.rank ≤ A.rank := fun M hM => by
    rw [hAr']
    exact le_csSup hbdd ⟨M, hM, rfl⟩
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
  have hdim₂ : finrank K L₂ ≤ 4 := (Submodule.finrank_map_le Φ L).trans hdim
  have hcore := core4 hpar L₂ hdim₂ hA₂ hrank₂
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
  have hfin := ncrk_le_of_hasComp _ hL₁
  have hAr := hrk A hA
  omega

/-- **Theorem 1.1(1)** from the parameters of the Krylov reduction: `ncrk_F(L) = ncrk(L)` and
`162 ncrk(L) ≤ 259 crk(L)` for `dim_F(L) ≤ 4`. -/
theorem thm_alpha4_of (hpar : stmt_krylov_params) : stmt_thm_alpha4 := by
  intro F _ n c b M hn
  refine ⟨(Rec.ncrkL_eq M).symm, ?_⟩
  rw [← Rec.ncrkL_bc M, ← Rec.commRank_bc (AlgebraicClosure F) M, Rec.ncrkL_eq, ← Rec.ncrk_span]
  refine ncrk_le4 hpar _ ?_ fun B hB => Rec.rank_le_commRank _ hB
  exact (finrank_range_le_card (R := AlgebraicClosure F) _).trans (by rw [Fintype.card_fin]; exact hn)

/-! ### Theorem 1.3(2) -/

/-- The column bound `99 d_col(L) + 1782 N ≤ 1237 r` for `dim L ≤ 4`, `r = crk(L) < 2N`. -/
theorem dcol_bound [IsAlgClosed K] (hpar : stmt_krylov_params) {c b : ℕ}
    (L : Submodule K (Matrix (Fin c) (Fin b) K)) (hdim : finrank K L ≤ 4)
    (hlt : crk L < 2 * (ncrkS L - crk L)) :
    99 * dcol L + 1782 * (ncrkS L - crk L) ≤ 1237 * crk L := by
  have hbdd : BddAbove ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (L : Set _)) :=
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
  have hdim₂ : finrank K L₂ ≤ 4 := (Submodule.finrank_map_le Φ L).trans hdim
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
  have hdc : dcol L ≤ finrank K (Submodule.span K
      (⋃ B ∈ (L₂ : Set (Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K)), Set.range B.mulVecLin)) := by
    have hinj : Function.Injective P.mulVecLin := by
      intro x y hxy
      have h := congrArg (fun z => Pl *ᵥ z) hxy
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPl, Matrix.one_mulVec] at h
      exact h
    have hle : (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range B.mulVecLin)).map
        P.mulVecLin ≤ Submodule.span K
          (⋃ B ∈ (L₂ : Set (Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K)), Set.range B.mulVecLin) := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      intro x hx
      obtain ⟨B, hB, w, rfl⟩ := Set.mem_iUnion₂.mp hx
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.subset_span (Set.mem_biUnion (Submodule.mem_map.mpr ⟨B, hB, rfl⟩ : P * B * Q ∈ L₂)
        ⟨Qr *ᵥ w, ?_⟩)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQr, Matrix.mul_one]
    calc dcol L = finrank K ((Submodule.span K
          (⋃ B ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range B.mulVecLin)).map P.mulVecLin) :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)
      _ ≤ _ := Submodule.finrank_mono hle
  -- the Krylov parameters for `L₂`
  have hlt₂ : (ρ : ℤ) < 2 * ((ncrkB L₂ : ℤ) - ρ) := by omega
  obtain ⟨rQ, rR, dQ, dR, dcR, rQQ, rRR, sQ, sR, r1Q, r1R, kQ, kR, rRp, z0Q, z0R, hI, hcol⟩ :=
    hpar K ρ c' c' L₂ hdim₂ hA₂ hrank₂ hlt₂
  have hcol' : (finrank K (Submodule.span K
      (⋃ B ∈ (L₂ : Set (Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K)), Set.range B.mulVecLin)) : ℤ) ≤
      ρ + dcR := hcol
  unfold KrylovIneqs at hI
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, j1, j2, j3, j4⟩ := hI
  have h : 99 * ((ρ : ℤ) + dcR) + 1782 * ((ncrkB L₂ : ℤ) - ρ) ≤ 1237 * ρ :=
    (LP.span4 (dcol := (ρ : ℤ) + dcR) j1 j2 i1 i2 i3 i4 i5 i6 i7 i8 i9 i11 j3 j4 i15 i16 rfl).2
  omega

/-- Transposition preserves the maximal rank. -/
theorem crk_tt {c b : ℕ} (L : Submodule K (Matrix (Fin c) (Fin b) K)) :
    crk (L.map (Span1.TT K (Fin c) (Fin b))) = crk L := by
  unfold crk
  simp only [Submodule.map_coe, Set.image_image]
  congr 1
  refine Set.image_congr fun B _ => ?_
  show (Bᵀ).rank = B.rank
  exact Matrix.rank_transpose B

theorem ncrk_tt {c b : ℕ} (L : Submodule K (Matrix (Fin c) (Fin b) K)) :
    ncrkS L ≤ ncrkS (L.map (Span1.TT K (Fin c) (Fin b))) :=
  Span1.ncrk_le_transpose (L : Set (Matrix (Fin c) (Fin b) K))

theorem dcol_tt {c b : ℕ} (L : Submodule K (Matrix (Fin c) (Fin b) K)) :
    dcol (L.map (Span1.TT K (Fin c) (Fin b))) = drow L := by
  have h : (⋃ X ∈ ((L.map (Span1.TT K (Fin c) (Fin b)) : Submodule K _) : Set (Matrix (Fin b) (Fin c) K)),
      Set.range X.mulVecLin) = ⋃ X ∈ (L : Set (Matrix (Fin c) (Fin b) K)), Set.range Xᵀ.mulVecLin := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop, SetLike.mem_coe, Submodule.mem_map]
    constructor
    · rintro ⟨X, ⟨B, hB, rfl⟩, u, rfl⟩
      exact ⟨B, hB, u, rfl⟩
    · rintro ⟨B, hB, u, rfl⟩
      exact ⟨_, ⟨B, hB, rfl⟩, u, rfl⟩
  unfold dcol drow
  rw [h]

/-- The row bound `99 d_row(L) + 1782 N ≤ 1237 r`: the column bound for `Lᵀ`. -/
theorem drow_bound [IsAlgClosed K] (hpar : stmt_krylov_params) {c b : ℕ}
    (L : Submodule K (Matrix (Fin c) (Fin b) K)) (hdim : finrank K L ≤ 4)
    (hlt : crk L < 2 * (ncrkS L - crk L)) :
    99 * drow L + 1782 * (ncrkS L - crk L) ≤ 1237 * crk L := by
  have hc := crk_tt L
  have hn := ncrk_tt L
  have hd := dcol_tt L
  have h := dcol_bound hpar (L.map (Span1.TT K (Fin c) (Fin b))) ((Submodule.finrank_map_le _ _).trans hdim)
    (by omega)
  omega

/-- **Theorem 1.3(2)** from the parameters of the Krylov reduction. -/
theorem thm_4d_span2_of (hpar : stmt_krylov_params) : stmt_thm_4d_span2 := by
  intro K _ _ c b L hdim _
  show crk L < 2 * (ncrkS L - crk L) →
    99 * dcol L + 1782 * (ncrkS L - crk L) ≤ 1237 * crk L ∧ 99 * drow L + 1782 * (ncrkS L - crk L) ≤ 1237 * crk L
  intro hlt
  exact ⟨dcol_bound hpar L hdim hlt, drow_bound hpar L hdim hlt⟩

end KDV.Thm11
