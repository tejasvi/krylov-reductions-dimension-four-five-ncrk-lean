import KDV.EightFifths

/-!
# Theorem 1.4(1): `ncrk(L) ≤ (6385/3564) crk(L)` for `dim_F(L) ≤ 5`, from Theorems 1.1(1) and 1.3(2)

Over `F̄` (`Rec.ncrkL_bc`, `Rec.commRank_bc`), put a member of `L` of maximal rank `ρ ≤ r` into the form
`diag(I_ρ, 0)`, write `B = (P Q; R S)` and `N = ncrk(L) − ρ`; if `N ≤ 0` there is nothing to prove. Otherwise
Lemma 3.1(2) gives `r_Q + r_R ≤ ρ` and `N ≤ ncrk Q(L), ncrk R(L)`, and `Q(L)`, `R(L)` have dimension `≤ 4`, so
Theorem 1.1(1) applies to them (`alpha4_sub`: `162 ncrk ≤ 259 crk` for any space of dimension `≤ 4`).
* If `2 ncrk Q(L) ≤ 3 r_Q`, then `2N ≤ 3 r_Q` and `162 N ≤ 259 r_R`, and `LP.alpha5_half` applies; symmetrically if
  `2 ncrk R(L) ≤ 3 r_R`.
* Otherwise Theorem 1.3(2) for `Q(L)` (column spans) and `R(L)` (row spans) gives `(S_Q)` and `(S_R)`. Lemma 2.1 with
  the compression `(d_Q, 0)` of `Q(L)` (`V` = the span of the column spaces, `U` = everything) gives a residual space
  `𝓜_Q` with `dim 𝓜_Q ≤ 4`, `ncrk 𝓜_Q ≥ N`, `d_row(𝓜_Q) ≥ d_R + d_Q − ρ` and `c_Q = crk 𝓜_Q ≤ ρ − r_R − 2 r_Q + d_Q`.
  Branch `A_Q` (`2 ncrk 𝓜_Q ≤ 3 c_Q`) gives `(M_{Q,A})`; branch `B_Q` (Theorem 1.3(2) for the row spans of `𝓜_Q`)
  gives `(M_{Q,B})` (`branchQ`). The same for `Lᵀ` gives `(M_{R,A})` or `(M_{R,B})`, and `LP.alpha5` concludes
  `3564 N ≤ 2821 ρ`.
-/

namespace KDV.Alpha5

open MLNC MLNC.Popcount Matrix Module KDV.EightFifths

variable {K : Type} [Field K]

/-- The maximal rank `crk(S)` of a space of matrices. -/
noncomputable def crk {p q : ℕ} (S : Submodule K (Matrix (Fin p) (Fin q) K)) : ℕ :=
  sSup ((fun X : Matrix (Fin p) (Fin q) K => X.rank) '' (S : Set _))

/-- `ncrk(S)`. -/
noncomputable def ncrkS {p q : ℕ} (S : Submodule K (Matrix (Fin p) (Fin q) K)) : ℕ :=
  ncrkOver K (S : Set (Matrix (Fin p) (Fin q) K))

/-- `d_col(S)`: the dimension of the span of the column spaces. -/
noncomputable def dcol {p q : ℕ} (S : Submodule K (Matrix (Fin p) (Fin q) K)) : ℕ :=
  finrank K (Submodule.span K (⋃ X ∈ (S : Set (Matrix (Fin p) (Fin q) K)), Set.range X.mulVecLin))

/-- `d_row(S)`: the dimension of the span of the row spaces. -/
noncomputable def drow {p q : ℕ} (S : Submodule K (Matrix (Fin p) (Fin q) K)) : ℕ :=
  finrank K (Submodule.span K (⋃ X ∈ (S : Set (Matrix (Fin p) (Fin q) K)), Set.range Xᵀ.mulVecLin))

theorem le_crk {p q : ℕ} (S : Submodule K (Matrix (Fin p) (Fin q) K)) {X : Matrix (Fin p) (Fin q) K}
    (hX : X ∈ S) : X.rank ≤ crk S :=
  le_csSup ⟨q, by rintro _ ⟨Y, -, rfl⟩; exact rank_le_width Y⟩ ⟨X, hX, rfl⟩

/-- **Theorem 1.1(1)** for a space of matrices over an infinite field: `dim S ≤ 4` and all ranks `≤ s` give
`162 ncrk(S) ≤ 259 s`. -/
theorem alpha4_sub (h4 : stmt_thm_alpha4) [Infinite K] {p q s : ℕ} (S : Submodule K (Matrix (Fin p) (Fin q) K))
    (hdim : finrank K S ≤ 4) (hrk : ∀ B ∈ S, B.rank ≤ s) : 162 * ncrkS S ≤ 259 * s := by
  let bs := Module.finBasis K S
  let A : Fin (finrank K S) → Matrix (Fin p) (Fin q) K := fun j => (bs j : Matrix (Fin p) (Fin q) K)
  have hspan : Submodule.span K (Set.range A) = S := by
    have h : Set.range A = S.subtype '' Set.range bs := by
      rw [← Set.range_comp]
      rfl
    rw [h, ← Submodule.map_span, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hc : coeffMats (Rec.mk A) = A := rfl
  have hncrk : ncrkL (Rec.mk A) = ncrkS S := by
    rw [Rec.ncrkL_eq, hc, ← Rec.ncrk_span, hspan]
    rfl
  have hcr : commRank (Rec.mk A) ≤ s := by
    obtain ⟨x, hx⟩ := PrUb.exists_point (Rec.mk A) (Or.inl inferInstance)
    have hmem : evalAt (Rec.mk A) x ∈ Submodule.span K (Set.range (coeffMats (Rec.mk A))) :=
      (Rec.mem_span_coeffMats (Rec.mk A) _).mpr ⟨x, rfl⟩
    rw [hc, hspan] at hmem
    rw [← hx]
    exact hrk _ hmem
  have h := (h4 K (fun _ : Fin 1 => finrank K S) p q (Rec.mk A) hdim).2
  rw [hncrk] at h
  omega

/-! ### Transposition -/

section Transpose

variable {ρ c b : ℕ} (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K))

theorem tr_mem (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) : Matrix.fromBlocks 1 0 0 0 ∈ tr L := by
  refine Submodule.mem_map.mpr ⟨_, hA, ?_⟩
  show (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)ᵀ = _
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_zero,
    Matrix.transpose_zero]

theorem tr_rank (hrk : ∀ B ∈ L, B.rank ≤ ρ) : ∀ B ∈ tr L, B.rank ≤ ρ := by
  intro B hB
  obtain ⟨B', hB', rfl⟩ := Submodule.mem_map.mp hB
  show (B'ᵀ).rank ≤ ρ
  rw [Matrix.rank_transpose]
  exact hrk B' hB'

theorem ncrkB_le_tr : ncrkB L ≤ ncrkB (tr L) := by
  have h := Span1.ncrk_le_transpose ((fun B : Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _))
  have he : Matrix.transpose '' ((fun B : Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) =
      (fun B : Matrix (Fin ρ ⊕ Fin b) (Fin ρ ⊕ Fin c) K => Matrix.reindex finSumFinEquiv finSumFinEquiv B) ''
        (tr L : Set _) := by
    rw [tr, Submodule.map_coe, Set.image_image, Set.image_image]
    exact Set.image_congr fun B _ => Matrix.transpose_reindex _ _ _
  rw [he] at h
  exact h

theorem crk_Qsp_tr : crk (Qsp (tr L)) = crk (Rsp L) := by
  unfold crk Qsp Rsp tr
  simp only [Submodule.map_coe, Set.image_image]
  congr 1
  refine Set.image_congr fun B _ => ?_
  show ((B.toBlocks₂₁)ᵀ).rank = (B.toBlocks₂₁).rank
  exact Matrix.rank_transpose _

theorem crk_Rsp_tr : crk (Rsp (tr L)) = crk (Qsp L) := by
  unfold crk Qsp Rsp tr
  simp only [Submodule.map_coe, Set.image_image]
  congr 1
  refine Set.image_congr fun B _ => ?_
  show ((B.toBlocks₁₂)ᵀ).rank = (B.toBlocks₁₂).rank
  exact Matrix.rank_transpose _

theorem dcol_Qsp_tr : dcol (Qsp (tr L)) = drow (Rsp L) := by
  have h : (⋃ X ∈ (Qsp (tr L) : Set (Matrix (Fin ρ) (Fin c) K)), Set.range X.mulVecLin) =
      ⋃ X ∈ (Rsp L : Set (Matrix (Fin c) (Fin ρ) K)), Set.range Xᵀ.mulVecLin := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop, SetLike.mem_coe, Qsp, Rsp, tr, Submodule.mem_map]
    constructor
    · rintro ⟨X, ⟨y, ⟨B, hB, rfl⟩, rfl⟩, u, rfl⟩
      exact ⟨_, ⟨B, hB, rfl⟩, u, rfl⟩
    · rintro ⟨X, ⟨B, hB, rfl⟩, u, rfl⟩
      exact ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, u, rfl⟩
  unfold dcol drow
  rw [h]

theorem drow_Rsp_tr : drow (Rsp (tr L)) = dcol (Qsp L) := by
  have h : (⋃ X ∈ (Rsp (tr L) : Set (Matrix (Fin b) (Fin ρ) K)), Set.range Xᵀ.mulVecLin) =
      ⋃ X ∈ (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)), Set.range X.mulVecLin := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop, SetLike.mem_coe, Qsp, Rsp, tr, Submodule.mem_map]
    constructor
    · rintro ⟨X, ⟨y, ⟨B, hB, rfl⟩, rfl⟩, u, rfl⟩
      exact ⟨_, ⟨B, hB, rfl⟩, u, rfl⟩
    · rintro ⟨X, ⟨B, hB, rfl⟩, u, rfl⟩
      exact ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, u, rfl⟩
  unfold dcol drow
  rw [h]

end Transpose

/-! ### The branch inequalities -/

/-- `dim Q(L) ≤ dim L − 1` and `dim R(L) ≤ dim L − 1` when `ρ ≥ 1`. -/
theorem finrank_blocks {ρ c b : ℕ} (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hρ : 0 < ρ) :
    finrank K (Qsp L) + 1 ≤ finrank K L ∧ finrank K (Rsp L) + 1 ≤ finrank K L := by
  have hne : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 (Sum.inl ⟨0, hρ⟩)) (Sum.inl ⟨0, hρ⟩)
    simp at this
  exact ⟨Dim3.finrank_map_add_one_le (Span1.TQ K ρ c b) L hA (by ext i j; rfl) hne,
    Dim3.finrank_map_add_one_le (Span1.TR K ρ c b) L hA (by ext i j; rfl) hne⟩

/-- **The branches at `(d_Q, 0)`**: `(M_{Q,A})` or `(M_{Q,B})`, for `dim L ≤ 5`, `L ∋ diag(I_ρ, 0)`, all ranks
`≤ ρ` and `N = ncrk(L) − ρ ≥ 1`. -/
theorem branchQ [IsAlgClosed K] (h4 : stmt_thm_alpha4) (hsp : stmt_thm_4d_span2) {ρ c b : ℕ}
    (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) (hdim : finrank K L ≤ 5)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ ρ) (hN : ρ + 1 ≤ ncrkB L) :
    2 * ((ncrkB L : ℤ) - ρ) + 3 * crk (Rsp L) + 6 * crk (Qsp L) - 3 * dcol (Qsp L) ≤ 3 * ρ ∨
      1782 * ((ncrkB L : ℤ) - ρ) + 99 * drow (Rsp L) - 2920 * dcol (Qsp L) + 3019 * crk (Rsp L) +
        6038 * crk (Qsp L) ≤ 3118 * ρ := by
  -- Lemma 2.1 with the compression `(d_Q, 0)` of `Q(L)`
  let V : Submodule K (Fin ρ → K) :=
    Submodule.span K (⋃ X ∈ (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)), Set.range X.mulVecLin)
  have hUV : ∀ X ∈ (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)), ∀ u ∈ (⊤ : Submodule K (Fin b → K)),
      X *ᵥ u ∈ V := fun X hX u _ => Submodule.subset_span (Set.mem_biUnion hX ⟨u, rfl⟩)
  obtain ⟨c', b', 𝓜, hd𝓜, hn𝓜, hdr𝓜, hc𝓜⟩ := lem_residual K 5 ρ c b L hdim hA hrk hN ⊤ V hUV
  have hn𝓜' : ncrkB L - ρ ≤ ncrkS 𝓜 := hn𝓜
  have hdr𝓜' : (drow (Rsp L) : ℤ) + dcol (Qsp L) - ρ ≤ drow 𝓜 := hdr𝓜
  have htop : finrank K (⊤ : Submodule K (Fin b → K)) = b := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hc𝓜' : (crk 𝓜 : ℤ) ≤ ρ - crk (Rsp L) - 2 * crk (Qsp L) + dcol (Qsp L) +
      2 * (b - finrank K (⊤ : Submodule K (Fin b → K))) := hc𝓜
  rw [htop] at hc𝓜'
  -- Theorem 1.1(1) for `𝓜`
  have hA4 : 162 * ncrkS 𝓜 ≤ 259 * crk 𝓜 := alpha4_sub h4 𝓜 (by omega) fun B hB => le_crk 𝓜 hB
  by_cases hA𝓜 : 2 * ncrkS 𝓜 ≤ 3 * crk 𝓜
  · left
    omega
  · right
    have h1 : 1 ≤ crk 𝓜 := by omega
    have hlt : crk 𝓜 < 2 * (ncrkS 𝓜 - crk 𝓜) := by omega
    have hS : 99 * drow 𝓜 + 1782 * (ncrkS 𝓜 - crk 𝓜) ≤ 1237 * crk 𝓜 :=
      (hsp K c' b' 𝓜 (by omega) h1 hlt).2
    omega

/-- **Theorem 1.4(1)** for `dim L ≤ 5`, `L ∋ diag(I_ρ, 0)` and all ranks `≤ ρ`: `3564 ncrk(L) ≤ 6385 ρ`. -/
theorem core5 [IsAlgClosed K] (h4 : stmt_thm_alpha4) (hsp : stmt_thm_4d_span2) {ρ c b : ℕ}
    (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) (hdim : finrank K L ≤ 5)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ ρ) :
    3564 * ncrkB L ≤ 6385 * ρ := by
  by_cases hN : ρ + 1 ≤ ncrkB L
  swap
  · omega
  -- Lemma 3.1(2)
  have H := lem_higher_id_2 K ρ c b L hA hrk
  have H1 : crk (Qsp L) + crk (Rsp L) ≤ ρ := H.1
  have H2 : ncrkB L ≤ ρ + min (ncrkS (Qsp L)) (ncrkS (Rsp L)) := H.2
  have hnQ : ncrkB L ≤ ρ + ncrkS (Qsp L) := H2.trans (Nat.add_le_add_left (min_le_left _ _) _)
  have hnR : ncrkB L ≤ ρ + ncrkS (Rsp L) := H2.trans (Nat.add_le_add_left (min_le_right _ _) _)
  have hQρ : ncrkS (Qsp L) ≤ ρ := by
    have h := ncrk_le_of_hasComp _ (hasComp_rows (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)))
    rwa [Fintype.card_fin] at h
  have hρ : 0 < ρ := by omega
  obtain ⟨hdQ, hdR⟩ := finrank_blocks L hA hρ
  -- Theorem 1.1(1) for `Q(L)` and `R(L)`
  have hA4Q : 162 * ncrkS (Qsp L) ≤ 259 * crk (Qsp L) :=
    alpha4_sub h4 (Qsp L) (by omega) fun B hB => le_crk (Qsp L) hB
  have hA4R : 162 * ncrkS (Rsp L) ≤ 259 * crk (Rsp L) :=
    alpha4_sub h4 (Rsp L) (by omega) fun B hB => le_crk (Rsp L) hB
  -- the cases `N_Q ≤ r_Q/2` and `N_R ≤ r_R/2`
  by_cases hQh : 2 * ncrkS (Qsp L) ≤ 3 * crk (Qsp L)
  · have h := (LP.alpha5_half (N := (ncrkB L : ℤ) - ρ) (r := ρ) (rQ := crk (Qsp L)) (rR := crk (Rsp L))
      (by omega) (by omega) (by omega) (by omega)).2
    omega
  by_cases hRh : 2 * ncrkS (Rsp L) ≤ 3 * crk (Rsp L)
  · have h := (LP.alpha5_half (N := (ncrkB L : ℤ) - ρ) (r := ρ) (rQ := crk (Rsp L)) (rR := crk (Qsp L))
      (by omega) (by omega) (by omega) (by omega)).2
    omega
  -- Theorem 1.3(2) for `Q(L)` and `R(L)`: `(S_Q)` and `(S_R)`
  have hSQ : 99 * dcol (Qsp L) + 1782 * (ncrkS (Qsp L) - crk (Qsp L)) ≤ 1237 * crk (Qsp L) :=
    (hsp K ρ b (Qsp L) (by omega) (show 1 ≤ crk (Qsp L) by omega)
      (show crk (Qsp L) < 2 * (ncrkS (Qsp L) - crk (Qsp L)) by omega)).1
  have hSR : 99 * drow (Rsp L) + 1782 * (ncrkS (Rsp L) - crk (Rsp L)) ≤ 1237 * crk (Rsp L) :=
    (hsp K c ρ (Rsp L) (by omega) (show 1 ≤ crk (Rsp L) by omega)
      (show crk (Rsp L) < 2 * (ncrkS (Rsp L) - crk (Rsp L)) by omega)).2
  have hSQ' : 99 * (dcol (Qsp L) : ℤ) + 1782 * ((ncrkB L : ℤ) - ρ) ≤ 3019 * crk (Qsp L) := by omega
  have hSR' : 99 * (drow (Rsp L) : ℤ) + 1782 * ((ncrkB L : ℤ) - ρ) ≤ 3019 * crk (Rsp L) := by omega
  -- the branches at `(d_Q, 0)` and, through `Lᵀ`, at `(0, d_R)`
  have hQb := branchQ h4 hsp L hdim hA hrk hN
  have hle := ncrkB_le_tr L
  have hRb := branchQ h4 hsp (tr L) ((Submodule.finrank_map_le _ _).trans hdim) (tr_mem L hA) (tr_rank L hrk)
    (hN.trans hle)
  rw [crk_Qsp_tr, crk_Rsp_tr, dcol_Qsp_tr, drow_Rsp_tr] at hRb
  have hRb' : 2 * ((ncrkB L : ℤ) - ρ) + 3 * crk (Qsp L) + 6 * crk (Rsp L) - 3 * drow (Rsp L) ≤ 3 * ρ ∨
      1782 * ((ncrkB L : ℤ) - ρ) + 99 * dcol (Qsp L) - 2920 * drow (Rsp L) + 3019 * crk (Qsp L) +
        6038 * crk (Rsp L) ≤ 3118 * ρ := by
    rcases hRb with h | h
    · left
      omega
    · right
      omega
  have h := LP.alpha5 (N := (ncrkB L : ℤ) - ρ) (r := ρ) (by omega) hSQ' hSR' hQb hRb' (by omega)
  omega

/-- Over an algebraically closed field, a space `L` with `dim L ≤ 5` and all ranks `≤ r` has
`3564 ncrk(L) ≤ 6385 r`. -/
theorem ncrk_le5 [IsAlgClosed K] (h4 : stmt_thm_alpha4) (hsp : stmt_thm_4d_span2) {c b r : ℕ}
    (L : Submodule K (Matrix (Fin c) (Fin b) K)) (hdim : finrank K L ≤ 5) (hrk : ∀ B ∈ L, B.rank ≤ r) :
    3564 * ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K)) ≤ 6385 * r := by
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
  have hdim₂ : finrank K L₂ ≤ 5 := (Submodule.finrank_map_le Φ L).trans hdim
  have hcore := core5 h4 hsp L₂ hdim₂ hA₂ hrank₂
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

/-- **Theorem 1.4(1)** from Theorem 1.1(1) (`stmt_thm_alpha4`) and Theorem 1.3(2) (`stmt_thm_4d_span2`):
`ncrk_F(L) = ncrk(L)` and `3564 ncrk(L) ≤ 6385 crk(L)` for `dim_F(L) ≤ 5`. -/
theorem thm_alpha5_of (h4 : stmt_thm_alpha4) (hsp : stmt_thm_4d_span2) : stmt_thm_alpha5 := by
  intro F _ n c b M hn
  refine ⟨(Rec.ncrkL_eq M).symm, ?_⟩
  rw [← Rec.ncrkL_bc M, ← Rec.commRank_bc (AlgebraicClosure F) M, Rec.ncrkL_eq, ← Rec.ncrk_span]
  refine ncrk_le5 h4 hsp _ ?_ fun B hB => Rec.rank_le_commRank _ hB
  exact (finrank_range_le_card (R := AlgebraicClosure F) _).trans (by rw [Fintype.card_fin]; exact hn)

end KDV.Alpha5
