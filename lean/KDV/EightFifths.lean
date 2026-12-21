import KDV.Spec4
import KDV.Residual
import KDV.Dim3
import KDV.Span1
import KDV.Rec

/-!
# The single-stage bound `ncrk(L) ≤ (8/5) crk(L)` for `dim L ≤ 4` (end of Lemma 2.2(3))

Over `F̄` (`Rec.ncrkL_bc`, `Rec.commRank_bc`), put a member of `L` of maximal rank `ρ ≤ r` into the form
`diag(I_ρ, 0)` (`Popcount.normal_form`), so that `L ∋ diag(I_ρ, 0)` has all ranks `≤ ρ`, and write
`B = (P Q; R S)`, `N = ncrk(L) − ρ`. If `N ≤ 0` there is nothing to prove; let `N ≥ 1`.

The `Q`-side inequality `5N ≤ 3ρ + 3(r_Q − r_R)` (`sideQ`):
* By Lemma 3.1(2), `N ≤ ncrk Q(L)`; in particular `ρ ≥ 1`, so `dim Q(L) ≤ dim L − 1 ≤ 3`.
* Put a member of `Q(L)` of maximal rank `r_Q` into the form `diag(I_{r_Q}, 0)`: `Q' = P₁ Q(L) Q₁`, with
  `ncrk Q(L) ≤ ncrk Q'`. Lemma 3.1(2) for `Q'` and Theorem 1.4(1) for its `2`-dimensional top-right block give
  `ncrk Q' ≤ r_Q + r_{Q_Q}`, hence `N ≤ r_Q + r_{Q_Q}`.
* Lemma 2.2(2) (`stmt_krylov_comp`) gives a compression `(U', V')` of `Q'` with `p' + 2q' ≤ 2 r_Q − r_{Q_Q}`; it
  pulls back to a compression `(Qr₁⁻¹ U', Pl₁ V')` of `Q(L)` with `p ≤ p'`, `q ≤ q'`.
* Lemma 2.1 with this compression gives a residual space `𝓜` with `dim 𝓜 ≤ 3`, `ncrk 𝓜 ≥ N` and
  `crk 𝓜 ≤ ρ − r_R − 2 r_Q + p + 2q ≤ ρ − r_R − r_{Q_Q}`, and Theorem 1.4(2) gives `2N ≤ 3(ρ − r_R − r_{Q_Q})`.
* Adding `3 (N ≤ r_Q + r_{Q_Q})` gives `5N ≤ 3ρ + 3(r_Q − r_R)`.

Applied to `Lᵀ` (`ncrk(L) ≤ ncrk(Lᵀ)`, `Q(Lᵀ) = R(L)ᵀ`, `R(Lᵀ) = Q(L)ᵀ`) this gives the `R`-side inequality
`5N ≤ 3ρ + 3(r_R − r_Q)` (`sideR`), and the sum is `10 N ≤ 6ρ`. Theorem 1.3(1) is not needed.
-/

namespace KDV.EightFifths

open MLNC MLNC.Popcount Matrix Module

variable {K : Type} [Field K]

/-- `ncrk` of a space of block matrices. -/
noncomputable def ncrkB {ρ c b : ℕ} (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) : ℕ :=
  ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _))

/-- `Q(L)`. -/
noncomputable def Qsp {ρ c b : ℕ} (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) :
    Submodule K (Matrix (Fin ρ) (Fin b) K) :=
  L.map (Span1.TQ K ρ c b)

/-- `R(L)`. -/
noncomputable def Rsp {ρ c b : ℕ} (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) :
    Submodule K (Matrix (Fin c) (Fin ρ) K) :=
  L.map (Span1.TR K ρ c b)

/-- `r_Q`, the maximal rank in `Q(L)`. -/
noncomputable def rQ {ρ c b : ℕ} (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) : ℕ :=
  sSup ((fun X : Matrix (Fin ρ) (Fin b) K => X.rank) '' (Qsp L : Set _))

/-- `r_R`, the maximal rank in `R(L)`. -/
noncomputable def rR {ρ c b : ℕ} (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) : ℕ :=
  sSup ((fun X : Matrix (Fin c) (Fin ρ) K => X.rank) '' (Rsp L : Set _))

/-- `Lᵀ`. -/
noncomputable def tr {ρ c b : ℕ} (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) :
    Submodule K (Matrix (Fin ρ ⊕ Fin b) (Fin ρ ⊕ Fin c) K) :=
  L.map (Span1.TT K (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b))

/-- **The `Q`-side inequality** `5N ≤ 3ρ + 3(r_Q − r_R)`, i.e. `5 ncrk(L) + 3 r_R ≤ 8ρ + 3 r_Q`, for
`dim L ≤ 4`, `L ∋ diag(I_ρ, 0)`, all ranks `≤ ρ` and `ncrk(L) ≥ ρ + 1`. -/
theorem sideQ [IsAlgClosed K] (h2 : H_dim2) (hk : stmt_krylov_comp) {ρ c b : ℕ}
    (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ ρ) (hN : ρ + 1 ≤ ncrkB L) :
    5 * ncrkB L + 3 * rR L ≤ 8 * ρ + 3 * rQ L := by
  -- Lemma 3.1(2) for `L`: `N ≤ ncrk Q(L) ≤ ρ`
  have H := lem_higher_id_2 K ρ c b L hA hrk
  have H2 : ncrkB L ≤ ρ + min (ncrkOver K (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)))
      (ncrkOver K (Rsp L : Set (Matrix (Fin c) (Fin ρ) K))) := H.2
  have hnQ : ncrkB L ≤ ρ + ncrkOver K (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)) :=
    H2.trans (Nat.add_le_add_left (min_le_left _ _) _)
  have hQρ : ncrkOver K (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)) ≤ ρ := by
    have h := ncrk_le_of_hasComp _ (hasComp_rows (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)))
    rwa [Fintype.card_fin] at h
  have hρ : 0 < ρ := by omega
  -- `dim Q(L) ≤ 3`
  have hne : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 (Sum.inl ⟨0, hρ⟩)) (Sum.inl ⟨0, hρ⟩)
    simp at this
  have hdQ : finrank K (Qsp L) ≤ 3 := by
    have h := Dim3.finrank_map_add_one_le (Span1.TQ K ρ c b) L hA (by ext i j; rfl) hne
    show finrank K (L.map (Span1.TQ K ρ c b)) ≤ 3
    omega
  -- a member of `Q(L)` of maximal rank `r_Q`, in normal form: `Q' = P₁ Q(L) Q₁ ∋ diag(I_{r_Q}, 0)`
  have hbQ : BddAbove ((fun X : Matrix (Fin ρ) (Fin b) K => X.rank) '' (Qsp L : Set _)) :=
    ⟨ρ, by rintro _ ⟨X, -, rfl⟩; exact rank_le_height X⟩
  obtain ⟨X₀, hX₀, hX₀r⟩ := Nat.sSup_mem (s := (fun X : Matrix (Fin ρ) (Fin b) K => X.rank) '' (Qsp L : Set _))
    ⟨0, 0, (Qsp L).zero_mem, Matrix.rank_zero⟩ hbQ
  have hX₀r' : X₀.rank = rQ L := hX₀r
  have hQmax : ∀ X ∈ Qsp L, X.rank ≤ X₀.rank := fun X hX => by
    rw [hX₀r']
    exact le_csSup hbQ ⟨X, hX, rfl⟩
  obtain ⟨rq, c₁, P₁, Q₁, Pl₁, Qr₁, hrq, hPl₁, hQr₁, hPXQ⟩ := normal_form X₀
  let Φ₁ : Matrix (Fin ρ) (Fin b) K →ₗ[K] Matrix (Fin rq ⊕ Fin c₁) (Fin rq ⊕ Fin c₁) K :=
    { toFun := fun M => P₁ * M * Q₁
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a M => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let Q' := (Qsp L).map Φ₁
  have hA' : Matrix.fromBlocks 1 0 0 0 ∈ Q' := Submodule.mem_map.mpr ⟨X₀, hX₀, hPXQ⟩
  have hrk' : ∀ X ∈ Q', X.rank ≤ rq := by
    intro X' hX'
    obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.mp hX'
    have h1 : (P₁ * X * Q₁).rank ≤ X.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    have h3 := hQmax X hX
    show (P₁ * X * Q₁).rank ≤ rq
    omega
  have hdQ' : finrank K Q' ≤ 3 := (Submodule.finrank_map_le Φ₁ _).trans hdQ
  -- Lemma 3.1(2) for `Q'` and Theorem 1.4(1) for `Q_Q`: `ncrk Q' ≤ r_Q + r_{Q_Q}`
  have H' := lem_higher_id_2 K rq c₁ c₁ Q' hA' hrk'
  have H2' : ncrkB Q' ≤ rq + min (ncrkOver K (Qsp Q' : Set (Matrix (Fin rq) (Fin c₁) K)))
      (ncrkOver K (Rsp Q' : Set (Matrix (Fin c₁) (Fin rq) K))) := H'.2
  have hdQQ : finrank K (Qsp Q') ≤ 2 :=
    Dim3.finrank_block_le Q' (Span1.TQ K rq c₁ c₁) hA' (by ext i j; rfl) (fun h0 => by rw [h0, Nat.zero_mul])
      (k := 2) hdQ'
  have hQQ : ncrkOver K (Qsp Q' : Set (Matrix (Fin rq) (Fin c₁) K)) = rQ Q' := h2 K rq c₁ (Qsp Q') hdQQ
  have hnQ' : ncrkB Q' ≤ rq + rQ Q' := by
    have h := H2'.trans (Nat.add_le_add_left (min_le_left _ _) _)
    rwa [hQQ] at h
  -- `ncrk Q(L) ≤ ncrk Q'`
  have hS₂ := hasComp_ncrk ((fun B : Matrix (Fin rq ⊕ Fin c₁) (Fin rq ⊕ Fin c₁) K =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (Q' : Set _))
  have hL₁ : HasComp (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)) (ncrkB Q') := by
    refine HasComp.of_mul (P₁.submatrix (finSumFinEquiv : Fin rq ⊕ Fin c₁ ≃ Fin (rq + c₁)).symm id)
      (Q₁.submatrix id (finSumFinEquiv : Fin rq ⊕ Fin c₁ ≃ Fin (rq + c₁)).symm)
      (Pl₁.submatrix id (finSumFinEquiv : Fin rq ⊕ Fin c₁ ≃ Fin (rq + c₁)).symm)
      (Qr₁.submatrix (finSumFinEquiv : Fin rq ⊕ Fin c₁ ≃ Fin (rq + c₁)).symm id) ?_ ?_ ?_ hS₂
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hPl₁]
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hQr₁]
    · intro M hM
      refine ⟨P₁ * M * Q₁, Submodule.mem_map.mpr ⟨M, hM, rfl⟩, ?_⟩
      show Matrix.reindex finSumFinEquiv finSumFinEquiv (P₁ * M * Q₁) = _
      rw [Matrix.reindex_apply, submatrix_mul_mul]
  have hQL := ncrk_le_of_hasComp _ hL₁
  -- Lemma 2.2(2) for `Q'`, pulled back to `Q(L)`
  obtain ⟨U', V', hUV', hcomp⟩ := hk K rq c₁ c₁ Q' hdQ' hA' hrk'
  have hcomp' : finrank K V' + 2 * (rq + c₁ - finrank K U') + rQ Q' ≤ 2 * rq := by
    have e : rQ Q' = sSup ((fun X : Matrix (Fin rq ⊕ Fin c₁) (Fin rq ⊕ Fin c₁) K => X.toBlocks₁₂.rank) ''
        (Q' : Set _)) := by
      unfold rQ Qsp
      rw [Submodule.map_coe, Set.image_image]
      rfl
    rw [e]
    exact hcomp
  let U : Submodule K (Fin b → K) := U'.comap Qr₁.mulVecLin
  let V : Submodule K (Fin ρ → K) := V'.map Pl₁.mulVecLin
  have hUV : ∀ X ∈ (Qsp L : Set (Matrix (Fin ρ) (Fin b) K)), ∀ u ∈ U, X *ᵥ u ∈ V := by
    intro X hX u hu
    have hu' : Qr₁ *ᵥ u ∈ U' := hu
    have hX' := hUV' _ (Submodule.mem_map.mpr ⟨X, hX, rfl⟩ : P₁ * X * Q₁ ∈ Q') _ hu'
    have he : X *ᵥ u = Pl₁ *ᵥ ((P₁ * X * Q₁) *ᵥ (Qr₁ *ᵥ u)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Pl₁ * P₁ * X), hQr₁, Matrix.mul_one,
        hPl₁, Matrix.one_mul]
    rw [he]
    exact Submodule.mem_map_of_mem hX'
  have hV : finrank K V ≤ finrank K V' := Submodule.finrank_map_le _ _
  have hU : b - finrank K U ≤ rq + c₁ - finrank K U' := by
    have h := codim_comap_le Qr₁.mulVecLin U'
    simpa only [Fintype.card_fin, Fintype.card_sum] using h
  have hUb : finrank K U ≤ b := by
    have h := Submodule.finrank_le U
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hU'b : finrank K U' ≤ rq + c₁ := by
    have h := Submodule.finrank_le U'
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  -- Lemma 2.1 with this compression, and Theorem 1.4(2) for the residual space
  obtain ⟨c', b', 𝓜, hd𝓜, hn𝓜, -, hc𝓜⟩ := lem_residual K 4 ρ c b L hdim hA hrk hN U V hUV
  have hn𝓜' : ncrkB L - ρ ≤ ncrkOver K (𝓜 : Set (Matrix (Fin c') (Fin b') K)) := hn𝓜
  have hc𝓜' : ((sSup ((fun X : Matrix (Fin c') (Fin b') K => X.rank) '' (𝓜 : Set _)) : ℕ) : ℤ) ≤
      ρ - rR L - 2 * rQ L + finrank K V + 2 * (b - finrank K U) := hc𝓜
  have h3 : 2 * ncrkOver K (𝓜 : Set (Matrix (Fin c') (Fin b') K)) ≤
      3 * sSup ((fun X : Matrix (Fin c') (Fin b') K => X.rank) '' (𝓜 : Set _)) :=
    dim3_ub_of h2 K c' b' 𝓜 (by omega)
  have hrq' : rq = rQ L := by rw [hrq, hX₀r']
  omega

/-- **The `R`-side inequality** `5N ≤ 3ρ + 3(r_R − r_Q)`: `sideQ` for `Lᵀ`. -/
theorem sideR [IsAlgClosed K] (h2 : H_dim2) (hk : stmt_krylov_comp) {ρ c b : ℕ}
    (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ ρ) (hN : ρ + 1 ≤ ncrkB L) :
    5 * ncrkB L + 3 * rQ L ≤ 8 * ρ + 3 * rR L := by
  have hAt : Matrix.fromBlocks 1 0 0 0 ∈ tr L := by
    refine Submodule.mem_map.mpr ⟨_, hA, ?_⟩
    show (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)ᵀ = _
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_zero,
      Matrix.transpose_zero]
  have hrkt : ∀ B ∈ tr L, B.rank ≤ ρ := by
    intro B hB
    obtain ⟨B', hB', rfl⟩ := Submodule.mem_map.mp hB
    show (B'ᵀ).rank ≤ ρ
    rw [Matrix.rank_transpose]
    exact hrk B' hB'
  have hdimt : finrank K (tr L) ≤ 4 := (Submodule.finrank_map_le _ _).trans hdim
  have hle : ncrkB L ≤ ncrkB (tr L) := by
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
  have hQt : rQ (tr L) = rR L := by
    unfold rQ rR Qsp Rsp tr
    simp only [Submodule.map_coe, Set.image_image]
    congr 1
    refine Set.image_congr fun B _ => ?_
    show ((B.toBlocks₂₁)ᵀ).rank = (B.toBlocks₂₁).rank
    exact Matrix.rank_transpose _
  have hRt : rR (tr L) = rQ L := by
    unfold rQ rR Qsp Rsp tr
    simp only [Submodule.map_coe, Set.image_image]
    congr 1
    refine Set.image_congr fun B _ => ?_
    show ((B.toBlocks₁₂)ᵀ).rank = (B.toBlocks₁₂).rank
    exact Matrix.rank_transpose _
  have h := sideQ h2 hk (tr L) hdimt hAt hrkt (hN.trans hle)
  rw [hQt, hRt] at h
  omega

/-- `5 ncrk(L) ≤ 8ρ` for `dim L ≤ 4`, `L ∋ diag(I_ρ, 0)` and all ranks `≤ ρ`. -/
theorem core [IsAlgClosed K] (h2 : H_dim2) (hk : stmt_krylov_comp) {ρ c b : ℕ}
    (L : Submodule K (Matrix (Fin ρ ⊕ Fin c) (Fin ρ ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ ρ) :
    5 * ncrkB L ≤ 8 * ρ := by
  by_cases hN : ρ + 1 ≤ ncrkB L
  · have hQ := sideQ h2 hk L hdim hA hrk hN
    have hR := sideR h2 hk L hdim hA hrk hN
    omega
  · omega

/-- Over an algebraically closed field, a space `L` with `dim L ≤ 4` and all ranks `≤ r` has
`5 ncrk(L) ≤ 8 r`. -/
theorem ncrk_le [IsAlgClosed K] (h2 : H_dim2) (hk : stmt_krylov_comp) {c b r : ℕ}
    (L : Submodule K (Matrix (Fin c) (Fin b) K)) (hdim : finrank K L ≤ 4) (hrk : ∀ B ∈ L, B.rank ≤ r) :
    5 * ncrkOver K (L : Set (Matrix (Fin c) (Fin b) K)) ≤ 8 * r := by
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
  have hcore := core h2 hk L₂ hdim₂ hA₂ hrank₂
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

/-- **The single-stage bound** (end of Lemma 2.2(3)): `ncrk(L) ≤ (8/5) crk(L)` for `dim_F(L) ≤ 4`, from
[Tom26c, Theorem 1.4(1)] (`H_dim2`) and Lemma 2.2(2) (`stmt_krylov_comp`). -/
theorem eight_fifths_of' (h2 : H_dim2) (hk : stmt_krylov_comp) : stmt_eight_fifths := by
  intro F _ n c b M hn
  rw [← Rec.ncrkL_bc M, ← Rec.commRank_bc (AlgebraicClosure F) M, Rec.ncrkL_eq, ← Rec.ncrk_span]
  refine ncrk_le h2 hk _ ?_ fun B hB => Rec.rank_le_commRank _ hB
  exact (finrank_range_le_card (R := AlgebraicClosure F) _).trans (by rw [Fintype.card_fin]; exact hn)

end KDV.EightFifths
