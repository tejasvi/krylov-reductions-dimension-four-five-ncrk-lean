import KDV.Spec3
import KDV.ResidualLA
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Theorem 1.3(1): `ncrk(L) ≤ (3/2) r` when `dim Q(L) ≤ 2` or `dim R(L) ≤ 2`

Let `L` be a space of `(r + c) × (r + b)` matrices over an algebraically closed field `K`, all of rank `≤ r`,
containing `A = diag(I_r, 0)`, and write `B = (P Q; R S)`. By Lemma 3.1(1), `R(B) Q(B) = 0` for all `B ∈ L`.

Assume `dim Q(L) ≤ 2`. Let `V_Q ⊆ K^r` be the span of the images of the `Q(B)` and `d_Q = dim V_Q`.
* If `Q(B₀) = 0`, then `R(B₀) Q(B) = R(B + B₀) Q(B + B₀) − R(B) Q(B) = 0`, so `R(B₀)` vanishes on `V_Q`. In
  coordinates `E₁ : K^{d_Q} ≅ V_Q`, the map `B ↦ R̃(B) = R(B) E₁` kills the kernel of `B ↦ Q(B)` on `L`, so
  `dim R̃(L) ≤ dim Q(L) ≤ 2`.
* By [Tom26c, Theorem 1.4(1)], `ncrk(Q(L)) = r_Q` and `ncrk(R̃(L)) = r̃ := crk(R̃(L))`. At a common generic point
  `B`, `R̃(B) Q̃(B) = R(B) Q(B) = 0` with `Q(B) = E₁ Q̃(B)`, so `r̃ + r_Q ≤ d_Q`.
* A compression `(U', V')` of `R̃(L)` gives the compression `(E₁ U', V')` of `R(L)`, so
  `ncrk(R(L)) ≤ r̃ + (r − d_Q) ≤ r − r_Q`.
By Lemma 3.1(2), `ncrk(L) ≤ r + min(r_Q, r − r_Q) ≤ (3/2) r`.

If `dim R(L) ≤ 2`, apply this to `Lᵀ`: compressions transpose (`(U, V) ↦ (V^⊥, U^⊥)`, `hasComp_transpose`), so
`ncrk(L) ≤ ncrk(Lᵀ)`.
-/

namespace KDV.Span1

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- `B ↦ Q(B)`. -/
noncomputable def TQ (K : Type) [Field K] (r c b : ℕ) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin r) (Fin b) K :=
  { toFun := fun B => B.toBlocks₁₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- `B ↦ R(B)`. -/
noncomputable def TR (K : Type) [Field K] (r c b : ℕ) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin c) (Fin r) K :=
  { toFun := fun B => B.toBlocks₂₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem TQ_apply (r c b : ℕ) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : TQ K r c b B = B.toBlocks₁₂ :=
  rfl

theorem TR_apply (r c b : ℕ) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : TR K r c b B = B.toBlocks₂₁ :=
  rfl

/-- A matrix killing every vector is zero. -/
theorem eq_zero_of_mulVec {m n : Type} [Fintype n] [DecidableEq n] {X : Matrix m n K} (h : ∀ v, X *ᵥ v = 0) :
    X = 0 :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by rw [Matrix.toLin'_apply, h, map_zero, LinearMap.zero_apply])

/-! ### The case `dim Q(L) ≤ 2` -/

theorem core [IsAlgClosed K] (h2 : H_dim2) {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrank : ∀ B ∈ L, B.rank ≤ r) (hQ2 : finrank K (L.map (TQ K r c b)) ≤ 2) :
    2 * ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) ≤ 3 * r := by
  have hRQ : ∀ B ∈ L, TR K r c b B * TQ K r c b B = 0 := fun B hB => by
    have h := (lem_higher_id K r c b L hA hrank B hB).2 0
    rwa [pow_zero, Matrix.mul_one] at h
  have hR0 : ∀ B₀ ∈ L, TQ K r c b B₀ = 0 → ∀ B ∈ L, TR K r c b B₀ * TQ K r c b B = 0 := by
    intro B₀ hB₀ hq B hB
    have h := hRQ (B + B₀) (L.add_mem hB hB₀)
    rw [map_add, map_add, hq, add_zero, Matrix.add_mul, hRQ B hB, zero_add] at h
    exact h
  -- the span `V_Q` of the images of `Q(L)`
  obtain ⟨VQ, hVQ⟩ : ∃ VQ : Submodule K (Fin r → K),
      VQ = Submodule.span K (⋃ B ∈ (L : Set _), Set.range (TQ K r c b B).mulVecLin) := ⟨_, rfl⟩
  have hQV : ∀ B ∈ L, ∀ w, TQ K r c b B *ᵥ w ∈ VQ := fun B hB w => by
    rw [hVQ]
    exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨B, hB, w, rfl⟩)
  have hkill : ∀ B₀ ∈ L, TQ K r c b B₀ = 0 → ∀ v ∈ VQ, TR K r c b B₀ *ᵥ v = 0 := by
    intro B₀ hB₀ hq v hv
    rw [hVQ] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, w, rfl⟩ := Set.mem_iUnion₂.mp hx
      show TR K r c b B₀ *ᵥ (TQ K r c b B *ᵥ w) = 0
      rw [Matrix.mulVec_mulVec, hR0 B₀ hB₀ hq B hB, Matrix.zero_mulVec]
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, hx, hy, add_zero]
    | smul a x _ hx => rw [Matrix.mulVec_smul, hx, smul_zero]
  -- adapted coordinates for `V_Q`
  obtain ⟨p', E₁, E₂, T₁, T₂, hET, hT1E1, -, -, -, hT2V, hE1V, hdimV⟩ := Residual.exists_adapted VQ
  have hd : finrank K VQ ≤ r := by
    rw [Fintype.card_fin] at hdimV
    omega
  let TRE : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin c) (Fin (finrank K VQ)) K :=
    { toFun := fun B => TR K r c b B * E₁
      map_add' := fun B B' => by rw [map_add, Matrix.add_mul]
      map_smul' := fun a B => by rw [map_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hTRE0 : ∀ B₀ ∈ L, TQ K r c b B₀ = 0 → TRE B₀ = 0 := by
    intro B₀ hB₀ hq
    show TR K r c b B₀ * E₁ = 0
    refine eq_zero_of_mulVec fun α => ?_
    rw [← Matrix.mulVec_mulVec]
    exact hkill B₀ hB₀ hq _ (hE1V α)
  -- `dim R̃(L) ≤ dim Q(L) ≤ 2`
  have hdimR : finrank K (L.map TRE) ≤ 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ((TQ K r c b).domRestrict L)
    have h2' := LinearMap.finrank_range_add_finrank_ker (TRE.domRestrict L)
    rw [LinearMap.range_domRestrict] at h1 h2'
    have hker : LinearMap.ker ((TQ K r c b).domRestrict L) ≤ LinearMap.ker (TRE.domRestrict L) := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx ⊢
      exact hTRE0 x x.2 hx
    have h3 := Submodule.finrank_mono hker
    omega
  -- `ncrk(R̃(L)) = r̃` and `ncrk(R(L)) ≤ r̃ + (r − d_Q)`
  have hnRE := h2 K c (finrank K VQ) (L.map TRE) hdimR
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = sSup ((fun X : Matrix (Fin c) (Fin (finrank K VQ)) K => X.rank) ''
      ((L.map TRE : Submodule K _) : Set (Matrix (Fin c) (Fin (finrank K VQ)) K))) := ⟨_, rfl⟩
  rw [← hρ] at hnRE
  have hnR : ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)) ≤
      ρ + (r - finrank K VQ) := by
    obtain ⟨U', V', hUV, hk⟩ := Popcount.hasComp_ncrk
      ((L.map TRE : Submodule K _) : Set (Matrix (Fin c) (Fin (finrank K VQ)) K))
    rw [hnRE, Fintype.card_fin] at hk
    refine Popcount.ncrk_le_of_hasComp _ ⟨U'.map E₁.mulVecLin, V', ?_, ?_⟩
    · rintro _ ⟨B, hB, rfl⟩ u hu
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
      have h := hUV (TRE B) (Submodule.mem_map_of_mem hB) x hx
      show B.toBlocks₂₁ *ᵥ (E₁ *ᵥ x) ∈ V'
      rw [Matrix.mulVec_mulVec]
      exact h
    · have h1 : finrank K U' ≤ finrank K (U'.map E₁.mulVecLin) := by
        have h := Submodule.finrank_map_le T₁.mulVecLin (U'.map E₁.mulVecLin)
        rwa [← Submodule.map_comp, ← Matrix.mulVecLin_mul, hT1E1, Matrix.mulVecLin_one, Submodule.map_id] at h
      have h2'' := Submodule.finrank_le U'
      rw [Module.finrank_fin_fun] at h2''
      rw [Fintype.card_fin]
      omega
  -- a common generic point: `r̃ + r_Q ≤ d_Q`
  obtain ⟨rQ, hrQ⟩ : ∃ rQ : ℕ, rQ = sSup ((fun X : Matrix (Fin r) (Fin b) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _))) := ⟨_, rfl⟩
  have hgen : ρ + rQ ≤ finrank K VQ := by
    obtain ⟨X₁, hX₁, hq⟩ := Nat.sSup_mem (s := (fun X : Matrix (Fin r) (Fin b) K => X.rank) ''
        ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)))
      ⟨_, ⟨_, ⟨_, hA, rfl⟩, rfl⟩⟩ ⟨r, by rintro _ ⟨X, -, rfl⟩; exact rank_le_height X⟩
    obtain ⟨B₁, hB₁, rfl⟩ := hX₁
    obtain ⟨X₂, hX₂, hr⟩ := Nat.sSup_mem (s := (fun X : Matrix (Fin c) (Fin (finrank K VQ)) K => X.rank) ''
        ((L.map TRE : Submodule K _) : Set (Matrix (Fin c) (Fin (finrank K VQ)) K)))
      ⟨_, ⟨_, Submodule.mem_map_of_mem hA, rfl⟩⟩ ⟨c, by rintro _ ⟨X, -, rfl⟩; exact rank_le_height X⟩
    obtain ⟨B₂, hB₂, rfl⟩ := Submodule.mem_map.mp hX₂
    have hq' : rQ ≤ (TQ K r c b B₁).rank := by
      rw [hrQ, ← hq]
      rfl
    have hr' : ρ ≤ (TRE B₂).rank := by
      rw [hρ, ← hr]
    obtain ⟨B, hB, h1, h2', -⟩ := Residual.exists_generic3 L (TQ K r c b) TRE (TQ K r c b) hB₁ hB₂ hB₁ hq' hr'
      (Nat.zero_le _)
    have hT2Q : T₂ * TQ K r c b B = 0 := by
      refine eq_zero_of_mulVec fun w => ?_
      rw [← Matrix.mulVec_mulVec]
      exact hT2V _ (hQV B hB w)
    have hfac : TQ K r c b B = E₁ * (T₁ * TQ K r c b B) := by
      calc TQ K r c b B = (E₁ * T₁ + E₂ * T₂) * TQ K r c b B := by rw [hET, Matrix.one_mul]
        _ = E₁ * (T₁ * TQ K r c b B) := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hT2Q, Matrix.mul_zero, add_zero]
    have hzero : TRE B * (T₁ * TQ K r c b B) = 0 := by
      show TR K r c b B * E₁ * (T₁ * TQ K r c b B) = 0
      rw [Matrix.mul_assoc, ← hfac]
      exact hRQ B hB
    have hsyl := Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
    rw [Fintype.card_fin] at hsyl
    have hle : (TQ K r c b B).rank ≤ (T₁ * TQ K r c b B).rank := by
      calc (TQ K r c b B).rank = (E₁ * (T₁ * TQ K r c b B)).rank := by rw [← hfac]
        _ ≤ (T₁ * TQ K r c b B).rank := Matrix.rank_mul_le_right _ _
    omega
  -- `ncrk(Q(L)) = r_Q` and Lemma 3.1(2)
  have hnQ : ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)) = rQ := by
    rw [hrQ]
    exact h2 K r b (L.map (TQ K r c b)) hQ2
  have H : ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) ≤
      r + min (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)))
        (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _))) :=
    (lem_higher_id_2 K r c b L hA hrank).2
  omega

/-! ### Transposition -/

/-- The orthogonal complement for the dot product. -/
noncomputable def perp {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule K (ι → K)) : Submodule K (ι → K) :=
  W.dualAnnihilator.comap (dotProductEquiv K ι).toLinearMap

theorem mem_perp {ι : Type} [Fintype ι] [DecidableEq ι] {W : Submodule K (ι → K)} {x : ι → K} :
    x ∈ perp W ↔ ∀ w ∈ W, x ⬝ᵥ w = 0 := by
  unfold perp
  rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  rfl

theorem finrank_perp {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule K (ι → K)) :
    finrank K (perp W) + finrank K W = Fintype.card ι := by
  unfold perp
  rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fintype_fun_eq_card] at h
  omega

/-- Compressions of the transposes give compressions of the same size. -/
theorem hasComp_transpose {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (S : Set (Matrix m n K)) {k : ℕ} (h : Popcount.HasComp (Matrix.transpose '' S) k) : Popcount.HasComp S k := by
  obtain ⟨U, V, hUV, hk⟩ := h
  refine ⟨perp V, perp U, fun A hA x hx => ?_, ?_⟩
  · rw [mem_perp] at hx ⊢
    intro u hu
    have h1 := hUV _ ⟨A, hA, rfl⟩ u hu
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    exact hx _ h1
  · have h1 := finrank_perp U
    have h2 := finrank_perp V
    have h3 := Submodule.finrank_le V
    rw [Module.finrank_fintype_fun_eq_card] at h3
    omega

theorem ncrk_le_transpose {c b : ℕ} (S : Set (Matrix (Fin c) (Fin b) K)) :
    ncrkOver K S ≤ ncrkOver K (Matrix.transpose '' S) :=
  Popcount.ncrk_le_of_hasComp S (hasComp_transpose S (Popcount.hasComp_ncrk _))

/-- `B ↦ Bᵀ`. -/
noncomputable def TT (K : Type) [Field K] (m n : Type) : Matrix m n K →ₗ[K] Matrix n m K :=
  { toFun := Matrix.transpose, map_add' := Matrix.transpose_add, map_smul' := fun a B => Matrix.transpose_smul a B }

/-! ### Theorem 1.3(1) -/

/-- **Theorem 1.3(1)**, from [Tom26c, Theorem 1.4(1)] alone. -/
theorem thm_4d_span1_of_dim2 (h2 : H_dim2) : stmt_thm_4d_span1 := by
  intro K _ _ r c b L _ _ hA hrank hdim
  rcases hdim with hQ | hR
  · have hQ' : finrank K (L.map (TQ K r c b)) ≤ 2 := by
      have e : Submodule.span K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' L) =
          L.map (TQ K r c b) := Submodule.span_eq (L.map (TQ K r c b))
      rwa [e] at hQ
    exact core h2 L hA hrank hQ'
  · set Lt := L.map (TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) with hLt
    have hAt : Matrix.fromBlocks 1 0 0 0 ∈ Lt := by
      rw [hLt]
      refine Submodule.mem_map.mpr ⟨_, hA, ?_⟩
      show (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)ᵀ = _
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_zero,
        Matrix.transpose_zero]
    have hrankt : ∀ B ∈ Lt, B.rank ≤ r := by
      intro B hB
      rw [hLt] at hB
      obtain ⟨B', hB', rfl⟩ := Submodule.mem_map.mp hB
      show (B'ᵀ).rank ≤ r
      rw [Matrix.rank_transpose]
      exact hrank B' hB'
    have hQt : finrank K (Lt.map (TQ K r b c)) ≤ 2 := by
      have e1 : Lt.map (TQ K r b c) = (L.map (TR K r c b)).map (TT K (Fin c) (Fin r)) := by
        rw [hLt, ← Submodule.map_comp, ← Submodule.map_comp]
        congr 1
      have e2 : Submodule.span K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' L) =
          L.map (TR K r c b) := Submodule.span_eq (L.map (TR K r c b))
      rw [e2] at hR
      rw [e1]
      exact (Submodule.finrank_map_le _ _).trans hR
    have hcore := core h2 Lt hAt hrankt hQt
    have hle := ncrk_le_transpose ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _))
    have he : Matrix.transpose '' ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) =
        (fun B : Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin c) K => Matrix.reindex finSumFinEquiv finSumFinEquiv B) ''
          (Lt : Set _) := by
      rw [hLt, Submodule.map_coe, Set.image_image, Set.image_image]
      exact Set.image_congr fun B _ => Matrix.transpose_reindex _ _ _
    rw [he] at hle
    omega

/-- **Theorem 1.3(1)** (`stmt_thm_4d_span1`). The bound uses only [Tom26c, Theorem 1.4(1)]; the hypothesis
`dim L ≤ 4` (and hence the `3`-dimensional bound) is not needed. -/
theorem thm_4d_span1_of (h2 : H_dim2) (_h3 : stmt_dim3_ub) : stmt_thm_4d_span1 :=
  thm_4d_span1_of_dim2 h2

end KDV.Span1
