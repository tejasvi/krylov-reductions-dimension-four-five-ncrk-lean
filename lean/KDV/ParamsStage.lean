import KDV.ParamsAux
import KDV.Spec6

/-!
# The two Krylov stages

Let `L` be a space of `(r + c) × (r + b)` matrices over an algebraically closed field, `dim L ≤ 4`, all ranks `≤ r`,
containing `A = diag(I_r, 0)`, with `N = ncrk(L) − r ≥ 1`.

* `stage1`: the stage interface `stmt_stage` for the pair space `W₁ = {(Q(B), R(B))}` (`pr1`; `dim W₁ ≤ 3` since
  `A ↦ 0`), translated to `L`: parameters `s, r₁, z₀, r_{Q_Q}`, a compression `(U, V)` of `Q(L)`, and
  `k_t = dim C`, `C = span ⋃ R(B) V` (`Stage1.Csp`).
* `stage2`: the same for `W₂ = {(R₂bot(B)ᵀ, Q₂₁(B)ᵀ)}` (`pr2`), with `R₂bot = T₂_C R E₂` and `Q₂₁ = T₂ Q G₂` in
  adapted coordinates `D₁`, `DC` of the first stage: parameters `s', r₁', z₀', r'_{R_R}`, a compression `(U₂, V₂)`
  of `R₂bot(L)ᵀ`, and `k_t' = dim S₂`, `S₂ = span ⋃ Q₂₁(B)ᵀ V₂` (`S2`).
* `R_low(B) = G₁ᵀ R₂bot(B) T₁ᵀ` in adapted coordinates `D₂` of `(U₂, V₂)` (`rlowLin`): `M R(B) = R_low(B) E₁ᵀ T₂`
  for `M = G₁ᵀ T₂_C` (`hM_rlow`), and `dim R(V') + rank R_low(B) ≤ rank R(B)` for `V' = V ⊔ E₂(V₂^⊥)`
  (`hlow_rlow`).
-/

namespace KDV.Params

open Matrix Module MLNC KDV.Residual KDV.EightFifths KDV.Alpha5 KDV.ResBounds KDV.Stage1

variable {K : Type} [Field K]

/-! ### The pair maps -/

/-- `B ↦ (Q(B), R(B))`. -/
noncomputable def pr1 (K : Type) [Field K] (r c b : ℕ) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K :=
  (Span1.TQ K r c b).prod (Span1.TR K r c b)

section Stage2Defs

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)} {C : Submodule K (Fin c → K)}

/-- `B ↦ (R₂bot(B)ᵀ, Q₂₁(B)ᵀ)`. -/
noncomputable def pr2 (D : Coords r b U V) (DC : AdaptedC C) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin D.p') (Fin DC.p') K × Matrix (Fin D.q) (Fin D.p') K :=
  ((Span1.TT K _ _).comp (R₂botLin D DC)).prod ((Span1.TT K _ _).comp (Q₂₁Lin D))

/-- `S₂ = span ⋃_{B ∈ L} Q₂₁(B)ᵀ V₂`. -/
noncomputable def S2 (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D : Coords r b U V)
    (V₂ : Submodule K (Fin D.p' → K)) : Submodule K (Fin D.q → K) :=
  Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (V₂.map (D.T₂ * B.toBlocks₁₂ * D.G₂)ᵀ.mulVecLin : Set (Fin D.q → K)))

/-- `B ↦ R_low(B) = G₁ᵀ R₂bot(B) T₁ᵀ`. -/
noncomputable def rlowLin (D : Coords r b U V) (DC : AdaptedC C) {U₂ : Submodule K (Fin DC.p' → K)}
    {V₂ : Submodule K (Fin D.p' → K)} (D₂ : Coords D.p' DC.p' U₂ V₂) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin (finrank K U₂)) (Fin (finrank K V₂)) K where
  toFun B := D₂.G₁ᵀ * (DC.T₂ * B.toBlocks₂₁ * D.E₂) * D₂.T₁ᵀ
  map_add' A B := by
    show D₂.G₁ᵀ * (DC.T₂ * (A.toBlocks₂₁ + B.toBlocks₂₁) * D.E₂) * D₂.T₁ᵀ =
      D₂.G₁ᵀ * (DC.T₂ * A.toBlocks₂₁ * D.E₂) * D₂.T₁ᵀ + D₂.G₁ᵀ * (DC.T₂ * B.toBlocks₂₁ * D.E₂) * D₂.T₁ᵀ
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by
    show D₂.G₁ᵀ * (DC.T₂ * (t • A.toBlocks₂₁) * D.E₂) * D₂.T₁ᵀ =
      t • (D₂.G₁ᵀ * (DC.T₂ * A.toBlocks₂₁ * D.E₂) * D₂.T₁ᵀ)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]

end Stage2Defs

/-! ### Stage 1 -/

/-- **Stage 1**, translated from the pair space `W₁` to `L`. -/
theorem stage1 (hst : stmt_stage) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) :
    ∃ (s r1 z0 rQQ : ℕ) (U : Submodule K (Fin b → K)) (V : Submodule K (Fin r → K)),
      (∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) ∧
      finrank K V ≤ s + r1 ∧ b - finrank K U + s ≤ crk (Qsp L) ∧ r1 + z0 ≤ s ∧
      ncrkB L ≤ r + crk (Qsp L) + rQQ ∧ ncrkB L ≤ r + crk (Qsp L) + r1 ∧ rQQ + r1 ≤ s ∧
      (∃ B ∈ L, s ≤ finrank K (U.map B.toBlocks₁₂.mulVecLin)) ∧
      finrank K (Csp L V) ≤ r1 ∧
      (∃ B ∈ L, finrank K (Csp L V) ≤ finrank K (V.map B.toBlocks₂₁.mulVecLin)) ∧
      ncrkB L + z0 + finrank K (Csp L V) ≤ r + crk (Qsp L) + s ∧
      (∀ D : Coords r b U V, 3 * finrank K (Csp L V) + s ≤ 2 * r1 + z0 + rowDim (R1 D L)) := by
  have hr := one_le_r L hrk hN
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (MLNC.lem_higher_id K r c b L hA hrk B hB).2 0
  have hdim₁ : finrank K (L.map (pr1 K r c b)) ≤ 3 := by
    have h := finrank_map_succ_le L (pr1 K r c b) hA (A_ne_zero hr)
      (Prod.ext (by ext i j; rfl) (by ext i j; rfl))
    omega
  have hRQ₁ : ∀ w ∈ L.map (pr1 K r c b), w.2 * w.1 = 0 :=
    (forall_mem_map _ L (fun w : Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K => w.2 * w.1 = 0)).mpr
      fun B hB => hRQ B hB
  obtain ⟨s, r1, z0, rQQ, U, V, hUV, hVd, hUd, hrz, hsr, hb1, hb2, hc, -, he⟩ :=
    hst K r b c (L.map (pr1 K r c b)) hdim₁ hRQ₁
  obtain ⟨he1, he2, he3, he4⟩ := he
  -- translations from `W₁` to `L`
  have hrQ : sSup ((fun w : Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K => w.1.rank) ''
      ((L.map (pr1 K r c b) : Submodule K _) : Set _)) = crk (Qsp L) := by
    unfold crk Qsp
    rw [image_map, image_map]
    rfl
  have hnQ : ncrkOver K ((fun w : Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K => w.1) ''
      ((L.map (pr1 K r c b) : Submodule K _) : Set _)) = ncrkS (Qsp L) := by
    unfold ncrkS Qsp
    rw [image_map, Submodule.map_coe]
    rfl
  have hkt : finrank K (Submodule.span K (⋃ w ∈ ((L.map (pr1 K r c b) : Submodule K _) :
      Set (Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K)), (V.map w.2.mulVecLin : Set (Fin c → K)))) =
      finrank K (Csp L V) := by
    unfold Csp
    rw [biUnion_map]
    rfl
  rw [hrQ] at hUd hsr hb1 he3
  rw [hnQ] at hb1 he3
  rw [hkt] at he1 he2 he3 he4
  have hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V := (forall_mem_map _ L _).mp hUV
  -- `N ≤ ncrk Q(L)` (Lemma 3.1(2)) and `ncrk Q(L) ≤ dim V + codim U`
  have hHI2 := (lem_higher_id_2 K r c b L hA hrk).2
  have hNQ : ncrkB L ≤ r + ncrkS (Qsp L) := hHI2.trans (Nat.add_le_add_left (min_le_left _ _) _)
  have hcomp : ncrkS (Qsp L) ≤ finrank K V + (b - finrank K U) := by
    refine Popcount.ncrk_le_of_hasComp _ ⟨U, V, fun X hX u hu => ?_, by rw [Fintype.card_fin]⟩
    obtain ⟨B, hB, rfl⟩ := hX
    exact hQ B hB u hu
  refine ⟨s, r1, z0, rQQ, U, V, hQ, hVd, by omega, hrz, by omega, by omega, hb2,
    (exists_mem_map _ L _).mp hc, he1, (exists_mem_map _ L _).mp he2, by omega, fun D => ?_⟩
  have h := he4 _ D.E₁ (range_E₁ D)
  have e : finrank K (Submodule.span K (⋃ w ∈ ((L.map (pr1 K r c b) : Submodule K _) :
      Set (Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K)), Set.range (w.2 * D.E₁)ᵀ.mulVecLin)) =
      rowDim (R1 D L) := by
    unfold rowDim rowSpan R1
    rw [biUnion_map, Set.biUnion_image]
    rfl
  rw [e] at h
  exact h

/-! ### Stage 2 -/

/-- **Stage 2**, translated from the pair space `W₂` to `L`. -/
theorem stage2 (hst : stmt_stage) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L)
    {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)} (D₁ : Coords r b U V)
    (DC : AdaptedC (Csp L V)) :
    ∃ (s r1 z0 rRR : ℕ) (U₂ : Submodule K (Fin DC.p' → K)) (V₂ : Submodule K (Fin D₁.p' → K)),
      (∀ B ∈ L, ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) ∧
      finrank K V₂ ≤ s + r1 ∧ DC.p' - finrank K U₂ + s ≤ crk (L.map (R₂botLin D₁ DC)) ∧ r1 + z0 ≤ s ∧
      ncrkS (L.map (R₂botLin D₁ DC)) ≤ crk (L.map (R₂botLin D₁ DC)) + rRR ∧
      ncrkS (L.map (R₂botLin D₁ DC)) ≤ crk (L.map (R₂botLin D₁ DC)) + r1 ∧ rRR + r1 ≤ s ∧
      (∃ B ∈ L, s ≤ finrank K (U₂.map (R₂botLin D₁ DC B)ᵀ.mulVecLin)) ∧
      (∀ B ∈ L, finrank K (U₂.map (R₂botLin D₁ DC B)ᵀ.mulVecLin) ≤ s) ∧
      finrank K (S2 L D₁ V₂) ≤ r1 ∧
      ncrkS (L.map (R₂botLin D₁ DC)) + z0 + finrank K (S2 L D₁ V₂) ≤ crk (L.map (R₂botLin D₁ DC)) + s ∧
      (∀ D₂ : Coords D₁.p' DC.p' U₂ V₂, 3 * finrank K (S2 L D₁ V₂) + s ≤ 2 * r1 + z0 +
        colDim ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
          D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂) '' (L : Set _))) := by
  have hr := one_le_r L hrk hN
  have hdim₂ : finrank K (L.map (pr2 D₁ DC)) ≤ 3 := by
    have h := finrank_map_succ_le L (pr2 D₁ DC) hA (A_ne_zero hr)
      (Prod.ext (by show (R₂botLin D₁ DC _)ᵀ = 0; rw [R₂bot_A, Matrix.transpose_zero])
        (by show (Q₂₁Lin D₁ _)ᵀ = 0; rw [Q₂₁_A, Matrix.transpose_zero]))
    omega
  have hRQ₂ : ∀ w ∈ L.map (pr2 D₁ DC), w.2 * w.1 = 0 := by
    refine (forall_mem_map _ L (fun w : Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K =>
      w.2 * w.1 = 0)).mpr fun B hB => ?_
    show (Q₂₁Lin D₁ B)ᵀ * (R₂botLin D₁ DC B)ᵀ = 0
    rw [← Matrix.transpose_mul, R₂bot_mul_Q₂₁ L hA hrk D₁ DC B hB, Matrix.transpose_zero]
  obtain ⟨s, r1, z0, rRR, U₂, V₂, hUV, hVd, hUd, hrz, hsr, hb1, hb2, hc, hd, he⟩ :=
    hst K D₁.p' DC.p' D₁.q (L.map (pr2 D₁ DC)) hdim₂ hRQ₂
  obtain ⟨he1, he2, he3, he4⟩ := he
  -- translations from `W₂` to `L`
  have hrQ : sSup ((fun w : Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K => w.1.rank) ''
      ((L.map (pr2 D₁ DC) : Submodule K _) : Set _)) = crk (L.map (R₂botLin D₁ DC)) := by
    unfold crk
    rw [image_map, image_map]
    congr 1
    refine Set.image_congr fun B _ => ?_
    show ((R₂botLin D₁ DC B)ᵀ).rank = (R₂botLin D₁ DC B).rank
    exact Matrix.rank_transpose _
  have hnQ : ncrkS (L.map (R₂botLin D₁ DC)) ≤
      ncrkOver K ((fun w : Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K => w.1) ''
        ((L.map (pr2 D₁ DC) : Submodule K _) : Set _)) := by
    have h := Span1.ncrk_le_transpose ((L.map (R₂botLin D₁ DC) : Submodule K _) :
      Set (Matrix (Fin DC.p') (Fin D₁.p') K))
    have e : (fun w : Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K => w.1) ''
        ((L.map (pr2 D₁ DC) : Submodule K _) : Set _) =
        Matrix.transpose '' ((L.map (R₂botLin D₁ DC) : Submodule K _) : Set (Matrix (Fin DC.p') (Fin D₁.p') K)) := by
      rw [image_map, Submodule.map_coe, Set.image_image]
      rfl
    rw [e]
    exact h
  have hkt : finrank K (Submodule.span K (⋃ w ∈ ((L.map (pr2 D₁ DC) : Submodule K _) :
      Set (Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K)),
      (V₂.map w.2.mulVecLin : Set (Fin D₁.q → K)))) = finrank K (S2 L D₁ V₂) := by
    unfold S2
    rw [biUnion_map]
    rfl
  rw [hrQ] at hUd hsr hb1 he3
  rw [hkt] at he1 he3 he4
  have hnc : ncrkS (L.map (R₂botLin D₁ DC)) ≤ finrank K V₂ + (DC.p' - finrank K U₂) := by
    have hc' : ncrkOver K ((fun w : Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K => w.1) ''
        ((L.map (pr2 D₁ DC) : Submodule K _) : Set _)) ≤ finrank K V₂ + (DC.p' - finrank K U₂) := by
      refine Popcount.ncrk_le_of_hasComp _ ⟨U₂, V₂, fun X hX u hu => ?_, by rw [Fintype.card_fin]⟩
      obtain ⟨w, hw, rfl⟩ := hX
      exact hUV w hw u hu
    exact hnQ.trans hc'
  refine ⟨s, r1, z0, rRR, U₂, V₂, (forall_mem_map _ L _).mp hUV, hVd, by omega, hrz, hnQ.trans hb1,
    by omega, hb2, (exists_mem_map _ L _).mp hc, (forall_mem_map _ L _).mp hd, he1,
    (Nat.add_le_add_right (Nat.add_le_add_right hnQ _) _).trans he3, fun D₂ => ?_⟩
  have h := he4 _ D₂.E₁ (range_E₁ D₂)
  have hF : ∀ B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K,
      ((pr2 D₁ DC B).2 * D₂.E₁)ᵀ = D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂ := by
    intro B
    show ((D₁.T₂ * B.toBlocks₁₂ * D₁.G₂)ᵀ * D₂.E₁)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hset : (⋃ w ∈ ((L.map (pr2 D₁ DC) : Submodule K _) :
      Set (Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K)),
      Set.range (w.2 * D₂.E₁)ᵀ.mulVecLin) =
      ⋃ X ∈ (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂) '' (L : Set _), Set.range X.mulVecLin := by
    rw [biUnion_map, Set.biUnion_image]
    refine Set.iUnion₂_congr fun B _ => ?_
    show Set.range ((pr2 D₁ DC B).2 * D₂.E₁)ᵀ.mulVecLin =
      Set.range (D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂).mulVecLin
    rw [hF B]
  have e : finrank K (Submodule.span K (⋃ w ∈ ((L.map (pr2 D₁ DC) : Submodule K _) :
      Set (Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K)),
      Set.range (w.2 * D₂.E₁)ᵀ.mulVecLin)) =
      colDim ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂) '' (L : Set _)) := by
    unfold colDim colSpan
    rw [hset]
  rw [e] at h
  exact h

/-! ### The low block `R_low` -/

section Rlow

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- **`M R(B) = R_low(B) E₁ᵀ T₂`** for `M = G₁ᵀ T₂_C`. -/
theorem hM_rlow (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D₁ : Coords r b U V)
    (DC : AdaptedC (Csp L V)) {U₂ : Submodule K (Fin DC.p' → K)} {V₂ : Submodule K (Fin D₁.p' → K)}
    (D₂ : Coords D₁.p' DC.p' U₂ V₂) (hQ₂ : ∀ B ∈ L, ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) :
    ∀ B ∈ L, (D₂.G₁ᵀ * DC.T₂) * B.toBlocks₂₁ = rlowLin D₁ DC D₂ B * D₂.E₁ᵀ * D₁.T₂ := by
  intro B hB
  have e1 := T₂R_eq D₁ DC (map_le_Csp hB)
  have e2 := T₂_mul_G₁ D₂ (hQ₂ B hB)
  have e3 : D₂.G₁ᵀ * (DC.T₂ * B.toBlocks₂₁ * D₁.E₂) * D₂.T₂ᵀ = 0 := by
    have h := congrArg Matrix.transpose e2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    exact h
  have e4 : D₂.T₁ᵀ * D₂.E₁ᵀ + D₂.T₂ᵀ * D₂.E₂ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add, D₂.hE, Matrix.transpose_one]
  show D₂.G₁ᵀ * DC.T₂ * B.toBlocks₂₁ = D₂.G₁ᵀ * (DC.T₂ * B.toBlocks₂₁ * D₁.E₂) * D₂.T₁ᵀ * D₂.E₁ᵀ * D₁.T₂
  conv_lhs => rw [Matrix.mul_assoc, e1]
  generalize DC.T₂ * B.toBlocks₂₁ * D₁.E₂ = R₂ at e3 ⊢
  have hX : D₂.G₁ᵀ * R₂ = D₂.G₁ᵀ * R₂ * D₂.T₁ᵀ * D₂.E₁ᵀ := by
    calc D₂.G₁ᵀ * R₂ = D₂.G₁ᵀ * R₂ * (D₂.T₁ᵀ * D₂.E₁ᵀ + D₂.T₂ᵀ * D₂.E₂ᵀ) := by rw [e4, Matrix.mul_one]
      _ = D₂.G₁ᵀ * R₂ * D₂.T₁ᵀ * D₂.E₁ᵀ + D₂.G₁ᵀ * R₂ * D₂.T₂ᵀ * D₂.E₂ᵀ := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = D₂.G₁ᵀ * R₂ * D₂.T₁ᵀ * D₂.E₁ᵀ := by rw [e3, Matrix.zero_mul, add_zero]
  rw [← Matrix.mul_assoc]
  conv_lhs => rw [hX]

/-- **`dim R(V') + rank R_low(B) ≤ rank R(B)`** for `V' = V ⊔ E₂(V₂^⊥)`, in the form
`rank R(B) E₁' + rank R_low(B) ≤ rank R(B)` for adapted coordinates `D'` of any compression with space `V'`. -/
theorem hlow_rlow (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D₁ : Coords r b U V)
    (DC : AdaptedC (Csp L V)) {U₂ : Submodule K (Fin DC.p' → K)} {V₂ : Submodule K (Fin D₁.p' → K)}
    (D₂ : Coords D₁.p' DC.p' U₂ V₂) (hQ₂ : ∀ B ∈ L, ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂)
    {U' : Submodule K (Fin b → K)} (D' : Coords r b U' (Vbig D₁ V₂)) :
    ∀ B ∈ L, (B.toBlocks₂₁ * D'.E₁).rank + (rlowLin D₁ DC D₂ B).rank ≤ B.toBlocks₂₁.rank := by
  intro B hB
  have hV' : ∀ v ∈ V, ((D₂.G₁ᵀ * DC.T₂) * B.toBlocks₂₁).mulVecLin v = 0 := by
    intro v hv
    show ((D₂.G₁ᵀ * DC.T₂) * B.toBlocks₂₁) *ᵥ v = 0
    have hC : B.toBlocks₂₁ *ᵥ v ∈ Csp L V := map_le_Csp hB (Submodule.mem_map_of_mem hv)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, DC.hC _ hC, Matrix.mulVec_zero]
  have hM' : ∀ y ∈ Span1.perp V₂, ((D₂.G₁ᵀ * DC.T₂) * B.toBlocks₂₁).mulVecLin (D₁.E₂ *ᵥ y) = 0 := by
    intro y hy
    show ((D₂.G₁ᵀ * DC.T₂) * B.toBlocks₂₁) *ᵥ (D₁.E₂ *ᵥ y) = 0
    have hperp : (DC.T₂ * B.toBlocks₂₁ * D₁.E₂) *ᵥ y ∈ Span1.perp U₂ := by
      rw [Span1.mem_perp]
      intro u hu
      have h1 : y ⬝ᵥ ((R₂botLin D₁ DC B)ᵀ *ᵥ u) = 0 := (Span1.mem_perp.mp hy) _ (hQ₂ B hB u hu)
      have h2 := dot_transpose (R₂botLin D₁ DC B)ᵀ y u
      rw [Matrix.transpose_transpose, h1] at h2
      exact h2
    have h3 := transpose_perp D₂.G₁ D₂.hU hperp
    rw [Matrix.mulVec_mulVec, show (D₂.G₁ᵀ * DC.T₂) * B.toBlocks₂₁ * D₁.E₂ =
      D₂.G₁ᵀ * (DC.T₂ * B.toBlocks₂₁ * D₁.E₂) by simp only [Matrix.mul_assoc], ← Matrix.mulVec_mulVec]
    exact h3
  have hkill : ∀ v ∈ Vbig D₁ V₂, (D₂.G₁ᵀ * DC.T₂) *ᵥ (B.toBlocks₂₁ *ᵥ v) = 0 := by
    intro v hv
    have h := kill_Vbig D₁ V₂ _ hV' hM' v hv
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at h
    exact h
  have h := rank_add_le_of_kill (D₂.G₁ᵀ * DC.T₂) B.toBlocks₂₁ (D₁.E₂ * D₂.T₁ᵀ) (Vbig D₁ V₂) hkill
  have e1 : (D₂.G₁ᵀ * DC.T₂) * B.toBlocks₂₁ * (D₁.E₂ * D₂.T₁ᵀ) = rlowLin D₁ DC D₂ B := by
    show _ = D₂.G₁ᵀ * (DC.T₂ * B.toBlocks₂₁ * D₁.E₂) * D₂.T₁ᵀ
    simp only [Matrix.mul_assoc]
  have e2 : (B.toBlocks₂₁ * D'.E₁).rank = finrank K ((Vbig D₁ V₂).map B.toBlocks₂₁.mulVecLin) := by
    rw [map_eq_range D' B.toBlocks₂₁]
    rfl
  rw [e1] at h
  omega

/-- `rank R_low(B) = rank T₁ R₂bot(B)ᵀ G₁ ≥ dim R₂bot(B)ᵀ U₂`. -/
theorem rank_rlow_ge (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D₁ : Coords r b U V)
    (DC : AdaptedC (Csp L V)) {U₂ : Submodule K (Fin DC.p' → K)} {V₂ : Submodule K (Fin D₁.p' → K)}
    (D₂ : Coords D₁.p' DC.p' U₂ V₂) {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (hQ₂ : ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) :
    finrank K (U₂.map (R₂botLin D₁ DC B)ᵀ.mulVecLin) ≤ (rlowLin D₁ DC D₂ B).rank := by
  have h := finrank_map_U_le D₂ hQ₂
  have e : (rlowLin D₁ DC D₂ B) = (D₂.T₁ * (R₂botLin D₁ DC B)ᵀ * D₂.G₁)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
    rfl
  rw [e, Matrix.rank_transpose]
  exact h

end Rlow

end KDV.Params
