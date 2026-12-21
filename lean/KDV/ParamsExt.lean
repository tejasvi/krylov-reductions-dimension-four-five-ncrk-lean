import KDV.Params
import KDV.SpecSyz

/-!
# The extended Krylov parameters (`stmt_krylov_params_ext`)

The two Krylov stages are run exactly as for `stmt_krylov_params` (`KDV.Params.krylov_params_of_stage`), now from the
explicit stage interface `stmt_stage_explicit` (`stage1x`, `stage2x`, which also carry the block counts (h) and the
explicit terminal data), and give in addition:

* E2 (`ineq_E2`): `2N ≤ 3(r − r_R + k_Q − s_Q)`. The residual `𝓜 = (P₂₁ Q₂₁; R₁ 0)` of the first stage has
  `dim 𝓜 ≤ 3`, `ncrk 𝓜 ≥ N` and, at a common generic point, `crk 𝓜 ≤ r − r_R + k_Q − s_Q`; apply
  `[Tom26c, Theorem 1.4(2)]` (`2 ncrk ≤ 3 crk`).
* E3 (`ineq_E3`): `2N ≤ 3(r − r_Q + k_R' − s_R')`, the same for the residual of the compression
  `(U_max(V'), V')` of the second stage (`N_crk`: `crk 𝓜 ≤ r − r_Q + q − σ`, with `q ≤ k_R'` and `σ ≥ s_R'`).
* E1 (`five_N`): `5N ≤ 3r + 3(r_Q − r_R)`, from E2, `k_Q ≤ r_{1Q}`, `r_{Q_Q} + r_{1Q} ≤ s_Q` and
  `N ≤ r_Q + r_{Q_Q}`; applied to `Lᵀ` (`Q(Lᵀ) = R(L)ᵀ`, `R(Lᵀ) = Q(L)ᵀ`, `ncrk(Lᵀ) = ncrk(L)`) it gives
  `5N ≤ 3r + 3(r_R − r_Q)`.
* E4: the block counts (h) of both stages.
* E5: in the case `ε ≡ 1`, `z₀ = 0`, `k_t = r₁ ≥ 1` of both stages, `s = 2 r₁` and Proposition 3.1 (`stmt_prop31`) gives
  `N ≤ r − s_Q − s_R'`.
-/

namespace KDV.ParamsExt

open Matrix Module MLNC KDV.Residual KDV.EightFifths KDV.Alpha5 KDV.ResBounds KDV.Stage1 KDV.Params KDV.Syz

variable {K : Type} [Field K]

/-- The stage interface, forgetting the block counts and the explicit data. -/
theorem stage_of_explicit (h : stmt_stage_explicit) : stmt_stage := by
  intro K _ _ ρ β γ W hdim hRQ
  obtain ⟨s, r1, z0, rQQ, m1, m1one, U, V, a1, a2, a3, a4, a5, b1, b2, c1, d1, -, -, -, -, e⟩ :=
    h K ρ β γ W hdim hRQ
  obtain ⟨e1, e2, e3, e4, -⟩ := e
  exact ⟨s, r1, z0, rQQ, U, V, a1, a2, a3, a4, a5, b1, b2, c1, d1, e1, e2, e3, e4⟩

/-! ### The two stages with the block counts -/

/-- **Stage 1** with the block counts and the explicit terminal data. -/
theorem stage1x (hstx : stmt_stage_explicit) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) :
    ∃ (s r1 z0 rQQ m1 m1one : ℕ) (U : Submodule K (Fin b → K)) (V : Submodule K (Fin r → K)),
      (∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) ∧
      finrank K V ≤ s + r1 ∧ b - finrank K U + s ≤ crk (Qsp L) ∧ r1 + z0 ≤ s ∧
      ncrkB L ≤ r + crk (Qsp L) + rQQ ∧ ncrkB L ≤ r + crk (Qsp L) + r1 ∧ rQQ + r1 ≤ s ∧
      (∃ B ∈ L, s ≤ finrank K (U.map B.toBlocks₁₂.mulVecLin)) ∧
      finrank K (Csp L V) ≤ r1 ∧
      (∃ B ∈ L, finrank K (Csp L V) ≤ finrank K (V.map B.toBlocks₂₁.mulVecLin)) ∧
      ncrkB L + z0 + finrank K (Csp L V) ≤ r + crk (Qsp L) + s ∧
      (∀ D : Coords r b U V, 3 * finrank K (Csp L V) + s ≤ 2 * r1 + z0 + rowDim (R1 D L)) ∧
      s = r1 + m1 + z0 ∧ m1one ≤ m1 ∧ (m1one = m1 → r1 = m1) ∧ rQQ ≤ m1one + z0 ∧
      (z0 = 0 → m1one = m1 → 1 ≤ r1 → finrank K (Csp L V) = r1 →
        StageExplicit (L.map (pr1 K r c b)) r1 U V) := by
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
  obtain ⟨s, r1, z0, rQQ, m1, m1one, U, V, hUV, hVd, hUd, hrz, hsr, hb1, hb2, hc, -, hh1, hh2, hh3, hh4, he⟩ :=
    hstx K r b c (L.map (pr1 K r c b)) hdim₁ hRQ₁
  obtain ⟨he1, he2, he3, he4, hex⟩ := he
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
  rw [hkt] at he1 he2 he3 he4 hex
  have hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V := (forall_mem_map _ L _).mp hUV
  -- `N ≤ ncrk Q(L)` (Lemma 3.1(2)) and `ncrk Q(L) ≤ dim V + codim U`
  have hHI2 := (lem_higher_id_2 K r c b L hA hrk).2
  have hNQ : ncrkB L ≤ r + ncrkS (Qsp L) := hHI2.trans (Nat.add_le_add_left (min_le_left _ _) _)
  have hcomp : ncrkS (Qsp L) ≤ finrank K V + (b - finrank K U) := by
    refine Popcount.ncrk_le_of_hasComp _ ⟨U, V, fun X hX u hu => ?_, by rw [Fintype.card_fin]⟩
    obtain ⟨B, hB, rfl⟩ := hX
    exact hQ B hB u hu
  refine ⟨s, r1, z0, rQQ, m1, m1one, U, V, hQ, hVd, by omega, hrz, by omega, by omega, hb2,
    (exists_mem_map _ L _).mp hc, he1, (exists_mem_map _ L _).mp he2, by omega, fun D => ?_, hh1, hh2, hh3, hh4, hex⟩
  have h := he4 _ D.E₁ (range_E₁ D)
  have e : finrank K (Submodule.span K (⋃ w ∈ ((L.map (pr1 K r c b) : Submodule K _) :
      Set (Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K)), Set.range (w.2 * D.E₁)ᵀ.mulVecLin)) =
      rowDim (R1 D L) := by
    unfold rowDim rowSpan R1
    rw [biUnion_map, Set.biUnion_image]
    rfl
  rw [e] at h
  exact h

/-- **Stage 2** with the block counts and the explicit terminal data. -/
theorem stage2x (hstx : stmt_stage_explicit) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L)
    {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)} (D₁ : Coords r b U V)
    (DC : AdaptedC (Csp L V)) :
    ∃ (s r1 z0 rRR m1 m1one : ℕ) (U₂ : Submodule K (Fin DC.p' → K)) (V₂ : Submodule K (Fin D₁.p' → K)),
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
          D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂) '' (L : Set _))) ∧
      (∀ w ∈ L.map (pr2 D₁ DC), ∀ u ∈ U₂, w.1 *ᵥ u ∈ V₂) ∧
      s = r1 + m1 + z0 ∧ m1one ≤ m1 ∧ (m1one = m1 → r1 = m1) ∧ rRR ≤ m1one + z0 ∧
      (z0 = 0 → m1one = m1 → 1 ≤ r1 → finrank K (S2 L D₁ V₂) = r1 →
        StageExplicit (L.map (pr2 D₁ DC)) r1 U₂ V₂) := by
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
  obtain ⟨s, r1, z0, rRR, m1, m1one, U₂, V₂, hUV, hVd, hUd, hrz, hsr, hb1, hb2, hc, hd, hh1, hh2, hh3, hh4, he⟩ :=
    hstx K D₁.p' DC.p' D₁.q (L.map (pr2 D₁ DC)) hdim₂ hRQ₂
  obtain ⟨he1, he2, he3, he4, hex⟩ := he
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
  rw [hkt] at he1 he3 he4 hex
  have hnc : ncrkS (L.map (R₂botLin D₁ DC)) ≤ finrank K V₂ + (DC.p' - finrank K U₂) := by
    have hc' : ncrkOver K ((fun w : Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K => w.1) ''
        ((L.map (pr2 D₁ DC) : Submodule K _) : Set _)) ≤ finrank K V₂ + (DC.p' - finrank K U₂) := by
      refine Popcount.ncrk_le_of_hasComp _ ⟨U₂, V₂, fun X hX u hu => ?_, by rw [Fintype.card_fin]⟩
      obtain ⟨w, hw, rfl⟩ := hX
      exact hUV w hw u hu
    exact hnQ.trans hc'
  refine ⟨s, r1, z0, rRR, m1, m1one, U₂, V₂, (forall_mem_map _ L _).mp hUV, hVd, by omega, hrz, hnQ.trans hb1,
    by omega, hb2, (exists_mem_map _ L _).mp hc, (forall_mem_map _ L _).mp hd, he1,
    (Nat.add_le_add_right (Nat.add_le_add_right hnQ _) _).trans he3, fun D₂ => ?_, hUV, hh1, hh2, hh3, hh4, hex⟩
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

/-! ### E2 and E3 -/

section E23

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- **E2**: `2N ≤ 3(r − r_R + k_t − s)` for a compression `(U, V)` of `Q(L)` with `dim Q(B) U ≥ s` for some `B`. -/
theorem ineq_E2 (h3d : stmt_dim3_ub) [IsAlgClosed K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hN : r + 1 ≤ ncrkB L) (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) {s : ℕ}
    (hc : ∃ B ∈ L, s ≤ finrank K (U.map B.toBlocks₁₂.mulVecLin)) :
    2 * ((ncrkB L : ℤ) - r) ≤ 3 * ((r : ℤ) - crk (Rsp L) + finrank K (Csp L V) - s) := by
  classical
  have hHI := fun B (hB : B ∈ L) => MLNC.lem_higher_id K r c b L hA hrk B hB
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 1
  have hr := one_le_r L hrk hN
  obtain ⟨D⟩ := Residual.exists_coords (K := K) U V
  let 𝓜 := (Residual.resSpace D L).map (Matrix.reindexLinearEquiv K K finSumFinEquiv finSumFinEquiv).toLinearMap
  have hcar : (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' (Residual.resSpace D L : Set _) := by
    simp only [𝓜, Submodule.map_coe]
    rfl
  obtain ⟨-, hdimM, hcomp, -, hpt, -⟩ := Residual.residual_explicit L hA hr hS hRQ hRPQ hQ D
  have hdim𝓜 : finrank K 𝓜 ≤ 3 := by
    have h2 : finrank K 𝓜 = finrank K (Residual.resSpace D L) := LinearEquiv.finrank_map_eq _ _
    omega
  have hn𝓜 : ncrkB L ≤ r + ncrkS 𝓜 := by
    have hc := Popcount.hasComp_ncrk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K))
    rw [hcar] at hc
    have h := hcomp _ (Residual.hasComp_of_reindex finSumFinEquiv finSumFinEquiv _ hc)
    rw [← hcar] at h
    exact h
  have hsup : crk 𝓜 = sSup ((fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) ''
      (Residual.resSpace D L : Set _)) := by
    show sSup ((fun X : Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K => X.rank) '' (𝓜 : Set _)) = _
    rw [hcar]
    exact Residual.sSup_rank_reindex _ _ _
  -- `[Tom26c, Theorem 1.4(2)]` for `𝓜`
  have hD3 : 2 * ncrkS 𝓜 ≤ 3 * crk 𝓜 := h3d K _ _ 𝓜 hdim𝓜
  -- a common generic point for `𝓜`, `R` and `Q₁₂`
  obtain ⟨B₃, hB₃, hk₃⟩ := hc
  have hk₃' : s ≤ (Q₁₂Lin D B₃).rank := hk₃.trans (finrank_map_U_le D (hQ B₃ hB₃))
  obtain ⟨_, ⟨B₁, hB₁, rfl⟩, hk₁⟩ := Nat.sSup_mem
    (s := (fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) ''
      (Residual.resSpace D L : Set _))
    ⟨0, 0, zero_mem _, Matrix.rank_zero⟩
    ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
  obtain ⟨X₂, hX₂, hk₂⟩ := exists_crk (Rsp L)
  obtain ⟨B₂, hB₂, rfl⟩ := Submodule.mem_map.mp hX₂
  obtain ⟨B, hB, g1, g2, g3⟩ := Residual.exists_generic3 L (Residual.resLin D) (Span1.TR K r c b) (Q₁₂Lin D)
    hB₁ hB₂ hB₃ hk₁.symm.le hk₂.ge hk₃'
  change sSup ((fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) ''
    (Residual.resSpace D L : Set _)) ≤ (Residual.resM D B).rank at g1
  change crk (Rsp L) ≤ B.toBlocks₂₁.rank at g2
  change s ≤ (D.T₁ * B.toBlocks₁₂ * D.G₁).rank at g3
  have hB' := hpt B hB
  have hR1 : (B.toBlocks₂₁ * D.E₁).rank ≤ finrank K (Csp L V) := by
    have h := Submodule.finrank_mono (map_le_Csp (V := V) hB)
    rw [map_eq_range D] at h
    exact h
  omega

/-- `2N ≤ 3(r − r_Q + q − σ)` for the residual of a compression, by `[Tom26c, Theorem 1.4(2)]`. -/
theorem N_crk [IsAlgClosed K] (h3d : stmt_dim3_ub) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hr : 1 ≤ r)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D : Coords r b U V) {m n : ℕ}
    (Rlow : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin m) (Fin n) K)
    (hlow : ∀ B ∈ L, (B.toBlocks₂₁ * D.E₁).rank + (Rlow B).rank ≤ B.toBlocks₂₁.rank) :
    2 * ((ncrkB L : ℤ) - r) ≤ 3 * ((r : ℤ) - maxRk (Qset L) + D.q - maxRk (Rlow '' (L : Set _))) := by
  have hHI := fun B (hB : B ∈ L) => MLNC.lem_higher_id K r c b L hA hrk B hB
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 1
  let 𝓜 := (resSpace D L).map (Matrix.reindexLinearEquiv K K finSumFinEquiv finSumFinEquiv).toLinearMap
  have hcar : (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' (resSpace D L : Set _) := by
    simp only [𝓜, Submodule.map_coe]
    rfl
  have hdimM : finrank K 𝓜 ≤ 3 := by
    have e1 : finrank K 𝓜 = finrank K (resSpace D L) := LinearEquiv.finrank_map_eq _ _
    have e2 := finrank_res D L hA hr
    omega
  have hn : ncrkB L ≤ r + ncrkOver K (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) := by
    have hc := Popcount.hasComp_ncrk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K))
    rw [hcar] at hc
    have h := ncrk_le_of_res D L hS hQ (hasComp_of_reindex finSumFinEquiv finSumFinEquiv _ hc)
    rw [← hcar] at h
    exact h
  have hcrk : maxRk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) =
      maxRk (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) := by
    unfold maxRk
    rw [hcar]
    exact sSup_rank_reindex _ _ _
  have H : 2 * ncrkOver K (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) ≤
      3 * maxRk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) :=
    h3d K (D.p' + c) (finrank K V + D.q) 𝓜 hdimM
  have e3 := crk_res_le D L hS hRQ hRPQ hQ Rlow hlow
  omega

/-- **E3**: `2N ≤ 3(r − r_Q + k_R' − s')` from the residual of `(U_max(V'), V')`. -/
theorem ineq_E3 (h3d : stmt_dim3_ub) [IsAlgClosed K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hr : 1 ≤ r)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V))
    {U₂ : Submodule K (Fin DC.p' → K)} {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' DC.p' U₂ V₂)
    (hQ₂ : ∀ B ∈ L, ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) {s' : ℕ}
    (hc₂ : ∃ B ∈ L, s' ≤ finrank K (U₂.map (R₂botLin D₁ DC B)ᵀ.mulVecLin)) :
    2 * ((ncrkB L : ℤ) - r) ≤ 3 * ((r : ℤ) - crk (Qsp L) + finrank K (S2 L D₁ V₂) - s') := by
  obtain ⟨D'⟩ := exists_coords (K := K) (maxU L (Vbig D₁ V₂)) (Vbig D₁ V₂)
  have hQ' : ∀ B ∈ L, ∀ u ∈ maxU L (Vbig D₁ V₂), B.toBlocks₁₂ *ᵥ u ∈ Vbig D₁ V₂ :=
    fun B hB u hu => mem_maxU.mp hu B hB
  have H := N_crk h3d L hdim hA hrk hr hQ' D' (rlowLin D₁ DC D₂) (hlow_rlow L D₁ DC D₂ hQ₂ D')
  have hS2 : ∀ B ∈ L, ∀ v ∈ V₂, (D₁.T₂ * B.toBlocks₁₂ * D₁.G₂)ᵀ *ᵥ v ∈ S2 L D₁ V₂ :=
    fun B hB v hv => Submodule.subset_span (Set.mem_biUnion hB (Submodule.mem_map_of_mem hv))
  have hq2 := codim_maxU_le L D₁ hQ V₂ (S2 L D₁ V₂) hS2
  have hqD := D'.hq
  have hσ : s' ≤ maxRk (rlowLin D₁ DC D₂ '' (L : Set _)) := by
    obtain ⟨B, hB, h⟩ := hc₂
    refine (h.trans (rank_rlow_ge L D₁ DC D₂ (hQ₂ B hB))).trans (le_csSup ?_ ⟨_, ⟨B, hB, rfl⟩, rfl⟩)
    exact ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
  have hQr : maxRk (Qset L) = crk (Qsp L) := rfl
  omega

end E23

/-! ### Transposition and E1 -/

section Transpose

variable {r c b : ℕ}

theorem tt_mem {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)} (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) :
    Matrix.fromBlocks 1 0 0 0 ∈ L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) := by
  refine Submodule.mem_map.mpr ⟨_, hA, ?_⟩
  show (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)ᵀ = _
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_zero,
    Matrix.transpose_zero]

theorem tt_rank {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)} (hrk : ∀ B ∈ L, B.rank ≤ r) :
    ∀ B ∈ L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)), B.rank ≤ r := by
  intro B hB
  obtain ⟨B', hB', rfl⟩ := Submodule.mem_map.mp hB
  show (B'ᵀ).rank ≤ r
  rw [Matrix.rank_transpose]
  exact hrk B' hB'

theorem ncrkB_le_tt (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    ncrkB L ≤ ncrkB (L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))) := by
  have hle := Span1.ncrk_le_transpose ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _))
  have he : Matrix.transpose '' ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) =
      (fun B : Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin c) K => Matrix.reindex finSumFinEquiv finSumFinEquiv B) ''
        ((L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) : Submodule K _) : Set _) := by
    rw [Submodule.map_coe, Set.image_image, Set.image_image]
    exact Set.image_congr fun B _ => Matrix.transpose_reindex _ _ _
  rw [he] at hle
  exact hle

theorem tt_tt (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    (L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))).map (Span1.TT K (Fin r ⊕ Fin b) (Fin r ⊕ Fin c)) = L := by
  rw [← Submodule.map_comp]
  have e : (Span1.TT K (Fin r ⊕ Fin b) (Fin r ⊕ Fin c)).comp (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)) =
      LinearMap.id := LinearMap.ext fun B => Matrix.transpose_transpose B
  rw [e, Submodule.map_id]

theorem ncrkB_tt (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    ncrkB (L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))) = ncrkB L := by
  refine le_antisymm ?_ (ncrkB_le_tt L)
  have h := ncrkB_le_tt (L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)))
  rwa [tt_tt] at h

/-- Transposition preserves the maximal rank. -/
theorem crk_tt {p q : ℕ} (S : Submodule K (Matrix (Fin p) (Fin q) K)) :
    crk (S.map (Span1.TT K (Fin p) (Fin q))) = crk S := by
  unfold crk
  simp only [Submodule.map_coe, Set.image_image]
  congr 1
  refine Set.image_congr fun B _ => ?_
  show (Bᵀ).rank = B.rank
  exact Matrix.rank_transpose B

theorem crk_Qsp_tt (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    crk (Qsp (L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)))) = crk (Rsp L) := by
  have e : Qsp (L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))) =
      (Rsp L).map (Span1.TT K (Fin c) (Fin r)) := by
    unfold Qsp Rsp
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  rw [e, crk_tt]

theorem crk_Rsp_tt (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    crk (Rsp (L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)))) = crk (Qsp L) := by
  have e : Rsp (L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b))) =
      (Qsp L).map (Span1.TT K (Fin r) (Fin b)) := by
    unfold Qsp Rsp
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  rw [e, crk_tt]

/-- **E1**: `5N ≤ 3r + 3(r_Q − r_R)`. -/
theorem five_N (hst : stmt_stage) (h3d : stmt_dim3_ub) [IsAlgClosed K]
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) :
    5 * ((ncrkB L : ℤ) - r) ≤ 3 * r + 3 * ((crk (Qsp L) : ℤ) - crk (Rsp L)) := by
  obtain ⟨s, r1, z0, rQQ, U, V, hQ, -, -, -, hb1, -, hb3, hc, he1, -, -, -⟩ := stage1 hst L hdim hA hrk hN
  have h := ineq_E2 h3d L hdim hA hrk hN hQ hc
  omega

/-- **E1** for `Lᵀ`: `5N ≤ 3r + 3(r_R − r_Q)`. -/
theorem five_N' (hst : stmt_stage) (h3d : stmt_dim3_ub) [IsAlgClosed K]
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) :
    5 * ((ncrkB L : ℤ) - r) ≤ 3 * r + 3 * ((crk (Rsp L) : ℤ) - crk (Qsp L)) := by
  have h := five_N hst h3d (L.map (Span1.TT K (Fin r ⊕ Fin c) (Fin r ⊕ Fin b)))
    ((Submodule.finrank_map_le _ _).trans hdim) (tt_mem hA) (tt_rank hrk) (by rw [ncrkB_tt]; exact hN)
  rwa [ncrkB_tt, crk_Qsp_tt, crk_Rsp_tt] at h

end Transpose

/-! ### The extended parameters -/

/-- **The extended Krylov parameters** from the explicit stage interface, Proposition 3.1 (`stmt_prop31`),
`[Tom26c, Theorem 1.4(1)]` and `[Tom26c, Theorem 1.4(3)]`. -/
theorem krylov_params_ext_of (hstx : stmt_stage_explicit) (hprop : stmt_prop31) (h2 : H_dim2) (h3 : H_span3) :
    stmt_krylov_params_ext := by
  intro K _ _ r c b L hdim hA hrk N hlt
  have hNdef : N = (ncrkB L : ℤ) - r := rfl
  have hst := stage_of_explicit hstx
  have h3d := dim3_ub_of h2
  have hN : r + 1 ≤ ncrkB L := by omega
  have hr := one_le_r L hrk hN
  -- the first stage
  obtain ⟨s, r1, z0, rQQ, m1, m1one, U, V, hQ, hVd, hUd, -, hb1, hb2, hb3, hc, he1, he2, he3, hg1, hh1, hh2, hh3,
    hh4, hex1⟩ := stage1x hstx L hdim hA hrk hN
  obtain ⟨D₁⟩ := exists_coords (K := K) U V
  obtain ⟨DC⟩ := exists_adaptedC (K := K) (Csp L V)
  -- the second stage
  obtain ⟨s', r1', z0', rRR, m1', m1one', U₂, V₂, hQ₂, hV₂d, hU₂d, -, hb1₂, hb2₂, hb3₂, hc₂, hd₂, he1₂, he3₂, hg2,
    hUV₂, hh1', hh2', hh3', hh4', hex2⟩ := stage2x hstx L hdim hA hrk hN D₁ DC
  obtain ⟨D₂⟩ := exists_coords (K := K) U₂ V₂
  have hS2q : finrank K (S2 L D₁ V₂) ≤ D₁.q := by
    have h := Submodule.finrank_le (S2 L D₁ V₂)
    rwa [Module.finrank_fin_fun] at h
  obtain ⟨hT1, hT2⟩ := tilde_ineqs h3 L hdim hA hrk hr hQ D₁ DC D₂ hQ₂ hVd hc (hg1 D₁) hV₂d hc₂ (hg2 D₂)
  obtain ⟨hB1, hB2⟩ := bounds_ineqs h3 L hdim hA hrk hr hQ D₁ DC D₂ hQ₂ hV₂d hc₂ (hg2 D₂)
  -- E1–E3
  have hE1a := five_N hst h3d L hdim hA hrk hN
  have hE1b := five_N' hst h3d L hdim hA hrk hN
  have hE2 := ineq_E2 h3d L hdim hA hrk hN hQ hc
  have hE3 := ineq_E3 h3d L hdim hA hrk hr hQ D₁ DC D₂ hQ₂ hc₂
  refine ⟨crk (Qsp L), crk (Rsp L), dcol (Qsp L), drow (Rsp L), dcol (Rsp L), rQQ, rRR, s, s', r1, r1',
    finrank K (Csp L V), finrank K (S2 L D₁ V₂), crk (L.map (R₂botLin D₁ DC)), z0, z0', m1, m1one, m1', m1one',
    assemble hb1 hb2 hb3 he1 (ineq_v h3 L hdim hA hrk hN hQ hVd hc) (Ineq.ineq_vi h2 h3 L hdim hA hrk hN)
      (Ineq.ineq_vii h2 h3 L hdim hA hrk hN) (ineq_viii L D₁ DC he2) (ineq_N2 L hA hrk D₁ DC) hb1₂ hb2₂ hb3₂
      he1₂ hB1 he3 he3₂ hT1 hT2 (ineq_si h3 L hdim hA hrk hN D₁ DC he2)
      (sii_ineq h3 hdim hA hrk hN D₁ DC D₂ hQ₂ hU₂d hd₂) hUd D₁.hq hS2q hB2,
    ineq_col L hA hrk, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, fun h => ?_, by omega, by omega, by omega, fun h => ?_, by omega, ?_⟩
  · have := hh3 (by exact_mod_cast h)
    omega
  · have := hh3' (by exact_mod_cast h)
    omega
  intro hz hm hk h1 hz' hm' hk' h1'
  have ex1 := hex1 (by omega) (by omega) (by omega) (by omega)
  have ex2 := hex2 (by omega) (by omega) (by omega) (by omega)
  have hF := hprop K r c b L hdim hA hrk r1 r1' U V D₁ DC U₂ V₂ hQ ex1 hUV₂ ex2 (by omega) (by omega)
  have e1 := hh3 (by omega)
  have e2 := hh3' (by omega)
  change (ncrkB L : ℤ) - r ≤ r - 2 * r1 - 2 * r1' at hF
  omega

end KDV.ParamsExt
