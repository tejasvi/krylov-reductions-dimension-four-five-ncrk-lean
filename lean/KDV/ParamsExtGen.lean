import KDV.ParamsExt
import KDV.SpecSyzGen

/-!
# The extended Krylov parameters for general blocks (`stmt_krylov_params_ext_gen`)

The two Krylov stages are run exactly as for `stmt_krylov_params_ext` (`KDV.ParamsExt.krylov_params_ext_of`), now
from the explicit stage interface for general blocks `stmt_stage_explicit_gen` (`stage1g`, `stage2g`), which gives
E1–E4 as before and

* E5: if `k_Q = r_{1Q}` and `k_R' = r_{1R}'`, both stages have explicit terminal data with `s = Σ (ε_i + 1) + z₀`,
  and Proposition 3.1 (`stmt_prop31_gen`) gives `N ≤ r − s_Q − s_R'`.
-/

namespace KDV.ParamsExt

open Matrix Module MLNC KDV.Residual KDV.EightFifths KDV.Alpha5 KDV.ResBounds KDV.Stage1 KDV.Params

variable {K : Type} [Field K]

/-- The explicit data of a stage with `s` columns and `r₁` block rows: blocks `L_{ε_i}` with
`s = Σ (ε_i + 1) + z₀` and `r₁ = Σ ε_i`. -/
def StageXData {ρ β γ : ℕ} (W : Submodule K (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K))
    (s r1 z0 : ℕ) (U : Submodule K (Fin β → K)) (V : Submodule K (Fin ρ → K)) : Prop :=
  ∃ (m : ℕ) (ε : Fin m → ℕ), s = Fintype.card (SyzGen.XI ε z0) ∧ r1 = Fintype.card (SyzGen.YI ε) ∧
    SyzGen.StageExplicitGen W ε z0 U V

/-- The stage interface, forgetting the block counts and the explicit data. -/
theorem stage_of_explicit_gen (h : SyzGen.stmt_stage_explicit_gen) : stmt_stage := by
  intro K _ _ ρ β γ W hdim hRQ
  obtain ⟨s, r1, z0, rQQ, m1, m1one, U, V, a1, a2, a3, a4, a5, b1, b2, c1, d1, -, -, -, -, e⟩ :=
    h K ρ β γ W hdim hRQ
  obtain ⟨e1, e2, e3, e4, -⟩ := e
  exact ⟨s, r1, z0, rQQ, U, V, a1, a2, a3, a4, a5, b1, b2, c1, d1, e1, e2, e3, e4⟩

/-! ### The two stages with the block counts -/

/-- **Stage 1** with the block counts and the explicit terminal data (general blocks). -/
theorem stage1g (hstx : SyzGen.stmt_stage_explicit_gen) [IsAlgClosed K] {r c b : ℕ}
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
      (finrank K (Csp L V) = r1 → StageXData (L.map (pr1 K r c b)) s r1 z0 U V) := by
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
  replace hex : finrank K (Csp L V) = r1 → StageXData (L.map (pr1 K r c b)) s r1 z0 U V := hex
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

/-- **Stage 2** with the block counts and the explicit terminal data (general blocks). -/
theorem stage2g (hstx : SyzGen.stmt_stage_explicit_gen) [IsAlgClosed K] {r c b : ℕ}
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
      (finrank K (S2 L D₁ V₂) = r1 → StageXData (L.map (pr2 D₁ DC)) s r1 z0 U₂ V₂) := by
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
  replace hex : finrank K (S2 L D₁ V₂) = r1 → StageXData (L.map (pr2 D₁ DC)) s r1 z0 U₂ V₂ := hex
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

/-- **The extended Krylov parameters** for general blocks, from the explicit stage interface, Proposition 3.1
(`stmt_prop31_gen`), `[Tom26c, Theorem 1.4(1)]` and `[Tom26c, Theorem 1.4(3)]`. -/
theorem krylov_params_ext_gen_of (hstx : SyzGen.stmt_stage_explicit_gen) (hprop : SyzGen.stmt_prop31_gen)
    (h2 : H_dim2) (h3 : H_span3) : SyzGen.stmt_krylov_params_ext_gen := by
  intro K _ _ r c b L hdim hA hrk N hlt
  have hNdef : N = (ncrkB L : ℤ) - r := rfl
  have hst := stage_of_explicit_gen hstx
  have h3d := dim3_ub_of h2
  have hN : r + 1 ≤ ncrkB L := by omega
  have hr := one_le_r L hrk hN
  -- the first stage
  obtain ⟨s, r1, z0, rQQ, m1, m1one, U, V, hQ, hVd, hUd, -, hb1, hb2, hb3, hc, he1, he2, he3, hg1, hh1, hh2, hh3,
    hh4, hex1⟩ := stage1g hstx L hdim hA hrk hN
  obtain ⟨D₁⟩ := exists_coords (K := K) U V
  obtain ⟨DC⟩ := exists_adaptedC (K := K) (Csp L V)
  -- the second stage
  obtain ⟨s', r1', z0', rRR, m1', m1one', U₂, V₂, hQ₂, hV₂d, hU₂d, -, hb1₂, hb2₂, hb3₂, hc₂, hd₂, he1₂, he3₂, hg2,
    hUV₂, hh1', hh2', hh3', hh4', hex2⟩ := stage2g hstx L hdim hA hrk hN D₁ DC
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
  intro hk hk'
  obtain ⟨mQ, εQ, hsQ, -, ex1⟩ := hex1 (by omega)
  obtain ⟨mR, εR, hsR, -, ex2⟩ := hex2 (by omega)
  have hF := hprop K r c b L hdim hA hrk hlt mQ εQ z0 mR εR z0' U V D₁ DC U₂ V₂ hQ ex1 hUV₂ ex2
  change (ncrkB L : ℤ) - r ≤ r - Fintype.card (SyzGen.XI εQ z0) - Fintype.card (SyzGen.XI εR z0') at hF
  omega

end KDV.ParamsExt
