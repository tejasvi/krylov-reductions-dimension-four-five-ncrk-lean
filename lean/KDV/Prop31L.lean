import KDV.Prop31Comp
import KDV.ResTilde

/-!
# Proposition 3.1 on `L` (`stmt_prop31`)

With the explicit data of both stages (`Syz.StageExplicit` for `W₁ = {(Q(B), R(B))}` and
`W₂ = {(R₂bot(B)ᵀ, Q₂₁(B)ᵀ)}`):

* lifts `b_j ∈ L` of the stage-1 basis `w_j`; `L ∩ ker(B ↦ (Q(B), R(B))) = K A` (dimensions), so every `B ∈ L` is
  `t b₀ + x b₁ + y b₂ + s A`; the stage-2 coordinates are `g (t, x, y)` with `g` invertible (`Syz.isUnit_coeff`);
* `P₂b(B) = F_{r,2}ᵀ T₂ P(B) F_r` is linear in `(t, x, y)` (`P₂b(A) = 0`), and `C P₂b Q° = 0` follows from
  `R P Q = 0` (Lemma 3.1(1)) and `T₂_C R E₁ = 0`; with `R° Q° = 0` and `C D = 0` (from `R Q = 0` on both stages),
  the decomposition (`stmt_decomp`) gives `P₂b = D W₁ + A₁ R°`;
* with `Π = F_{r,2}ᵀ` in the reduced residual `Ñ` (`ResTilde.ncrk_le_resT`: `ncrk(L) + 3k' ≤ r + ncrk Ñ(L) + p'`),
  fixed row and column operations bring `Ñ(B)` to `(0  (D | 0); (R°; 0)  0)`, so `ncrk Ñ(L) ≤ k + k'`
  (`Syz.hasComp_offdiag`), and `N ≤ r − 2k − 2k'`.
-/

namespace KDV

open Matrix Module MLNC Syz

/-- **Proposition 3.1** on `L`, from the decomposition `P = D W₁ + A₁ R°`. -/
theorem prop31_of (hdec : stmt_decomp) : stmt_prop31 := by
  intro K _ _ r c b L hdim hA hrk k k' U V D₁ DC U₂ V₂ hQ hE1 _hQ₂ hE2 hk hk'
  obtain ⟨w₀, w₁, w₂, Fx, Fr, P₁, P₂, B₁, B₂, γ', eW, Wr, hw₀, hw₁, hw₂, hli, hsp, hFrV, ⟨Fl, hFl⟩, -, -,
    hWr, hQid, hRid⟩ := hE1
  obtain ⟨v₀, v₁, v₂, Fx₂, Fr₂, P₁', P₂', B₁', B₂', γ₂', eW₂, Wr₂, hv₀, hv₁, hv₂, hli₂, hsp₂, -, ⟨Fl₂, hFl₂⟩, -, -,
    hWr₂, hQid₂, hRid₂⟩ := hE2
  -- Lemma 3.1(1) on `L`
  have hL := fun B (hB : B ∈ L) => MLNC.lem_higher_id K r c b L hA hrk B hB
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hL B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by simpa using (hL B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hL B hB).2 1
  -- `dim V = 3k`, `A ≠ 0`
  have hFrinj : Function.Injective Fr.mulVecLin := fun u u' h => by
    have e := congrArg (Fl *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hFl] using e
  have hVdim : finrank K V = 3 * k := by
    rw [← hFrV, LinearMap.finrank_range_of_inj hFrinj, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring
  have hr1 : 1 ≤ r := by
    have := Submodule.finrank_le V
    rw [Module.finrank_fin_fun] at this
    omega
  have hA0 : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ≠ 0 := by
    intro h
    have := congrFun (congrFun h (Sum.inl ⟨0, hr1⟩)) (Sum.inl ⟨0, hr1⟩)
    simp at this
  -- lifts and the kernel of `pr1` on `L`
  obtain ⟨b₀, hb₀, e₀⟩ := Submodule.mem_map.mp hw₀
  obtain ⟨b₁, hb₁, e₁⟩ := Submodule.mem_map.mp hw₁
  obtain ⟨b₂, hb₂, e₂⟩ := Submodule.mem_map.mp hw₂
  have hpr1A : Params.pr1 K r c b (Matrix.fromBlocks 1 0 0 0) = 0 :=
    Prod.ext (by ext i j; rfl) (by ext i j; rfl)
  have hwW : ∀ i, ![w₀, w₁, w₂] i ∈ L.map (Params.pr1 K r c b) := by
    intro i
    fin_cases i
    · exact hw₀
    · exact hw₁
    · exact hw₂
  have hdimW₁ : finrank K (L.map (Params.pr1 K r c b)) ≤ 3 ∧
      finrank K (L ⊓ LinearMap.ker (Params.pr1 K r c b) : Submodule K _) ≤ 1 := by
    have h3 := three_le_finrank hwW hli
    have hk1 := Residual.finrank_map_add_inf_ker_le (Params.pr1 K r c b) L
    have hAk : 1 ≤ finrank K (L ⊓ LinearMap.ker (Params.pr1 K r c b) : Submodule K _) := by
      rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro hbot
      have hmem : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈
          L ⊓ LinearMap.ker (Params.pr1 K r c b) := ⟨hA, hpr1A⟩
      rw [hbot] at hmem
      exact hA0 ((Submodule.mem_bot K).mp hmem)
    omega
  have hpar : ∀ B ∈ L, ∃ t x y s : K,
      B = t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) := by
    intro B hB
    obtain ⟨t, x, y, he⟩ := hsp _ (Submodule.mem_map_of_mem hB)
    have hmem : B - (t • b₀ + x • b₁ + y • b₂) ∈ L :=
      L.sub_mem hB (L.add_mem (L.add_mem (L.smul_mem t hb₀) (L.smul_mem x hb₁)) (L.smul_mem y hb₂))
    have h0 : Params.pr1 K r c b (B - (t • b₀ + x • b₁ + y • b₂)) = 0 := by
      rw [map_sub, map_add, map_add, map_smul, map_smul, map_smul, e₀, e₁, e₂, he, sub_self]
    obtain ⟨s, hs⟩ := eq_smul_of_finrank_le_one hdimW₁.2 ⟨hA, hpr1A⟩ hA0 ⟨hmem, h0⟩
    exact ⟨t, x, y, s, by rw [← hs]; abel⟩
  -- `T₂ F_r = 0` and `E₁ T₁ F_r = F_r`
  have hT₂Fr : D₁.T₂ * Fr = 0 := by
    refine Matrix.ext fun i j => ?_
    have hv : Fr *ᵥ Pi.single j 1 ∈ V := by
      rw [← hFrV]
      exact ⟨_, rfl⟩
    have e := congrFun (D₁.hV _ hv) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at e
    exact e
  have hE₁Fr : D₁.E₁ * (D₁.T₁ * Fr) = Fr := by
    calc D₁.E₁ * (D₁.T₁ * Fr) = (D₁.E₁ * D₁.T₁ + D₁.E₂ * D₁.T₂) * Fr := by
          rw [Matrix.add_mul, Matrix.mul_assoc D₁.E₂, hT₂Fr, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
      _ = Fr := by rw [D₁.hE, Matrix.one_mul]
  -- `P₂b`
  let P2bL : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K]
      Matrix ((Fin k' ⊕ Fin k') ⊕ Fin k') ((Fin k ⊕ Fin k) ⊕ Fin k) K :=
    { toFun := fun B => Fr₂ᵀ * D₁.T₂ * B.toBlocks₁₁ * Fr
      map_add' := fun A B => by
        show Fr₂ᵀ * D₁.T₂ * (A.toBlocks₁₁ + B.toBlocks₁₁) * Fr = _
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun t A => by
        show Fr₂ᵀ * D₁.T₂ * (t • A.toBlocks₁₁) * Fr = _
        rw [Matrix.mul_smul, Matrix.smul_mul]
        rfl }
  have hP2bA : P2bL (Matrix.fromBlocks 1 0 0 0) = 0 := by
    show Fr₂ᵀ * D₁.T₂ * (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K).toBlocks₁₁ * Fr = 0
    rw [Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_one, Matrix.mul_assoc, hT₂Fr, Matrix.mul_zero]
  -- the stage-2 coordinates
  have hcoef : ∀ j : Fin 3, ∃ tv : Fin 3 → K,
      Params.pr2 D₁ DC (![b₀, b₁, b₂] j) = tv 0 • v₀ + tv 1 • v₁ + tv 2 • v₂ := by
    intro j
    have hb : ![b₀, b₁, b₂] j ∈ L := by
      fin_cases j
      · exact hb₀
      · exact hb₁
      · exact hb₂
    obtain ⟨t, x, y, h⟩ := hsp₂ _ (Submodule.mem_map_of_mem hb)
    exact ⟨![t, x, y], h⟩
  choose cf hcf using hcoef
  let g : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => cf j i
  have hpr2 : ∀ t x y : K, Params.pr2 D₁ DC (t • b₀ + x • b₁ + y • b₂) =
      pc g t x y 0 • v₀ + pc g t x y 1 • v₁ + pc g t x y 2 • v₂ := by
    intro t x y
    have h0 : Params.pr2 D₁ DC b₀ = cf 0 0 • v₀ + cf 0 1 • v₁ + cf 0 2 • v₂ := hcf 0
    have h1 : Params.pr2 D₁ DC b₁ = cf 1 0 • v₀ + cf 1 1 • v₁ + cf 1 2 • v₂ := hcf 1
    have h2 : Params.pr2 D₁ DC b₂ = cf 2 0 • v₀ + cf 2 1 • v₁ + cf 2 2 • v₂ := hcf 2
    rw [map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]
    simp only [pc, g, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    module
  let φ : (Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K) →ₗ[K]
      (Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K) :=
    { toFun := fun w => ((DC.T₂ * w.2 * D₁.E₂)ᵀ, (D₁.T₂ * w.1 * D₁.G₂)ᵀ)
      map_add' := fun w w' => Prod.ext (by simp [Matrix.mul_add, Matrix.add_mul])
        (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun a w => Prod.ext (by simp [Matrix.mul_smul, Matrix.smul_mul])
        (by simp [Matrix.mul_smul, Matrix.smul_mul]) }
  have hφ : ∀ B, φ (Params.pr1 K r c b B) = Params.pr2 D₁ DC B := fun B => rfl
  have hW₂ : L.map (Params.pr2 D₁ DC) = (L.map (Params.pr1 K r c b)).map φ := by
    rw [← Submodule.map_comp]
    congr 1
  have hvW : ∀ i, ![v₀, v₁, v₂] i ∈ (L.map (Params.pr1 K r c b)).map φ := by
    rw [← hW₂]
    intro i
    fin_cases i
    · exact hv₀
    · exact hv₁
    · exact hv₂
  have hwb : ∀ j, ![w₀, w₁, w₂] j = Params.pr1 K r c b (![b₀, b₁, b₂] j) := by
    intro j
    fin_cases j
    · exact e₀.symm
    · exact e₁.symm
    · exact e₂.symm
  have hg : IsUnit g.det := isUnit_coeff φ hwW hli hdimW₁.1 hvW hli₂ g (fun j => by
    rw [hwb, hφ, hcf j, Fin.sum_univ_three]
    rfl)
  -- the hypotheses of the decomposition
  have hBt : ∀ t x y : K, t • b₀ + x • b₁ + y • b₂ ∈ L := fun t x y =>
    L.add_mem (L.add_mem (L.smul_mem t hb₀) (L.smul_mem x hb₁)) (L.smul_mem y hb₂)
  have hpr1 : ∀ t x y : K, Params.pr1 K r c b (t • b₀ + x • b₁ + y • b₂) = t • w₀ + x • w₁ + y • w₂ := by
    intro t x y
    rw [map_add, map_add, map_smul, map_smul, map_smul, e₀, e₁, e₂]
  have hRQc : ∀ t x y : K, Rcirc B₁ B₂ t x y * Qcirc P₁ P₂ t x y = 0 := by
    intro t x y
    refine rq_zero (hQid t x y) (hRid t x y) ?_
    rw [← hpr1]
    exact hRQ _ (hBt t x y)
  have hCD : ∀ t x y : K, Ccirc P₁'ᵀ P₂'ᵀ t x y * Dcirc B₁'ᵀ B₂'ᵀ t x y = 0 := by
    intro t x y
    have hmem : t • v₀ + x • v₁ + y • v₂ ∈ L.map (Params.pr2 D₁ DC) :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ t hv₀) (Submodule.smul_mem _ x hv₁))
        (Submodule.smul_mem _ y hv₂)
    obtain ⟨B, hB, hBe⟩ := Submodule.mem_map.mp hmem
    have h := rq_zero (hQid₂ t x y) (hRid₂ t x y) (by
      rw [← hBe]
      show (D₁.T₂ * B.toBlocks₁₂ * D₁.G₂)ᵀ * (DC.T₂ * B.toBlocks₂₁ * D₁.E₂)ᵀ = 0
      rw [← Matrix.transpose_mul, show DC.T₂ * B.toBlocks₂₁ * D₁.E₂ * (D₁.T₂ * B.toBlocks₁₂ * D₁.G₂) = 0 from
        Stage1.R₂bot_mul_Q₂₁ L hA hrk D₁ DC B hB, Matrix.transpose_zero])
    rw [← Qcirc_transpose, ← Rcirc_transpose, ← Matrix.transpose_mul, h, Matrix.transpose_zero]
  have hE₂T₂ : D₁.E₂ * D₁.T₂ = 1 - D₁.E₁ * D₁.T₁ := by
    rw [← D₁.hE]
    abel
  have hmain : ∀ t x y : K, Ccirc P₁'ᵀ P₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) *
      (t • P2bL b₀ + x • P2bL b₁ + y • P2bL b₂) * Qcirc P₁ P₂ t x y = 0 := by
    intro t x y
    have hZ : t • P2bL b₀ + x • P2bL b₁ + y • P2bL b₂ =
        Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      rfl
    have hQ1 : (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * Fx = Fr * Qcirc P₁ P₂ t x y := by
      have e := hQid t x y
      rw [← hpr1] at e
      exact e
    have hQ2 : (DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂)ᵀ * Fx₂ =
        Fr₂ * Qcirc P₁' P₂' (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) := by
      have e := hQid₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2)
      rw [← hpr2] at e
      exact e
    have hQ2' : Fx₂ᵀ * (DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂) =
        Ccirc P₁'ᵀ P₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * Fr₂ᵀ := by
      have e := congrArg Matrix.transpose hQ2
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, Qcirc_transpose] at e
      exact e
    have hTRE : DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₁ = 0 := by
      refine Matrix.ext fun i j => ?_
      have hv : (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ *ᵥ (D₁.E₁ *ᵥ Pi.single j 1) ∈ Stage1.Csp L V := by
        apply Stage1.map_le_Csp (hBt t x y)
        refine Submodule.mem_map_of_mem ?_
        have hm : D₁.E₁ *ᵥ Pi.single j 1 ∈ LinearMap.range D₁.E₁.mulVecLin := ⟨_, rfl⟩
        rwa [Params.range_E₁ D₁] at hm
      have e := congrFun (DC.hC _ hv) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at e
      exact e
    have hzero : DC.T₂ * ((t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * (D₁.E₁ * D₁.T₁) *
        (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂) = 0 := by
      calc _ = (DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₁) *
            (D₁.T₁ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hTRE, Matrix.zero_mul]
    rw [hZ]
    have step1 : Ccirc P₁'ᵀ P₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) *
        (Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr) * Qcirc P₁ P₂ t x y =
        (Ccirc P₁'ᵀ P₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * Fr₂ᵀ) *
          (D₁.T₂ * ((t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * (Fr * Qcirc P₁ P₂ t x y))) := by
      simp only [Matrix.mul_assoc]
    rw [step1, ← hQ2', ← hQ1]
    have step2 : Fx₂ᵀ * (DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂) *
        (D₁.T₂ * ((t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * ((t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * Fx))) =
        Fx₂ᵀ * (DC.T₂ * ((t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * (D₁.E₂ * D₁.T₂) *
          (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂) * Fx) := by
      simp only [Matrix.mul_assoc]
    rw [step2, hE₂T₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, hRPQ _ (hBt t x y), zero_sub,
      Matrix.mul_neg, hzero, neg_zero, Matrix.zero_mul, Matrix.mul_zero]
  obtain ⟨W₁, A₁, hdec⟩ := hdec K k k' P₁ P₂ B₁ B₂ hRQc g hg P₁'ᵀ P₂'ᵀ B₁'ᵀ B₂'ᵀ hCD (P2bL b₀) (P2bL b₁)
    (P2bL b₂) hmain
  -- the reduced residual with `Π = F_{r,2}ᵀ`
  let e3 : Fin (3 * k') ≃ (Fin k' ⊕ Fin k') ⊕ Fin k' :=
    (finCongr (by ring)).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))
  let Pm : Matrix (Fin (3 * k')) (Fin D₁.p') K := Fr₂ᵀ.submatrix e3 id
  have hPm : ∃ Pm' : Matrix (Fin D₁.p') (Fin (3 * k')) K, Pm * Pm' = 1 := by
    refine ⟨Fl₂ᵀ.submatrix id e3, ?_⟩
    show Fr₂ᵀ.submatrix e3 id * Fl₂ᵀ.submatrix id e3 = 1
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← Matrix.transpose_mul, hFl₂, Matrix.transpose_one,
      Matrix.submatrix_one_equiv]
  have hn := ResTilde.ncrk_le_resT L hS hQ D₁ Pm hPm
  -- the row and column operations
  let Sr : Matrix (Fin k) (Fin c) K := (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) K) 0).submatrix id eW
  let Sc : Matrix (Fin D₁.q) (Fin k') K := (Matrix.fromRows (1 : Matrix (Fin k') (Fin k') K) 0).submatrix eW₂ id
  have hFlE : Fr * Fl * D₁.E₁ = D₁.E₁ := by
    refine Matrix.ext fun i j => ?_
    have hm₀ : D₁.E₁ *ᵥ Pi.single j 1 ∈ LinearMap.range D₁.E₁.mulVecLin := ⟨_, rfl⟩
    rw [Params.range_E₁ D₁] at hm₀
    obtain ⟨u, hu⟩ := (SetLike.ext_iff.mp hFrV _).mpr hm₀
    have e : Fr *ᵥ (Fl *ᵥ (D₁.E₁ *ᵥ Pi.single j 1)) = D₁.E₁ *ᵥ Pi.single j 1 := by
      rw [← hu]
      show Fr *ᵥ (Fl *ᵥ (Fr *ᵥ u)) = Fr *ᵥ u
      rw [show Fl *ᵥ (Fr *ᵥ u) = u by rw [Matrix.mulVec_mulVec, hFl, Matrix.one_mulVec]]
    have e2 := congrFun e i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e2
    exact e2
  have hTF : D₁.T₁ * Fr * (Fl * D₁.E₁) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fr, hFlE, D₁.hT₁E₁]
  have hWr₂t : IsUnit Wr₂ᵀ.det := by rw [Matrix.det_transpose]; exact hWr₂
  have hcomp : ncrkOver K (ResTilde.resTF D₁ Pm L :
      Set (Matrix (Fin (3 * k' + c)) (Fin (finrank K V + D₁.q)) K)) ≤ k + k' := by
    apply Popcount.ncrk_le_of_hasComp
    have hcar : (ResTilde.resTF D₁ Pm L : Set (Matrix (Fin (3 * k' + c)) (Fin (finrank K V + D₁.q)) K)) =
        (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' (ResTilde.resTSpace D₁ Pm L : Set _) := by
      simp only [ResTilde.resTF, Submodule.map_coe]
      rfl
    rw [hcar]
    refine Residual.hasComp_of_reindex finSumFinEquiv.symm finSumFinEquiv.symm _ ?_
    have hrr : ∀ M : Matrix (Fin (3 * k') ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D₁.q) K,
        Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (Matrix.reindex finSumFinEquiv finSumFinEquiv M) =
          M := fun M => by
      ext i j
      simp
    rw [Set.image_image]
    simp only [hrr, Set.image_id']
    refine hasComp_offdiag e3 eW₂ eW
      (Matrix.fromBlocks (1 : Matrix (Fin (3 * k')) (Fin (3 * k')) K) (-(A₁.submatrix e3 id * Sr * Wr)) 0 Wr)
      (Matrix.fromBlocks (D₁.T₁ * Fr) 0 (-(Wr₂ᵀ * (Sc * W₁))) Wr₂ᵀ)
      (Matrix.fromBlocks (1 : Matrix (Fin (3 * k')) (Fin (3 * k')) K) (A₁.submatrix e3 id * Sr) 0 Wr⁻¹)
      (Matrix.fromBlocks (Fl * D₁.E₁) 0 (Sc * W₁ * (Fl * D₁.E₁)) (Wr₂ᵀ)⁻¹) ?_ ?_ ?_
    · rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        Matrix.mul_neg, Matrix.nonsing_inv_mul _ hWr, ← Matrix.mul_assoc, neg_add_cancel, neg_zero, zero_add,
        Matrix.fromBlocks_one]
    · rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hTF,
        Matrix.neg_mul, Matrix.mul_nonsing_inv _ hWr₂t]
      rw [show Wr₂ᵀ * (Sc * W₁) * (Fl * D₁.E₁) = Wr₂ᵀ * (Sc * W₁ * (Fl * D₁.E₁)) by
        simp only [Matrix.mul_assoc], neg_add_cancel, Matrix.fromBlocks_one]
    · rintro _ ⟨B, hB, rfl⟩
      obtain ⟨t, x, y, s, rfl⟩ := hpar B hB
      refine ⟨Dcirc B₁'ᵀ B₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2), Rcirc B₁ B₂ t x y, ?_⟩
      have h12 : (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
          Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₂ = (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ := by
        ext i j
        simp [Matrix.toBlocks₁₂]
      have h21 : (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
          Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₂₁ = (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ := by
        ext i j
        simp [Matrix.toBlocks₂₁]
      have hP2b : Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
          Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₁ * Fr =
          Dcirc B₁'ᵀ B₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * W₁ + A₁ * Rcirc B₁ B₂ t x y := by
        rw [← hdec t x y]
        show P2bL _ = _
        rw [map_add, map_smul, hP2bA, smul_zero, add_zero, map_add, map_add, map_smul, map_smul, map_smul]
      -- the blocks
      have f1 : Pm * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
          Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₁ * D₁.E₁ * (D₁.T₁ * Fr) =
          (Dcirc B₁'ᵀ B₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * W₁ +
            A₁ * Rcirc B₁ B₂ t x y).submatrix e3 id := by
        rw [Matrix.mul_assoc _ D₁.E₁, hE₁Fr, ← hP2b]
        rfl
      have hR1 : Wr * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * Fr =
          (Matrix.fromRows (Rcirc B₁ B₂ t x y) 0).submatrix eW id := by
        have e := hRid t x y
        rw [← hpr1] at e
        calc Wr * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * Fr =
            ((Wr * (Params.pr1 K r c b (t • b₀ + x • b₁ + y • b₂)).2 * Fr).reindex eW
              (Equiv.refl _)).submatrix eW id := by
              ext i j
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
                Equiv.coe_refl, id]
              rfl
          _ = _ := by rw [e]
      have f3 : Wr * ((t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
          Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₂₁ * D₁.E₁) * (D₁.T₁ * Fr) =
          (Matrix.fromRows (Rcirc B₁ B₂ t x y) 0).submatrix eW id := by
        rw [h21, Matrix.mul_assoc Wr, Matrix.mul_assoc _ D₁.E₁, hE₁Fr, ← Matrix.mul_assoc, hR1]
      have hR2 : Wr₂ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂)ᵀ * Fr₂ =
          (Matrix.fromRows (Rcirc B₁' B₂' (pc g t x y 0) (pc g t x y 1) (pc g t x y 2)) 0).submatrix eW₂ id := by
        have e := hRid₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2)
        rw [← hpr2] at e
        calc Wr₂ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂)ᵀ * Fr₂ =
            ((Wr₂ * (Params.pr2 D₁ DC (t • b₀ + x • b₁ + y • b₂)).2 * Fr₂).reindex eW₂
              (Equiv.refl _)).submatrix eW₂ id := by
              ext i j
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
                Equiv.coe_refl, id]
              rfl
          _ = _ := by rw [e]
      have f2 : Pm * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
          Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₂ * D₁.G₂ * Wr₂ᵀ =
          (Matrix.fromCols (Dcirc B₁'ᵀ B₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2)) 0).submatrix e3 eW₂ := by
        have e := congrArg Matrix.transpose hR2
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_submatrix,
          Matrix.transpose_fromRows, Matrix.transpose_zero, Rcirc_transpose] at e
        rw [h12]
        calc Pm * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂ * Wr₂ᵀ =
            (Fr₂ᵀ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂ * Wr₂ᵀ)).submatrix e3 id := by
              simp only [Matrix.mul_assoc]
              rfl
          _ = _ := by
              rw [e]
              rfl
      have f4 : (Matrix.fromCols (Dcirc B₁'ᵀ B₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2))
          (0 : Matrix _ (Fin γ₂') K)).submatrix e3 eW₂ * (Sc * W₁) =
          (Dcirc B₁'ᵀ B₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * W₁).submatrix e3 id := by
        rw [← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
          Matrix.zero_mul, add_zero]
        rfl
      have f5 : A₁.submatrix e3 id * Sr * (Matrix.fromRows (Rcirc B₁ B₂ t x y) (0 : Matrix (Fin γ') _ K)).submatrix
          eW id = (A₁ * Rcirc B₁ B₂ t x y).submatrix e3 id := by
        rw [Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
          Matrix.zero_mul, add_zero, Matrix.submatrix_id_id]
        rfl
      show Matrix.fromBlocks (1 : Matrix (Fin (3 * k')) (Fin (3 * k')) K) (-(A₁.submatrix e3 id * Sr * Wr)) 0 Wr *
        ResTilde.resT D₁ Pm _ * Matrix.fromBlocks (D₁.T₁ * Fr) 0 (-(Wr₂ᵀ * (Sc * W₁))) Wr₂ᵀ = _
      rw [ResTilde.resT_eq D₁ Pm (hS _ hB), Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
        Matrix.mul_neg, neg_zero]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.add_mul, Matrix.neg_mul, f1]
        have g2 : A₁.submatrix e3 id * Sr * Wr * ((t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
            Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₂₁ * D₁.E₁) * (D₁.T₁ * Fr) =
            (A₁ * Rcirc B₁ B₂ t x y).submatrix e3 id := by
          rw [Matrix.mul_assoc (A₁.submatrix e3 id * Sr * Wr), Matrix.mul_assoc (A₁.submatrix e3 id * Sr),
            ← Matrix.mul_assoc Wr, f3, f5]
        have g3 : Pm * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
            Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₂ * D₁.G₂ * (Wr₂ᵀ * (Sc * W₁)) =
            (Dcirc B₁'ᵀ B₂'ᵀ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) * W₁).submatrix e3 id := by
          rw [← Matrix.mul_assoc, f2, f4]
        rw [g2, g3]
        ext i j
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.submatrix_apply, id, Matrix.zero_apply]
        ring
      · exact f2
      · exact f3
      · rfl
  have hp := D₁.hp
  have hn' : ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) + 3 * k' ≤
      r + ncrkOver K (ResTilde.resTF D₁ Pm L : Set (Matrix (Fin (3 * k' + c)) (Fin (finrank K V + D₁.q)) K)) +
        D₁.p' := hn
  omega

end KDV
