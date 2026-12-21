import KDV.P31EA
import KDV.Prop31GenA
import KDV.ClaimBG

/-!
# Proposition 3.1: `ncrk Ñ(L) = r_{1Q} + r_{1R}'` (`stmt_prop31_ncrk_eq`)

With the explicit data of both stages and `r < 2N`, as for `stmt_prop31_gen`:

* the upper bound: with `Π = F_{r,2}ᵀ`, the decomposition `P₂b = D W₁ + A₁ R°` (`stmt_decomp_gen`) and fixed row and
  column operations bring `Ñ(B)` to `(0  (D | 0); (R°; 0)  0)`, so `ncrk Ñ(L) ≤ r_{1Q} + r_{1R}'`
  (`hasComp_offdiag_gen`);
* the lower bound: at the lift `b₀` of the stage-1 point `(1, 0, 0)`,
  `rank Ñ(b₀) ≥ rank (Π T₂ Q G₂)(b₀) + rank (R E₁)(b₀)`; the first block contains `D(g e₀)`, of full column rank
  `r_{1R}'` at the nonzero point `g e₀` (Claim B), and the second contains `R°(1, 0, 0)`, of full row rank `r_{1Q}`;
* a general `Π` whose rows are a basis of `V₂` is `M F_{r,2}ᵀ` with `M` invertible (`exists_mul_of_basis`), which
  does not change `ncrk Ñ(L)` (`ncrk_resTF_mul`).
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

/-- **Proposition 3.1**, `ncrk Ñ(L) = r_{1Q} + r_{1R}'`, from the decomposition `P = D W₁ + A₁ R°` and
`[Tom26c, Theorem 1.4(1)]`. -/
theorem prop31_ncrk_eq_of (hdec : stmt_decomp_gen) (h2 : H_dim2) : stmt_prop31_ncrk_eq := by
  intro K _ _ r c b L hdim hA hrk N hN m ε z0 m' ε' z0' U V D₁ DC U₂ V₂ hQ hE1 _hQ₂ hE2 Pm hPr hPi
  have hNdef : N = (EightFifths.ncrkB L : ℤ) - r := rfl
  obtain ⟨hε, w₀, w₁, w₂, Fx, Fr, P₁, P₂, B₁, B₂, γ', eW, Wr, hw₀, hw₁, hw₂, hsp, hFrV, ⟨Fl, hFl⟩, -, -,
    hWr, hQid, hRid⟩ := hE1
  obtain ⟨hε', v₀, v₁, v₂, Fx₂, Fr₂, P₁', P₂', B₁', B₂', γ₂', eW₂, Wr₂, hv₀, hv₁, hv₂, hsp₂, hFrV₂, ⟨Fl₂, hFl₂⟩,
    -, -, hWr₂, hQid₂, hRid₂⟩ := hE2
  -- Lemma 3.1(1) on `L`
  have hL := fun B (hB : B ∈ L) => MLNC.lem_higher_id K r c b L hA hrk B hB
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hL B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by simpa using (hL B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hL B hB).2 1
  -- `dim V = s + r₁`, `r ≥ 1`, `A ≠ 0`
  have hFrinj : Function.Injective Fr.mulVecLin := fun u u' h => by
    have e := congrArg (Fl *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hFl] using e
  have hVdim : finrank K V = Fintype.card (XI ε z0) + Fintype.card (YI ε) := by
    rw [← hFrV, LinearMap.finrank_range_of_inj hFrinj, Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
  have hN3 : 3 * r < 2 * EightFifths.ncrkB L := by omega
  have hr1 : 1 ≤ r := Stage1.one_le_r L hrk (by omega)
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
  have hdimW₁ : finrank K (L ⊓ LinearMap.ker (Params.pr1 K r c b) : Submodule K _) ≤ 1 := by
    have h3 := three_le_finrank_W₁ h2 L hdim hA hrk hN3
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
    obtain ⟨s, hs⟩ := Syz.eq_smul_of_finrank_le_one hdimW₁ ⟨hA, hpr1A⟩ hA0 ⟨hmem, h0⟩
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
      Matrix (XI ε' z0' ⊕ YI ε') (XI ε z0 ⊕ YI ε) K :=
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
  -- the stage-2 coordinates
  let ω : (Fin 3 → K) →ₗ[K] (Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K) :=
    { toFun := fun a => a 0 • w₀ + a 1 • w₁ + a 2 • w₂
      map_add' := fun a a' => by
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun s a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  let ψ : (Fin 3 → K) →ₗ[K] (Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K) :=
    { toFun := fun a => a 0 • v₀ + a 1 • v₁ + a 2 • v₂
      map_add' := fun a a' => by
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun s a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  have hω : LinearMap.range ω = L.map (Params.pr1 K r c b) := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hw₀) (Submodule.smul_mem _ _ hw₁))
        (Submodule.smul_mem _ _ hw₂)
    · intro w hw
      obtain ⟨t, x, y, he⟩ := hsp w hw
      exact ⟨![t, x, y], he.symm⟩
  have hψ : LinearMap.range ψ = L.map (Params.pr2 D₁ DC) := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv₀) (Submodule.smul_mem _ _ hv₁))
        (Submodule.smul_mem _ _ hv₂)
    · intro w hw
      obtain ⟨t, x, y, he⟩ := hsp₂ w hw
      exact ⟨![t, x, y], he.symm⟩
  obtain ⟨g, hg, hgc⟩ := exists_isUnit_comp (φ ∘ₗ ω) ψ (by rw [LinearMap.range_comp, hω, ← hW₂, hψ])
  have hpr1 : ∀ t x y : K, Params.pr1 K r c b (t • b₀ + x • b₁ + y • b₂) = t • w₀ + x • w₁ + y • w₂ := by
    intro t x y
    rw [map_add, map_add, map_smul, map_smul, map_smul, e₀, e₁, e₂]
  have hpr2 : ∀ t x y : K, Params.pr2 D₁ DC (t • b₀ + x • b₁ + y • b₂) =
      Syz.pc g t x y 0 • v₀ + Syz.pc g t x y 1 • v₁ + Syz.pc g t x y 2 • v₂ := by
    intro t x y
    rw [← hφ, hpr1]
    exact (hgc ![t, x, y]).symm
  -- the hypotheses of the decomposition
  have hBt : ∀ t x y : K, t • b₀ + x • b₁ + y • b₂ ∈ L := fun t x y =>
    L.add_mem (L.add_mem (L.smul_mem t hb₀) (L.smul_mem x hb₁)) (L.smul_mem y hb₂)
  have hRQc : ∀ t x y : K, RcircG ε z0 B₁ B₂ t x y * QcircG ε z0 P₁ P₂ t x y = 0 := by
    intro t x y
    refine rq_zero_gen (hQid t x y) (hRid t x y) ?_
    rw [← hpr1]
    exact hRQ _ (hBt t x y)
  have hCD : ∀ t x y : K, CcircG ε' z0' P₁'ᵀ P₂'ᵀ t x y * DcircG ε' z0' B₁'ᵀ B₂'ᵀ t x y = 0 := by
    intro t x y
    have hmem : t • v₀ + x • v₁ + y • v₂ ∈ L.map (Params.pr2 D₁ DC) :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ t hv₀) (Submodule.smul_mem _ x hv₁))
        (Submodule.smul_mem _ y hv₂)
    obtain ⟨B, hB, hBe⟩ := Submodule.mem_map.mp hmem
    have h := rq_zero_gen (hQid₂ t x y) (hRid₂ t x y) (by
      rw [← hBe]
      show (D₁.T₂ * B.toBlocks₁₂ * D₁.G₂)ᵀ * (DC.T₂ * B.toBlocks₂₁ * D₁.E₂)ᵀ = 0
      rw [← Matrix.transpose_mul, show DC.T₂ * B.toBlocks₂₁ * D₁.E₂ * (D₁.T₂ * B.toBlocks₁₂ * D₁.G₂) = 0 from
        Stage1.R₂bot_mul_Q₂₁ L hA hrk D₁ DC B hB, Matrix.transpose_zero])
    rw [← QcircG_transpose, ← RcircG_transpose, ← Matrix.transpose_mul, h, Matrix.transpose_zero]
  have hE₂T₂ : D₁.E₂ * D₁.T₂ = 1 - D₁.E₁ * D₁.T₁ := by
    rw [← D₁.hE]
    abel
  have hmain : ∀ t x y : K, CcircG ε' z0' P₁'ᵀ P₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) *
      (t • P2bL b₀ + x • P2bL b₁ + y • P2bL b₂) * QcircG ε z0 P₁ P₂ t x y = 0 := by
    intro t x y
    have hZ : t • P2bL b₀ + x • P2bL b₁ + y • P2bL b₂ =
        Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      rfl
    have hQ1 : (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * Fx = Fr * QcircG ε z0 P₁ P₂ t x y := by
      have e := hQid t x y
      rw [← hpr1] at e
      exact e
    have hQ2 : (DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂)ᵀ * Fx₂ =
        Fr₂ * QcircG ε' z0' P₁' P₂' (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) := by
      have e := hQid₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2)
      rw [← hpr2] at e
      exact e
    have hQ2' : Fx₂ᵀ * (DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂) =
        CcircG ε' z0' P₁'ᵀ P₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * Fr₂ᵀ := by
      have e := congrArg Matrix.transpose hQ2
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, QcircG_transpose] at e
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
    have step1 : CcircG ε' z0' P₁'ᵀ P₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) *
        (Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr) * QcircG ε z0 P₁ P₂ t x y =
        (CcircG ε' z0' P₁'ᵀ P₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * Fr₂ᵀ) *
          (D₁.T₂ * ((t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * (Fr * QcircG ε z0 P₁ P₂ t x y))) := by
      simp only [Matrix.mul_assoc]
    rw [step1, ← hQ2', ← hQ1]
    have step2 : Fx₂ᵀ * (DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂) *
        (D₁.T₂ * ((t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * ((t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * Fx))) =
        Fx₂ᵀ * (DC.T₂ * ((t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * (D₁.E₂ * D₁.T₂) *
          (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂) * Fx) := by
      simp only [Matrix.mul_assoc]
    rw [step2, hE₂T₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, hRPQ _ (hBt t x y), zero_sub,
      Matrix.mul_neg, hzero, neg_zero, Matrix.zero_mul, Matrix.mul_zero]
  obtain ⟨W₁, A₁, hdec⟩ := hdec K m ε z0 m' ε' z0' hε hε' P₁ P₂ B₁ B₂ hRQc g hg P₁'ᵀ P₂'ᵀ B₁'ᵀ B₂'ᵀ hCD (P2bL b₀)
    (P2bL b₁) (P2bL b₂) hmain
  -- the reduced residual with `Π = F_{r,2}ᵀ`
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℕ, n = Fintype.card (XI ε' z0' ⊕ YI ε') := ⟨_, rfl⟩
  let e3 : Fin n₂ ≃ XI ε' z0' ⊕ YI ε' := (finCongr hn₂).trans (Fintype.equivFin _).symm
  let P₀ : Matrix (Fin (n₂)) (Fin D₁.p') K := Fr₂ᵀ.submatrix e3 id
  -- the row and column operations
  let Sr : Matrix (YI ε) (Fin c) K := (Matrix.fromCols (1 : Matrix (YI ε) (YI ε) K) 0).submatrix id eW
  let Sc : Matrix (Fin D₁.q) (YI ε') K :=
    (Matrix.fromRows (1 : Matrix (YI ε') (YI ε') K) 0).submatrix eW₂ id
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
  have hR1 : ∀ t x y : K, Wr * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * Fr =
      (Matrix.fromRows (RcircG ε z0 B₁ B₂ t x y) 0).submatrix eW id := by
    intro t x y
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
  have hR2 : ∀ t x y : K, Wr₂ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂)ᵀ * Fr₂ =
      (Matrix.fromRows (RcircG ε' z0' B₁' B₂' (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2))
        0).submatrix eW₂ id := by
    intro t x y
    have e := hRid₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2)
    rw [← hpr2] at e
    calc Wr₂ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂)ᵀ * Fr₂ =
        ((Wr₂ * (Params.pr2 D₁ DC (t • b₀ + x • b₁ + y • b₂)).2 * Fr₂).reindex eW₂
          (Equiv.refl _)).submatrix eW₂ id := by
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
            Equiv.coe_refl, id]
          rfl
      _ = _ := by rw [e]
  have hY : ∀ t x y : K, P₀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂ * Wr₂ᵀ =
      (Matrix.fromCols (DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2))
        0).submatrix e3 eW₂ := by
    intro t x y
    have e := congrArg Matrix.transpose (hR2 t x y)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_submatrix,
      Matrix.transpose_fromRows, Matrix.transpose_zero, RcircG_transpose] at e
    calc P₀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂ * Wr₂ᵀ =
        (Fr₂ᵀ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂ * Wr₂ᵀ)).submatrix e3 id := by
          simp only [Matrix.mul_assoc]
          rfl
      _ = _ := by
          rw [e]
          rfl
  have hcomp : ncrkOver K (ResTilde.resTF D₁ P₀ L :
      Set (Matrix (Fin (n₂ + c)) (Fin (finrank K V + D₁.q)) K)) ≤
      Fintype.card (YI ε) + Fintype.card (YI ε') := by
    apply Popcount.ncrk_le_of_hasComp
    have hcar : (ResTilde.resTF D₁ P₀ L : Set (Matrix (Fin (n₂ + c)) (Fin (finrank K V + D₁.q)) K)) =
        (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' (ResTilde.resTSpace D₁ P₀ L : Set _) := by
      simp only [ResTilde.resTF, Submodule.map_coe]
      rfl
    rw [hcar]
    refine Residual.hasComp_of_reindex finSumFinEquiv.symm finSumFinEquiv.symm _ ?_
    have hrr : ∀ M : Matrix (Fin (n₂) ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D₁.q) K,
        Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (Matrix.reindex finSumFinEquiv finSumFinEquiv M) =
          M := fun M => by
      ext i j
      simp
    rw [Set.image_image]
    simp only [hrr, Set.image_id']
    refine hasComp_offdiag_gen e3 eW₂ eW
      (Matrix.fromBlocks (1 : Matrix (Fin (n₂)) (Fin (n₂)) K) (-(A₁.submatrix e3 id * Sr * Wr)) 0 Wr)
      (Matrix.fromBlocks (D₁.T₁ * Fr) 0 (-(Wr₂ᵀ * (Sc * W₁))) Wr₂ᵀ)
      (Matrix.fromBlocks (1 : Matrix (Fin (n₂)) (Fin (n₂)) K) (A₁.submatrix e3 id * Sr) 0 Wr⁻¹)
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
      refine ⟨DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2),
        RcircG ε z0 B₁ B₂ t x y, ?_⟩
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
          DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * W₁ +
            A₁ * RcircG ε z0 B₁ B₂ t x y := by
        rw [← hdec t x y]
        show P2bL _ = _
        rw [map_add, map_smul, hP2bA, smul_zero, add_zero, map_add, map_add, map_smul, map_smul, map_smul]
      -- the blocks
      have f1 : P₀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
          Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₁ * D₁.E₁ * (D₁.T₁ * Fr) =
          (DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * W₁ +
            A₁ * RcircG ε z0 B₁ B₂ t x y).submatrix e3 id := by
        rw [Matrix.mul_assoc _ D₁.E₁, hE₁Fr, ← hP2b]
        rfl
      have f3 : Wr * ((t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
          Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₂₁ * D₁.E₁) * (D₁.T₁ * Fr) =
          (Matrix.fromRows (RcircG ε z0 B₁ B₂ t x y) 0).submatrix eW id := by
        rw [h21, Matrix.mul_assoc Wr, Matrix.mul_assoc _ D₁.E₁, hE₁Fr, ← Matrix.mul_assoc, hR1 t x y]
      have f2 : P₀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
          Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₂ * D₁.G₂ * Wr₂ᵀ =
          (Matrix.fromCols (DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2))
            0).submatrix e3 eW₂ := by
        rw [h12]
        exact hY t x y
      have f4 : (Matrix.fromCols (DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2))
          (0 : Matrix _ (Fin γ₂') K)).submatrix e3 eW₂ * (Sc * W₁) =
          (DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * W₁).submatrix e3 id := by
        rw [← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
          Matrix.zero_mul, add_zero]
        rfl
      have f5 : A₁.submatrix e3 id * Sr *
          (Matrix.fromRows (RcircG ε z0 B₁ B₂ t x y) (0 : Matrix (Fin γ') _ K)).submatrix
          eW id = (A₁ * RcircG ε z0 B₁ B₂ t x y).submatrix e3 id := by
        rw [Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
          Matrix.zero_mul, add_zero, Matrix.submatrix_id_id]
        rfl
      show Matrix.fromBlocks (1 : Matrix (Fin (n₂)) (Fin (n₂)) K) (-(A₁.submatrix e3 id * Sr * Wr)) 0 Wr *
        ResTilde.resT D₁ P₀ _ * Matrix.fromBlocks (D₁.T₁ * Fr) 0 (-(Wr₂ᵀ * (Sc * W₁))) Wr₂ᵀ = _
      rw [ResTilde.resT_eq D₁ P₀ (hS _ hB), Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
        Matrix.mul_neg, neg_zero]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.add_mul, Matrix.neg_mul, f1]
        have g2 : A₁.submatrix e3 id * Sr * Wr * ((t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
            Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₂₁ * D₁.E₁) * (D₁.T₁ * Fr) =
            (A₁ * RcircG ε z0 B₁ B₂ t x y).submatrix e3 id := by
          rw [Matrix.mul_assoc (A₁.submatrix e3 id * Sr * Wr), Matrix.mul_assoc (A₁.submatrix e3 id * Sr),
            ← Matrix.mul_assoc Wr, f3, f5]
        have g3 : P₀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
            Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₂ * D₁.G₂ * (Wr₂ᵀ * (Sc * W₁)) =
            (DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * W₁).submatrix e3
              id := by
          rw [← Matrix.mul_assoc, f2, f4]
        rw [g2, g3]
        ext i j
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.submatrix_apply, id, Matrix.zero_apply]
        ring
      · exact f2
      · exact f3
      · rfl
  -- the lower bound, at the stage-1 point `(1, 0, 0)`
  have hlow : Fintype.card (YI ε) + Fintype.card (YI ε') ≤ ncrkOver K (ResTilde.resTF D₁ P₀ L :
      Set (Matrix (Fin (n₂ + c)) (Fin (finrank K V + D₁.q)) K)) := by
    have hB₀ := hBt 1 0 0
    have hmem : Matrix.reindex finSumFinEquiv finSumFinEquiv
        (ResTilde.resT D₁ P₀ ((1 : K) • b₀ + (0 : K) • b₁ + (0 : K) • b₂)) ∈
        (ResTilde.resTF D₁ P₀ L : Set (Matrix (Fin (n₂ + c)) (Fin (finrank K V + D₁.q)) K)) :=
      ⟨_, ⟨_, hB₀, rfl⟩, rfl⟩
    refine le_trans ?_ (rank_le_ncrk_of_mem hmem)
    rw [Matrix.reindex_apply, Matrix.rank_submatrix, ResTilde.resT_eq D₁ P₀ (hS _ hB₀), add_comm]
    refine le_trans (Nat.add_le_add ?_ ?_) (rank_offdiag_ge _ _ _)
    · -- `D` at the nonzero point `g (1, 0, 0)` has full column rank `r_{1R}'` (Claim B)
      have hnz : Syz.pc g 1 0 0 0 ≠ 0 ∨ Syz.pc g 1 0 0 1 ≠ 0 ∨ Syz.pc g 1 0 0 2 ≠ 0 := by
        by_contra hcon
        simp only [not_or, not_not] at hcon
        have hz : g *ᵥ ![1, 0, 0] = g *ᵥ 0 := by
          rw [Matrix.mulVec_zero]
          funext i
          fin_cases i
          exacts [hcon.1, hcon.2.1, hcon.2.2]
        have h0 := congrFun (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det g).mpr hg) hz) 0
        simp at h0
      obtain ⟨D', hD'⟩ : ∃ D' : Matrix (XI ε' z0' ⊕ YI ε') (YI ε') K,
          D' = DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g 1 0 0 0) (Syz.pc g 1 0 0 1) (Syz.pc g 1 0 0 2) := ⟨_, rfl⟩
      have hinj : Function.Injective D'.mulVecLin := by
        rw [hD']
        exact ClaimBG.claimB_gen K m' ε' z0' hε' B₁'ᵀ B₂'ᵀ _ _ _ hnz
      have hrD : D'.rank = Fintype.card (YI ε') := by
        show finrank K (LinearMap.range D'.mulVecLin) = _
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
      have e1 : D'.submatrix e3 id = P₀ * D₁.T₂ * ((1 : K) • b₀ + (0 : K) • b₁ + (0 : K) • b₂).toBlocks₁₂ *
          D₁.G₂ * (Wr₂ᵀ * Sc) := by
        rw [hD', ← Matrix.mul_assoc, hY 1 0 0, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows,
          Matrix.mul_one, Matrix.zero_mul, add_zero]
      have hsub : (D'.submatrix e3 id).rank = D'.rank := Matrix.rank_submatrix D' e3 (Equiv.refl _)
      rw [← hrD, ← hsub, e1]
      exact Matrix.rank_mul_le_left _ _
    · -- `R°(1, 0, 0)` has full row rank `r_{1Q}` (Claim B for `R°ᵀ`)
      have hinj : Function.Injective (RcircG ε z0 B₁ B₂ 1 0 0)ᵀ.mulVecLin := by
        rw [RcircG_transpose]
        exact ClaimBG.claimB_gen K m ε z0 hε B₁ᵀ B₂ᵀ 1 0 0 (Or.inl one_ne_zero)
      have hrR : (RcircG ε z0 B₁ B₂ 1 0 0).rank = Fintype.card (YI ε) := by
        rw [← Matrix.rank_transpose]
        show finrank K (LinearMap.range (RcircG ε z0 B₁ B₂ 1 0 0)ᵀ.mulVecLin) = _
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
      have e2 : Sr * (Wr * (((1 : K) • b₀ + (0 : K) • b₁ + (0 : K) • b₂).toBlocks₂₁ * D₁.E₁) * (D₁.T₁ * Fr)) =
          RcircG ε z0 B₁ B₂ 1 0 0 := by
        rw [Matrix.mul_assoc Wr, Matrix.mul_assoc _ D₁.E₁, hE₁Fr, ← Matrix.mul_assoc Wr, hR1 1 0 0,
          Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
          Matrix.submatrix_id_id]
      rw [← hrR, ← e2]
      exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  -- from `Π = F_{r,2}ᵀ` to a general basis `Π` of `V₂`
  subst hn₂
  obtain ⟨M, hM, rfl⟩ := exists_mul_of_basis Fr₂ Fl₂ hFl₂ hFrV₂ Pm hPr hPi e3
  rw [ncrk_resTF_mul D₁ _ M hM L]
  exact le_antisymm hcomp hlow

end SyzGen
end KDV
