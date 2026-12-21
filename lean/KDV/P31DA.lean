import KDV.SpecP31D
import KDV.P31EB

/-!
# Proposition 3.1, the decomposition for `L` (`prop31_decomp_L_of`)

The explicit-coordinate decomposition `stmt_decomp_gen` is moved into the coordinates of `L` as in
`SyzGen.prop31_ncrk_eq_of`. Write `b₀, b₁, b₂ ∈ L` for lifts of the first-stage elements. By `H_dim2`, every `B ∈ L` is
`t b₀ + x b₁ + y b₂ + s A`. The block `P₂b(B) = F_{r,2}ᵀ T₂ P(B) F_r` satisfies `C° P₂b Q° = 0` identically. The
decomposition then gives `P₂b = D° W₁ + A₁ R°` with constant `W₁` and `A₁`. To pass to `L`:
* `D° = F_{r,2}ᵀ (T₂ Q G₂) W_{r,2}ᵀ S_c` (the transpose of the second-stage identity);
* `R° = S_r W_r R F_r` (the first-stage identity);
* `F_r F_l E₁ = E₁`;
* a `Π` whose rows lie in `V₂ = im F_{r,2}` is `(Π F_{l,2}ᵀ) F_{r,2}ᵀ`;
* the `s A` term contributes `Π T₂ (s I) E₁ = 0`, since `T₂ E₁ = 0`.
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

/-- **Proposition 3.1**, the decomposition `Π T₂ P(B) E₁ = (Π T₂ Q(B) G₂) W₁ + A₁ (R(B) E₁)` for `B ∈ L`, from the
explicit-coordinate decomposition and [Tom26c, Theorem 1.4(1)]. -/
theorem prop31_decomp_L_of (hdec : stmt_decomp_gen) (h2 : H_dim2) : stmt_prop31_decomp_L := by
  intro K _ _ r c b L hdim hA hrk N hN m ε z0 m' ε' z0' U V D₁ DC U₂ V₂ hE1 hE2 p'' Pm hPr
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
  -- `D° = F_{r,2}ᵀ (T₂ Q G₂) W_{r,2}ᵀ S_c`
  have hD : ∀ t x y : K, DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) =
      Fr₂ᵀ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂ * Wr₂ᵀ) * Sc := by
    intro t x y
    have e := congrArg Matrix.transpose (hR2 t x y)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_submatrix,
      Matrix.transpose_fromRows, Matrix.transpose_zero, RcircG_transpose] at e
    have e' : Fr₂ᵀ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂ * Wr₂ᵀ) =
        (Matrix.fromCols (DcircG ε' z0' B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2))
          0).submatrix id eW₂ := by
      rw [← e]
    rw [e', Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero,
      Matrix.submatrix_id_id]
  -- `R° = S_r W_r R F_r`
  have hRc : ∀ t x y : K, RcircG ε z0 B₁ B₂ t x y = Sr * (Wr * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * Fr) := by
    intro t x y
    rw [hR1 t x y, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
      add_zero, Matrix.submatrix_id_id]
  -- the decomposition on `t b₀ + x b₁ + y b₂`
  have hdecB : ∀ t x y : K, Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr =
      Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂ * (Wr₂ᵀ * Sc * W₁) +
        A₁ * Sr * Wr * ((t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * Fr) := by
    intro t x y
    have h := hdec t x y
    have hZ : t • P2bL b₀ + x • P2bL b₁ + y • P2bL b₂ =
        Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      rfl
    rw [hZ] at h
    rw [h, hD t x y, hRc t x y]
    simp only [Matrix.mul_assoc]
  -- `Π = (Π F_{l,2}ᵀ) F_{r,2}ᵀ`
  have hPmM : Pm = Pm * Fl₂ᵀ * Fr₂ᵀ := by
    have h1 : Fr₂ * Fl₂ * Pmᵀ = Pmᵀ := by
      refine Matrix.ext fun i j => ?_
      have hv : Pmᵀ *ᵥ Pi.single j 1 ∈ V₂ := hPr ⟨_, rfl⟩
      rw [← hFrV₂] at hv
      obtain ⟨u, hu⟩ := hv
      have e : Fr₂ *ᵥ (Fl₂ *ᵥ (Pmᵀ *ᵥ Pi.single j 1)) = Pmᵀ *ᵥ Pi.single j 1 := by
        rw [← hu]
        show Fr₂ *ᵥ (Fl₂ *ᵥ (Fr₂ *ᵥ u)) = Fr₂ *ᵥ u
        rw [show Fl₂ *ᵥ (Fr₂ *ᵥ u) = u by rw [Matrix.mulVec_mulVec, hFl₂, Matrix.one_mulVec]]
      have e2 := congrFun e i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e2
      exact e2
    calc Pm = (Pmᵀ)ᵀ := (Matrix.transpose_transpose _).symm
      _ = (Fr₂ * Fl₂ * Pmᵀ)ᵀ := by rw [h1]
      _ = _ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hPmM' : ∀ {n : Type} [Fintype n] (X : Matrix (Fin D₁.p') n K), Pm * (Fl₂ᵀ * (Fr₂ᵀ * X)) = Pm * X := by
    intro n _ X
    rw [← Matrix.mul_assoc Fl₂ᵀ, ← Matrix.mul_assoc Pm, ← Matrix.mul_assoc Pm Fl₂ᵀ, ← hPmM]
  have hFlE' : Fr * (Fl * D₁.E₁) = D₁.E₁ := by rw [← Matrix.mul_assoc, hFlE]
  refine ⟨Wr₂ᵀ * Sc * W₁ * (Fl * D₁.E₁), Pm * Fl₂ᵀ * (A₁ * Sr * Wr), fun B hB => ?_⟩
  obtain ⟨t, x, y, s, rfl⟩ := hpar B hB
  have h11 : (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
      Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₁ =
      (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ + s • (1 : Matrix (Fin r) (Fin r) K) := by
    ext i j
    simp [Matrix.toBlocks₁₁]
  have h12 : (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
      Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₁₂ = (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ := by
    ext i j
    simp [Matrix.toBlocks₁₂]
  have h21 : (t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 :
      Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)).toBlocks₂₁ = (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ := by
    ext i j
    simp [Matrix.toBlocks₂₁]
  rw [h11, h12, h21]
  have hs : Pm * D₁.T₂ * (s • (1 : Matrix (Fin r) (Fin r) K)) * D₁.E₁ = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc, D₁.hT₂E₁, Matrix.mul_zero, smul_zero]
  have hmid : Pm * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * D₁.E₁ =
      Pm * Fl₂ᵀ * (Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr) * (Fl * D₁.E₁) := by
    simp only [Matrix.mul_assoc, hPmM', hFlE']
  rw [Matrix.mul_add, Matrix.add_mul, hs, add_zero, hmid, hdecB t x y]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hPmM', hFlE']

end SyzGen
end KDV
