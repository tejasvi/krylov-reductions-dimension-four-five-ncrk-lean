import KDV.R9Frame5
import KDV.SyzKernel
import KDV.ClaimA
import KDV.ClaimB

/-!
# The frame at `r = 9` (`stmt_r9_frame`)

From the explicit data (`k = r₁ = 1`) of both stages, as in the proof of Proposition 3.1 (`prop31_of`): Lemma 3.1(1),
lifts `b_j` of the stage-1 basis (`L = K A ⊕ span b_j`), the stage-2 coordinates `g`, `R° Q° = 0`, `C D = 0` and the
decomposition `F_{r,2}ᵀ T₂ P F_r = D W₁ + A₁ R°` (`Syz.decomp_of`). In addition, with
`N = ncrk(L) − 9 ≥ 5`:

* `dim C = 1` (`Wr R F_r` lives on one row; `R(b₀) F_r e = 1`) and `codim U = 2` (`ncrk Q(L) ≥ N`, `Q(L)` has the
  compression `(U, V)` of size `3 + codim U`);
* `codim U₂ = 1` and `r_top ≠ 0`: otherwise every row of `R₂bot` lies in `V₂` (`dim 3`), and
  `N ≤ dim C + ncrk R₂bot ≤ 4`;
* `v₅ ≠ 0`: otherwise `Q(L)` has the compression `(U ⊕ K col5, V)` of size `4`;

and `frame_of_data` gives the frame.
-/

namespace KDV
namespace R9

open Matrix Module MLNC Syz

/-- `X = F (F_l X)` when every column of `X` lies in `im F`. -/
theorem eq_F_Fl_mul {K : Type} [Field K] {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix (Fin n) ι K)
    (Fl : Matrix ι (Fin n) K) (hFl : Fl * F = 1) (X : Matrix (Fin n) (Fin m) K)
    (h : ∀ k, X *ᵥ Pi.single k 1 ∈ LinearMap.range F.mulVecLin) : X = F * (Fl * X) := by
  refine Matrix.ext fun i k => ?_
  obtain ⟨α, hα⟩ := h k
  have e1 : X *ᵥ Pi.single k 1 = F *ᵥ α := hα.symm
  have e2 : (F * (Fl * X)) *ᵥ Pi.single k 1 = F *ᵥ α := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1,
      show Fl *ᵥ (F *ᵥ α) = α by rw [Matrix.mulVec_mulVec, hFl, Matrix.one_mulVec]]
  have e3 := congrFun (e1.trans e2.symm) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e3
  exact e3

/-- The selector column of the index `i₀`. -/
def sel {K : Type} [Field K] {ι : Type} [DecidableEq ι] (i₀ : ι) : Matrix ι (Fin 1) K :=
  Matrix.of fun i _ => if i = i₀ then 1 else 0

theorem sel_mul_eq {K : Type} [Field K] {ι n : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (M : Matrix ι n K) :
    (sel i₀ : Matrix ι (Fin 1) K)ᵀ * M = M.submatrix (fun _ : Fin 1 => i₀) id := by
  ext a j
  simp [sel, Matrix.mul_apply]

theorem sel_mul_col {K : Type} [Field K] {ι m : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (M : Matrix m ι K) :
    M * sel i₀ = M.submatrix id (fun _ : Fin 1 => i₀) := by
  ext a j
  simp [sel, Matrix.mul_apply]

theorem sel_t_sel {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (i₁ i₂ : ι) :
    (sel i₁ : Matrix ι (Fin 1) K)ᵀ * (sel i₂ : Matrix ι (Fin 1) K) =
      (if i₁ = i₂ then 1 else 0 : Matrix (Fin 1) (Fin 1) K) := by
  rw [sel_mul_eq]
  ext a a'
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero a']
  by_cases h : i₁ = i₂ <;> simp [sel, h]

/-- **The frame exists** (`stmt_r9_frame`). -/
theorem r9_frame : stmt_r9_frame := by
  intro K _ _ c b L hdim hA hrk h14 U V D₁ DC U₂ V₂ hQ hE1 hQ₂ hE2 hUc hU₂c
  have hdecS := Syz.decomp_of ClaimA.claimA (Syz.kernel_of ClaimA.claimA ClaimB.claimB)
  obtain ⟨w₀, w₁, w₂, Fx, Fr, P₁, P₂, B₁, B₂, γ', eW, Wr, hw₀, hw₁, hw₂, hli, hsp, hFrV, ⟨Fl, hFl⟩, hFxU, -,
    hWr, hQid, hRid⟩ := hE1
  obtain ⟨v₀, v₁, v₂, Fx₂, Fr₂, P₁', P₂', B₁', B₂', γ₂', eW₂, Wr₂, hv₀, hv₁, hv₂, hli₂, hsp₂, hFrV₂, ⟨Fl₂, hFl₂⟩, -, -,
    hWr₂, hQid₂, hRid₂⟩ := hE2
  -- Lemma 3.1(1) on `L`
  have hL := fun B (hB : B ∈ L) => MLNC.lem_higher_id K 9 c b L hA hrk B hB
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hL B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by simpa using (hL B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hL B hB).2 1
  -- `dim V = 3k`, `A ≠ 0`
  have hFrinj : Function.Injective Fr.mulVecLin := fun u u' h => by
    have e := congrArg (Fl *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hFl] using e
  have hVdim : finrank K V = 3 := by
    rw [← hFrV, LinearMap.finrank_range_of_inj hFrinj, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_sum, Fintype.card_fin]
  have hr1 : 1 ≤ 9 := by norm_num
  have hA0 : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K) ≠ 0 := by
    intro h
    have := congrFun (congrFun h (Sum.inl ⟨0, hr1⟩)) (Sum.inl ⟨0, hr1⟩)
    simp at this
  -- lifts and the kernel of `pr1` on `L`
  obtain ⟨b₀, hb₀, e₀⟩ := Submodule.mem_map.mp hw₀
  obtain ⟨b₁, hb₁, e₁⟩ := Submodule.mem_map.mp hw₁
  obtain ⟨b₂, hb₂, e₂⟩ := Submodule.mem_map.mp hw₂
  have hpr1A : Params.pr1 K 9 c b (Matrix.fromBlocks 1 0 0 0) = 0 :=
    Prod.ext (by ext i j; rfl) (by ext i j; rfl)
  have hwW : ∀ i, ![w₀, w₁, w₂] i ∈ L.map (Params.pr1 K 9 c b) := by
    intro i
    fin_cases i
    · exact hw₀
    · exact hw₁
    · exact hw₂
  have hdimW₁ : finrank K (L.map (Params.pr1 K 9 c b)) ≤ 3 ∧
      finrank K (L ⊓ LinearMap.ker (Params.pr1 K 9 c b) : Submodule K _) ≤ 1 := by
    have h3 := three_le_finrank hwW hli
    have hk1 := Residual.finrank_map_add_inf_ker_le (Params.pr1 K 9 c b) L
    have hAk : 1 ≤ finrank K (L ⊓ LinearMap.ker (Params.pr1 K 9 c b) : Submodule K _) := by
      rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro hbot
      have hmem : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K) ∈
          L ⊓ LinearMap.ker (Params.pr1 K 9 c b) := ⟨hA, hpr1A⟩
      rw [hbot] at hmem
      exact hA0 ((Submodule.mem_bot K).mp hmem)
    omega
  have hpar : ∀ B ∈ L, ∃ t x y s : K,
      B = t • b₀ + x • b₁ + y • b₂ + s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K) := by
    intro B hB
    obtain ⟨t, x, y, he⟩ := hsp _ (Submodule.mem_map_of_mem hB)
    have hmem : B - (t • b₀ + x • b₁ + y • b₂) ∈ L :=
      L.sub_mem hB (L.add_mem (L.add_mem (L.smul_mem t hb₀) (L.smul_mem x hb₁)) (L.smul_mem y hb₂))
    have h0 : Params.pr1 K 9 c b (B - (t • b₀ + x • b₁ + y • b₂)) = 0 := by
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
  let P2bL : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K →ₗ[K]
      Matrix S3 S3 K :=
    { toFun := fun B => Fr₂ᵀ * D₁.T₂ * B.toBlocks₁₁ * Fr
      map_add' := fun A B => by
        show Fr₂ᵀ * D₁.T₂ * (A.toBlocks₁₁ + B.toBlocks₁₁) * Fr = _
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun t A => by
        show Fr₂ᵀ * D₁.T₂ * (t • A.toBlocks₁₁) * Fr = _
        rw [Matrix.mul_smul, Matrix.smul_mul]
        rfl }
  have hP2bA : P2bL (Matrix.fromBlocks 1 0 0 0) = 0 := by
    show Fr₂ᵀ * D₁.T₂ * (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K).toBlocks₁₁ * Fr = 0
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
  let φ : (Matrix (Fin 9) (Fin b) K × Matrix (Fin c) (Fin 9) K) →ₗ[K]
      (Matrix (Fin D₁.p') (Fin DC.p') K × Matrix (Fin D₁.q) (Fin D₁.p') K) :=
    { toFun := fun w => ((DC.T₂ * w.2 * D₁.E₂)ᵀ, (D₁.T₂ * w.1 * D₁.G₂)ᵀ)
      map_add' := fun w w' => Prod.ext (by simp [Matrix.mul_add, Matrix.add_mul])
        (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun a w => Prod.ext (by simp [Matrix.mul_smul, Matrix.smul_mul])
        (by simp [Matrix.mul_smul, Matrix.smul_mul]) }
  have hφ : ∀ B, φ (Params.pr1 K 9 c b B) = Params.pr2 D₁ DC B := fun B => rfl
  have hW₂ : L.map (Params.pr2 D₁ DC) = (L.map (Params.pr1 K 9 c b)).map φ := by
    rw [← Submodule.map_comp]
    congr 1
  have hvW : ∀ i, ![v₀, v₁, v₂] i ∈ (L.map (Params.pr1 K 9 c b)).map φ := by
    rw [← hW₂]
    intro i
    fin_cases i
    · exact hv₀
    · exact hv₁
    · exact hv₂
  have hwb : ∀ j, ![w₀, w₁, w₂] j = Params.pr1 K 9 c b (![b₀, b₁, b₂] j) := by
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
  have hpr1 : ∀ t x y : K, Params.pr1 K 9 c b (t • b₀ + x • b₁ + y • b₂) = t • w₀ + x • w₁ + y • w₂ := by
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
  obtain ⟨W₁, A₁, hdec⟩ := hdecS K 1 1 P₁ P₂ B₁ B₂ hRQc g hg P₁'ᵀ P₂'ᵀ B₁'ᵀ B₂'ᵀ hCD (P2bL b₀) (P2bL b₁)
    (P2bL b₂) hmain
  -- `F_r F_l E₁ = E₁`, the dual bases of `S₂`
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
  have hp6 : D₁.p' = 6 := by have := D₁.hp; omega
  obtain ⟨Z, N2, N3, hZN2, hZN3, hFN2, hFN3, hN⟩ := FrameC.exists_B23 Fr₂ Fl₂ hFl₂ hp6
  have hX : Fr * (Fl * D₁.E₁ * D₁.T₁) + (D₁.E₂ * N2 * (Z * D₁.T₂) + D₁.E₂ * N3 * (Fr₂ᵀ * D₁.T₂)) = 1 := by
    calc Fr * (Fl * D₁.E₁ * D₁.T₁) + (D₁.E₂ * N2 * (Z * D₁.T₂) + D₁.E₂ * N3 * (Fr₂ᵀ * D₁.T₂)) =
        Fr * Fl * D₁.E₁ * D₁.T₁ + D₁.E₂ * (N2 * Z + N3 * Fr₂ᵀ) * D₁.T₂ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hFlE, hN, Matrix.mul_one, D₁.hE]
  -- the bounds on `N`
  have hNQ : EightFifths.ncrkB L ≤ 9 + ncrkOver K ((fun B : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K =>
      B.toBlocks₁₂) '' (L : Set _)) :=
    (MLNC.lem_higher_id_2 K 9 c b L hA hrk).2.trans (Nat.add_le_add_left (min_le_left _ _) _)
  have hN2 := Stage1.ineq_N2 L hA hrk D₁ DC
  -- `dim C = 1`
  have hRC : ∀ B ∈ L, DC.T₂ * B.toBlocks₂₁ * Fr = 0 := fun B hB => FrameC.T₂C_R_Fr DC Fr hFrV hB
  have hRrow : ∀ t x y : K, ∀ i j, (Wr * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * Fr) i j =
      (Matrix.fromRows (Syz.Rcirc B₁ B₂ t x y) (0 : Matrix (Fin γ') S3 K)) (eW i) j := by
    intro t x y i j
    have e := congrFun (congrFun (hRid t x y) (eW i)) j
    rw [← hpr1, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at e
    exact e
  have hWsupp : ∀ B ∈ L, ∀ k : Fin γ', ∀ j, (Wr * B.toBlocks₂₁ * Fr) (eW.symm (Sum.inr k)) j = 0 := by
    intro B hB k j
    obtain ⟨t, x, y, s, rfl⟩ := hpar B hB
    rw [FrameC.tb21, hRrow, Equiv.apply_symm_apply]
    rfl
  have hb0 : (1 : K) • b₀ + (0 : K) • b₁ + (0 : K) • b₂ = b₀ := by simp
  have hR1 : (Wr * b₀.toBlocks₂₁ * Fr) (eW.symm (Sum.inl 0)) (Sum.inr 0) = 1 := by
    have e := hRrow 1 0 0 (eW.symm (Sum.inl 0)) (Sum.inr 0)
    rw [hb0, Equiv.apply_symm_apply] at e
    rw [e]
    simp [Syz.Rcirc]
  have hC1 : finrank K (Stage1.Csp L V) = 1 := by
    refine le_antisymm (FrameC.finrank_Csp_le_one Fr hFrV Wr hWr eW hWsupp) ?_
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    have hv : b₀.toBlocks₂₁ *ᵥ (Fr *ᵥ Pi.single (Sum.inr 0) 1) ∈ Stage1.Csp L V := by
      apply Stage1.map_le_Csp hb₀
      refine Submodule.mem_map_of_mem ?_
      rw [← hFrV]
      exact ⟨_, rfl⟩
    rw [hbot, Submodule.mem_bot] at hv
    have e : Wr *ᵥ (b₀.toBlocks₂₁ *ᵥ (Fr *ᵥ Pi.single (Sum.inr 0) 1)) = 0 := by rw [hv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at e
    have e2 := congrFun e (eW.symm (Sum.inl 0))
    rw [Matrix.col_apply, hR1] at e2
    exact one_ne_zero e2
  -- `codim U = 2`
  have hq2 : D₁.q = 2 := by
    have hq := D₁.hq
    refine le_antisymm (by omega) ?_
    by_contra hlt
    have hcomp : ncrkOver K ((fun B : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)) ≤
        finrank K V + (b - finrank K U) := by
      refine Popcount.ncrk_le_of_hasComp _ ⟨U, V, ?_, by rw [Fintype.card_fin]⟩
      rintro _ ⟨B, hB, rfl⟩ u hu
      exact hQ B hB u hu
    omega
  have hγ₂ : γ₂' = 1 := by
    have := Fintype.card_congr eW₂
    simp only [Fintype.card_fin, Fintype.card_sum] at this
    omega
  -- the selectors of `col4`, `col5`
  have hi5 : 0 < γ₂' := by omega
  set i4 : Fin D₁.q := eW₂.symm (Sum.inl 0) with hi4def
  set i5 : Fin D₁.q := eW₂.symm (Sum.inr ⟨0, hi5⟩) with hi5def
  have h45 : i4 ≠ i5 := fun h => Sum.inl_ne_inr (eW₂.symm.injective h)
  set s4 : Matrix (Fin D₁.q) (Fin 1) K := sel i4 with hs4
  set s5 : Matrix (Fin D₁.q) (Fin 1) K := sel i5 with hs5
  have hRrow₂ : ∀ t x y : K, ∀ i j,
      (Wr₂ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂)ᵀ * Fr₂) i j =
        (Matrix.fromRows (Syz.Rcirc B₁' B₂' (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2))
          (0 : Matrix (Fin γ₂') S3 K)) (eW₂ i) j := by
    intro t x y i j
    have e := congrFun (congrFun (hRid₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2)) (eW₂ i)) j
    rw [← hpr2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at e
    exact e
  have hqsel : ∀ (t x y : K) (s : Matrix (Fin D₁.q) (Fin 1) K),
      Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s) =
        (sᵀ * (Wr₂ * (D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * D₁.G₂)ᵀ * Fr₂))ᵀ := by
    intro t x y s
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hq4 : ∀ t x y : K, Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s4) =
      Syz.Dcirc B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) := by
    intro t x y
    rw [hqsel, hs4, sel_mul_eq, ← Syz.Rcirc_transpose]
    congr 1
    ext a j
    rw [Matrix.submatrix_apply, hRrow₂, hi4def, Equiv.apply_symm_apply, Fin.fin_one_eq_zero a]
    rfl
  have hq5 : ∀ t x y : K, Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5) = 0 := by
    intro t x y
    rw [hqsel, hs5, sel_mul_eq, ← Matrix.transpose_zero]
    congr 1
    ext a j
    rw [Matrix.submatrix_apply, hRrow₂, hi5def, Equiv.apply_symm_apply]
    rfl
  -- the stage identities in the frame coordinates
  have hQidf : ∀ t x y : K, (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * Fx = Fr * Syz.Qcirc P₁ P₂ t x y := by
    intro t x y
    have e := hQid t x y
    rw [← hpr1] at e
    exact e
  have hQid₂f : ∀ t x y : K, Fx₂ᵀ * DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂ =
      Syz.Ccirc P₁'ᵀ P₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * Fr₂ᵀ := by
    intro t x y
    have e : (DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂)ᵀ * Fx₂ =
        Fr₂ * Syz.Qcirc P₁' P₂' (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) := by
      have e0 := hQid₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2)
      rw [← hpr2] at e0
      exact e0
    have e2 := congrArg Matrix.transpose e
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, Syz.Qcirc_transpose] at e2
    rw [← e2]
    simp only [Matrix.mul_assoc]
  have hQU : ∀ B ∈ L, D₁.T₂ * B.toBlocks₁₂ * D₁.G₁ = 0 := by
    intro B hB
    refine Matrix.ext fun i k => ?_
    have hv : B.toBlocks₁₂ *ᵥ (D₁.G₁ *ᵥ Pi.single k 1) ∈ V := hQ B hB _ (D₁.hU _)
    have e := congrFun (D₁.hV _ hv) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at e
    exact e
  have hdecf : ∀ t x y : K, Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr =
      Syz.Dcirc B₁'ᵀ B₂'ᵀ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * W₁ +
        A₁ * Syz.Rcirc B₁ B₂ t x y := by
    intro t x y
    rw [← hdec t x y, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    rfl
  -- the row `R1` and the vector `e ∈ C`
  let ω : Matrix (Fin 1) (Fin c) K := Matrix.of fun _ j => Wr (eW.symm (Sum.inl 0)) j
  have hω : ∀ t x y : K, ω * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * Fr = Syz.Rcirc B₁ B₂ t x y := by
    intro t x y
    ext a j
    have e := hRrow t x y (eW.symm (Sum.inl 0)) j
    rw [Equiv.apply_symm_apply] at e
    rw [Fin.fin_one_eq_zero a]
    exact e
  set ev : Matrix (Fin c) (Fin 1) K := b₀.toBlocks₂₁ * Fr * sel (Sum.inr 0 : S3) with hev
  have hωe : ω * ev = 1 := by
    rw [hev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sel_mul_col]
    ext a a'
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero a', Matrix.one_apply_eq]
    exact hR1
  have hTe : DC.T₂ * ev = 0 := by
    rw [hev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRC b₀ hb₀, Matrix.zero_mul]
  -- the coordinates of `U₂`
  obtain ⟨D₂⟩ := Residual.exists_coords (K := K) U₂ V₂
  have hR2 : ¬ ∀ B ∈ L, ∀ u : Fin DC.p' → K, (DC.T₂ * B.toBlocks₂₁ * D₁.E₂)ᵀ *ᵥ u ∈ V₂ := by
    intro hall
    have hc := FrameC.hasComp_rows_in ((L.map (Stage1.R₂botLin D₁ DC) : Submodule K _) :
      Set (Matrix (Fin DC.p') (Fin D₁.p') K)) Fr₂ Fl₂ hFl₂ (fun M hM u => by
        obtain ⟨B, hB, rfl⟩ := hM
        rw [hFrV₂]
        exact hall B hB u)
    have h3 : Alpha5.ncrkS (L.map (Stage1.R₂botLin D₁ DC)) ≤ 3 :=
      (Popcount.ncrk_le_of_hasComp _ hc).trans (le_of_eq (by simp))
    have := hN2
    rw [hC1] at this
    omega
  have hq₂ : D₂.q = 1 := by
    have hq := D₂.hq
    refine le_antisymm (by omega) ?_
    by_contra h0
    have hU2top : U₂ = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    exact hR2 fun B hB u => hQ₂ _ (Submodule.mem_map_of_mem hB) u (by rw [hU2top]; trivial)
  let eq₂ : Fin 1 ≃ Fin D₂.q := finCongr hq₂.symm
  set G₂' : Matrix (Fin DC.p') (Fin 1) K := D₂.G₂.submatrix id eq₂ with hG₂'
  set H₂' : Matrix (Fin 1) (Fin DC.p') K := D₂.H₂.submatrix eq₂ id with hH₂'
  have h22' : H₂' * G₂' = 1 := by
    rw [hH₂', hG₂', ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, D₂.hH₂G₂, Matrix.submatrix_one_equiv]
  have h12' : D₂.H₁ * G₂' = 0 := by
    have e : D₂.H₁ * G₂' = (D₂.H₁ * D₂.G₂).submatrix id eq₂ := Matrix.ext fun _ _ => rfl
    rw [e, D₂.hH₁G₂]
    rfl
  have h21' : H₂' * D₂.G₁ = 0 := by
    have e : H₂' * D₂.G₁ = (D₂.H₂ * D₂.G₁).submatrix eq₂ id := Matrix.ext fun _ _ => rfl
    rw [e, D₂.hH₂G₁]
    rfl
  have hGG : D₂.G₁ * D₂.H₁ + G₂' * H₂' = 1 := by
    rw [hG₂', hH₂', Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, D₂.hG]
  have hU₂f : ∀ B ∈ L, ∃ M : Matrix S3 (Fin (finrank K U₂)) K,
      (DC.T₂ * B.toBlocks₂₁ * D₁.E₂)ᵀ * D₂.G₁ = Fr₂ * M := fun B hB =>
    ⟨Fl₂ * ((DC.T₂ * B.toBlocks₂₁ * D₁.E₂)ᵀ * D₂.G₁), eq_F_Fl_mul Fr₂ Fl₂ hFl₂ _ fun k => by
      rw [← Matrix.mulVec_mulVec, hFrV₂]
      exact hQ₂ _ (Submodule.mem_map_of_mem hB) _ (D₂.hU _)⟩
  have hc : c = finrank K U₂ + 2 := by
    have h1 := DC.hp
    have h2 := D₂.hq
    rw [hC1, Fintype.card_fin] at h1
    omega
  -- `r_top ≠ 0`
  have hrt : (fun j : Fin 3 => G₂'ᵀ * DC.T₂ * (![b₀, b₁, b₂] j).toBlocks₂₁ * D₁.E₂ * N2) ≠ 0 := by
    intro h0
    apply hR2
    intro B hB u
    obtain ⟨t, x, y, s, rfl⟩ := hpar B hB
    rw [FrameC.tb21]
    have hlin : Syz.SEP.lin3 (fun j : Fin 3 => G₂'ᵀ * DC.T₂ * (![b₀, b₁, b₂] j).toBlocks₂₁ * D₁.E₂ * N2) t x y =
        G₂'ᵀ * DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂ * N2 :=
      FrameC.lin3_of_add_smul (fun X : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K =>
        G₂'ᵀ * DC.T₂ * X.toBlocks₂₁ * D₁.E₂ * N2)
        (fun X Y => by
          rw [show (X + Y).toBlocks₂₁ = X.toBlocks₂₁ + Y.toBlocks₂₁ from rfl]
          simp only [Matrix.mul_add, Matrix.add_mul])
        (fun a X => by
          rw [show (a • X).toBlocks₂₁ = a • X.toBlocks₂₁ from rfl]
          simp only [Matrix.mul_smul, Matrix.smul_mul]) b₀ b₁ b₂ t x y
    rw [h0] at hlin
    have hz : G₂'ᵀ * DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂ * N2 = 0 := by
      rw [← hlin]
      simp [Syz.SEP.lin3]
    have hX0 : ((DC.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂)ᵀ * G₂')ᵀ * N2 = 0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← hz]
      simp only [Matrix.mul_assoc]
    have hcol := FrameC.col_of_N2 hN _ hX0
    have hu : u = D₂.G₁ *ᵥ (D₂.H₁ *ᵥ u) + G₂' *ᵥ (H₂' *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hGG, Matrix.one_mulVec]
    rw [hu, Matrix.mulVec_add]
    refine V₂.add_mem (hQ₂ _ (Submodule.mem_map_of_mem (hBt t x y)) _ (D₂.hU _)) ?_
    rw [← hFrV₂, Matrix.mulVec_mulVec, hcol, ← Matrix.mulVec_mulVec]
    exact ⟨_, rfl⟩
  -- `v₅ ≠ 0`
  have hWr₂t : IsUnit Wr₂ᵀ.det := by rw [Matrix.det_transpose]; exact hWr₂
  have hv5 : (fun j : Fin 3 => Z * D₁.T₂ * (![b₀, b₁, b₂] j).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5)) ≠ 0 := by
    intro h0
    set z : Fin b → K := (D₁.G₂ * Wr₂ᵀ * s5) *ᵥ Pi.single 0 1 with hz
    have hzQ : ∀ B ∈ L, B.toBlocks₁₂ *ᵥ z ∈ V := by
      intro B hB
      obtain ⟨t, x, y, s, rfl⟩ := hpar B hB
      rw [FrameC.tb12]
      have hlin : Syz.SEP.lin3 (fun j : Fin 3 => Z * D₁.T₂ * (![b₀, b₁, b₂] j).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5))
          t x y = Z * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5) :=
        FrameC.lin3_of_add_smul (fun X : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K =>
          Z * D₁.T₂ * X.toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5))
          (fun X Y => by
            rw [show (X + Y).toBlocks₁₂ = X.toBlocks₁₂ + Y.toBlocks₁₂ from rfl]
            simp only [Matrix.mul_add, Matrix.add_mul])
          (fun a X => by
            rw [show (a • X).toBlocks₁₂ = a • X.toBlocks₁₂ from rfl]
            simp only [Matrix.mul_smul, Matrix.smul_mul]) b₀ b₁ b₂ t x y
      rw [h0] at hlin
      have hZ0 : Z * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5) = 0 := by
        rw [← hlin]
        simp [Syz.SEP.lin3]
      have hdq : (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5) =
          Fr * (Fl * D₁.E₁ * D₁.T₁ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5)) := by
        calc (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5) =
            (Fr * (Fl * D₁.E₁ * D₁.T₁) + (D₁.E₂ * N2 * (Z * D₁.T₂) + D₁.E₂ * N3 * (Fr₂ᵀ * D₁.T₂))) *
              (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5) := by rw [hX, Matrix.one_mul]
          _ = Fr * (Fl * D₁.E₁ * D₁.T₁ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5)) +
              (D₁.E₂ * N2 * (Z * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5)) +
              D₁.E₂ * N3 * (Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * Wr₂ᵀ * s5))) := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
          _ = _ := by rw [hZ0, hq5 t x y, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero]
      rw [hz, Matrix.mulVec_mulVec, hdq, ← Matrix.mulVec_mulVec]
      exact (SetLike.ext_iff.mp hFrV _).mp ⟨_, rfl⟩
    have hzU : z ∉ U := by
      intro hzu
      have h1 := FrameC.H₂_mem D₁ hzu
      have h2 : D₁.H₂ *ᵥ z = (Wr₂ᵀ * s5) *ᵥ Pi.single 0 1 := by
        rw [hz, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D₁.hH₂G₂, Matrix.one_mul]
      rw [h2] at h1
      have h3 := congrArg (fun w => (Wr₂ᵀ)⁻¹ *ᵥ w) h1
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hWr₂t, Matrix.one_mul,
        Matrix.mulVec_zero] at h3
      have h4 := congrFun h3 i5
      simp [hs5, sel, Matrix.mulVec, dotProduct] at h4
    have hfin := FrameC.finrank_sup_span U hzU
    have hcomp : ncrkOver K ((fun B : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)) ≤
        finrank K V + (b - finrank K (U ⊔ K ∙ z : Submodule K (Fin b → K))) := by
      refine Popcount.ncrk_le_of_hasComp _ ⟨U ⊔ K ∙ z, V, ?_, by rw [Fintype.card_fin]⟩
      rintro _ ⟨B, hB, rfl⟩ u hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      exact V.add_mem (hQ B hB u₁ hu₁) (V.smul_mem a (hzQ B hB))
    have hq := D₁.hq
    omega
  have hW : (Wr₂⁻¹)ᵀ * Wr₂ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hWr₂, Matrix.transpose_one]
  have h44 : s4ᵀ * s4 = 1 := by rw [hs4, sel_t_sel]; simp
  have h45' : s4ᵀ * s5 = 0 := by rw [hs4, hs5, sel_t_sel]; simp [h45]
  have h54 : s5ᵀ * s4 = 0 := by rw [hs4, hs5, sel_t_sel]; simp [Ne.symm h45]
  have h55 : s5ᵀ * s5 = 1 := by rw [hs5, sel_t_sel]; simp
  exact FrameC.frame_of_data L hS hRQ hRPQ b₀ b₁ b₂ hBt hpar D₁ Fr Fl hFl hE₁Fr hT₂Fr hFlE Fr₂ Z N2 N3 hZN2 hZN3
    hFN2 hFN3 hN Fx P₁ P₂ B₁ B₂ hQidf ω hω DC.T₂ DC.E₂ DC.hT₂E₂ ev hωe hTe hRC G₂' D₂.G₁ H₂' D₂.H₁ h22' h12'
    h21' D₂.hH₁G₁ hU₂f Fx₂ g P₁'ᵀ P₂'ᵀ B₁'ᵀ B₂'ᵀ hQid₂f Wr₂ᵀ (Wr₂⁻¹)ᵀ hW s4 s5 h44 h45' h54 h55 hq4 hq5 hQU W₁ A₁
    hdecf hRQc hg hCD hc hq2 hrt hv5

end R9
end KDV
