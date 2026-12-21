import KDV.NF23C
import KDV.SpecNF23Gen
import KDV.NF22G3

/-!
# The block normal form of Lemma 2.3 for every spanning triple (`stmt_lem23_normal_form_gen`)

As `KDV.NF.lem23_normal_form_of`, with Lemma 2.2(1) for every spanning triple (`stmt_lem22_normal_form_gen`) applied
to the standalone space `R_{2,bot}ᵀ` (`exists_form23_gen`, no linear independence of the `R_{2,bot}(B'_j)` needed);
Lemma 2.3(1) (`NF23P.part1`) does not use it either.
-/

namespace KDV
namespace NF
namespace NF23P

open Matrix Module MLNC SyzGen

variable {K : Type} [Field K]

/-- **The second-stage form exists** for every spanning triple, from Lemma 2.2(1) for every spanning triple. -/
theorem exists_form23_gen (h22 : stmt_lem22_normal_form_gen) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ}
    (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (h₀ : B₀' ∈ L) (h₁ : B₁' ∈ L) (h₂ : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (hmax : ∀ B ∈ L, (R2botNF F eW W B).rank ≤ (R2botNF F eW W B₀').rank)
    (hpos : 1 ≤ (R2botNF F eW W B₀').rank) :
    Nonempty (Form23 L F eW W B₀' B₁' B₂') := by
  set R2 := R2L F eW W with hR2
  have hR2A : R2 (Matrix.fromBlocks 1 0 0 0) = 0 := R2_A F eW W
  have hlin : ∀ t x y : K, R2 (t • B₀' + x • B₁' + y • B₂') = t • R2 B₀' + x • R2 B₁' + y • R2 B₂' :=
    fun t x y => by rw [map_add, map_add, map_smul, map_smul, map_smul]
  have hBt : ∀ t x y : K, t • B₀' + x • B₁' + y • B₂' ∈ L := fun t x y =>
    L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂)
  -- the auxiliary space
  set A' : Matrix (Fin F.p' ⊕ Fin 0) (Fin F.p' ⊕ Fin c'') K := Matrix.fromBlocks 1 0 0 0 with hA'
  set E₀ := Emb (R2 B₀') with hE₀
  set E₁ := Emb (R2 B₁') with hE₁
  set E₂ := Emb (R2 B₂') with hE₂
  let L' : Submodule K (Matrix (Fin F.p' ⊕ Fin 0) (Fin F.p' ⊕ Fin c'') K) :=
    Submodule.span K (Set.range ![A', E₀, E₁, E₂])
  have hmem : ∀ i, ![A', E₀, E₁, E₂] i ∈ L' := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hspan' : ∀ B ∈ L', ∃ s t x y : K, B = s • A' + t • E₀ + x • E₁ + y • E₂ := by
    intro B hB
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hB
    refine ⟨f 0, f 1, f 2, f 3, ?_⟩
    rw [← hf, Fin.sum_univ_four]
    rfl
  have hrk' : ∀ B ∈ L', B.rank ≤ F.p' := fun B _ => by
    have := B.rank_le_card_height
    simpa using this
  have hmax' : ∀ B ∈ L', B.toBlocks₁₂.rank ≤ E₀.toBlocks₁₂.rank := by
    intro B hB
    obtain ⟨s, t, x, y, rfl⟩ := hspan' B hB
    rw [show E₀.toBlocks₁₂ = (R2 B₀')ᵀ from rfl, Matrix.rank_transpose, hA', hE₀, hE₁, hE₂, emb_blk12,
      Matrix.rank_transpose, ← hlin]
    exact hmax _ (hBt t x y)
  have hpos' : 1 ≤ E₀.toBlocks₁₂.rank := by
    rw [show E₀.toBlocks₁₂ = (R2 B₀')ᵀ from rfl, Matrix.rank_transpose]
    exact hpos
  obtain ⟨G⟩ := h22 K F.p' 0 c'' L' (hmem 0) hrk' E₀ E₁ E₂ (hmem 1) (hmem 2) (hmem 3) hspan' hmax' hpos'
  -- `r_{R_R}'`
  have hrRR : rQQ L' E₀ = rRRNF F eW W B₀' := by
    unfold rQQ rRRNF
    congr 1
    ext n
    constructor
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨s, t, x, y, rfl⟩ := hspan' B hB
      refine ⟨t • B₀' + x • B₁' + y • B₂', hBt t x y, ?_⟩
      beta_reduce
      rw [hA', hE₀, hE₁, hE₂, emb_blk12, ← hlin]
      rfl
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
      refine ⟨t • E₀ + x • E₁ + y • E₂, L'.add_mem (L'.add_mem (L'.smul_mem t (hmem 1)) (L'.smul_mem x (hmem 2)))
        (L'.smul_mem y (hmem 3)), ?_⟩
      have e1 : R2botNF F eW W (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
          t • B₀' + x • B₁' + y • B₂') = R2 (t • B₀' + x • B₁' + y • B₂') := by
        show R2 _ = _
        rw [show s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' +
          y • B₂' = s • Matrix.fromBlocks 1 0 0 0 + (t • B₀' + x • B₁' + y • B₂') by abel, map_add, map_smul, hR2A,
          smul_zero, zero_add]
      beta_reduce
      rw [e1, hE₀, hE₁, hE₂, emb_blk12', ← hlin]
      rfl
  -- the transposed form
  refine ⟨⟨G.m, G.ε, G.z0, G.q, G.n, G.p', G.hε, G.eR.trans (Equiv.sumComm _ _), G.eC, (G.Sᵀ)⁻¹, G.Tᵀ, ?_, ?_,
    G.P₁, G.P₂, G.QQ₁, G.QQ₂, fun j => (G.Q21 j)ᵀ, fun j => (G.Q11 j)ᵀ, fun t x y => ?_, G.crk12,
    G.crkQQ.trans hrRR, G.hLQ, ?_⟩⟩
  · exact Matrix.isUnit_nonsing_inv_det _ (by rw [Matrix.det_transpose]; exact G.hS)
  · rw [Matrix.det_transpose]
    exact G.hT
  · have hSt : IsUnit G.Sᵀ.det := by rw [Matrix.det_transpose]; exact G.hS
    have hblk : (t • E₀ + x • E₁ + y • E₂).toBlocks₁₂ = (R2 (t • B₀' + x • B₁' + y • B₂'))ᵀ := by
      rw [hE₀, hE₁, hE₂, emb_blk12', ← hlin]
    have e := congrArg Matrix.transpose (G.form t x y)
    rw [hblk, Matrix.transpose_reindex, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.fromBlocks_transpose, Matrix.transpose_zero] at e
    rw [Matrix.nonsing_inv_nonsing_inv _ hSt]
    have e2 : ((G.Tᵀ * R2 (t • B₀' + x • B₁' + y • B₂') * G.Sᵀ).reindex G.eC
        (G.eR.trans (Equiv.sumComm _ _))) =
        ((G.Tᵀ * R2 (t • B₀' + x • B₁' + y • B₂') * G.Sᵀ).reindex G.eC G.eR).submatrix id Sum.swap := by
      ext i j
      rcases j with j | j <;> rfl
    have e3 : Syz.SEP.lin3 (fun j => (G.Q21 j)ᵀ) t x y = (Syz.SEP.lin3 G.Q21 t x y)ᵀ := by
      simp [Syz.SEP.lin3, Matrix.transpose_add, Matrix.transpose_smul]
    have e4 : Syz.SEP.lin3 (fun j => (G.Q11 j)ᵀ) t x y = (Syz.SEP.lin3 G.Q11 t x y)ᵀ := by
      simp [Syz.SEP.lin3, Matrix.transpose_add, Matrix.transpose_smul]
    show (G.Tᵀ * R2 (t • B₀' + x • B₁' + y • B₂') * G.Sᵀ).reindex G.eC (G.eR.trans (Equiv.sumComm _ _)) = _
    rw [e2, e, fromBlocks_swap, e3, e4]
  · rw [G.hq, show E₀.toBlocks₁₂ = (R2 B₀')ᵀ from rfl, Matrix.rank_transpose]
    rfl

end NF23P

/-- **[the paper, Lemma 2.3], the block normal form, for every spanning triple**, from Lemma 2.2(1) for every
spanning triple. -/
theorem lem23_normal_form_gen_of (h : stmt_lem22_normal_form_gen) : stmt_lem23_normal_form_gen := by
  intro K _ _ r c b L _ _ B₀ B₁ B₂ F kt c'' eW W _ _ hRQ2 B₀' B₁' B₂' h₀ h₁ h₂ hspan hmax hpos
  obtain ⟨G⟩ := NF23P.exists_form23_gen h L F eW W B₀' B₁' B₂' h₀ h₁ h₂ hspan hmax hpos
  obtain ⟨P⟩ := NF23P.part1 L F eW W hRQ2 B₀' B₁' B₂' h₀ h₁ h₂ hspan G
  exact ⟨⟨G.m, G.ε, G.z0, G.q, G.n, G.a, G.hε, G.eS, G.eR, G.U, G.W₂, G.hU, G.hW₂, G.P₁, G.P₂, G.QQ₁, G.QQ₂,
    G.R2a1, G.R2b1, G.form, G.crk22, G.crkQQ, G.hLQ, G.hq, P.kR, P.q₂, P.eQ, P.W', P.hW', P.hQ2b, P.crk2b,
    P.drow2b, P.ncrk2b, P.kR_le, P.hRQ⟩⟩

/-- **[the paper, Lemma 2.3], the block normal form, for every spanning triple.** -/
theorem lem23_normal_form_gen : stmt_lem23_normal_form_gen := lem23_normal_form_gen_of NF22.lem22_normal_form_gen

end NF
end KDV
