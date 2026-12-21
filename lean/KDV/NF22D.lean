import KDV.NF22C

/-!
# Lemma 2.2(1): the normal form (`stmt_lem22_normal_form`)

`mkNF22` assembles the normal form `NF22` from a normalization with the given triple, a terminal configuration and
the completions of `F_r`, `F_b`; `lem22_normal_form` obtains these (`norm_of_triple`, `Krylov.exists_terminal` with the
Kronecker canonical form `kcf`, `exists_comp`).
-/

namespace KDV.NF22

open Matrix Module MLNC StageN Krylov

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

section Mk

variable (N : Norm (L.map (Params.pr1 K r c b))) (T : KrylovTerminal N.setup)

/-- The set of the `crk(Q*_Q)` values is the set of the `r_{Q_Q}` values. -/
theorem crkQQ_sets (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hw0 : N.w₀ = Params.pr1 K r c b B₀) (hw1 : N.w₁ = Params.pr1 K r c b B₁) (hw2 : N.w₂ = Params.pr1 K r c b B₂)
    (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0) :
    Set.range (fun v : Fin 2 → K => (v 0 • T.Qst₁ + v 1 • T.Qst₂).rank) =
      (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        finrank K ((LinearMap.ker B₀.toBlocks₁₂.mulVecLin).map B.toBlocks₁₂.mulVecLin)) '' (L : Set _) := by
  have key : ∀ (t x y : K), finrank K ((LinearMap.ker B₀.toBlocks₁₂.mulVecLin).map
      (t • N.w₀ + x • N.w₁ + y • N.w₂).1.mulVecLin) = (x • T.Qst₁ + y • T.Qst₂).rank := by
    intro t x y
    have hw : t • N.w₀ + x • N.w₁ + y • N.w₂ ∈ L.map (Params.pr1 K r c b) :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ t N.hw₀) (Submodule.smul_mem _ x N.hw₁))
        (Submodule.smul_mem _ y N.hw₂)
    rw [finrank_ker_map N hw0 hS hw, rank_Φ12 N T]
  ext n
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v 0 • B₁ + v 1 • B₂, L.add_mem (L.smul_mem _ h₁) (L.smul_mem _ h₂), ?_⟩
    have := key 0 (v 0) (v 1)
    rw [fst_lin N hw0 hw1 hw2, zero_smul, zero_add] at this
    exact this
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    refine ⟨![x, y], ?_⟩
    have hp : Params.pr1 K r c b (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
        t • B₀ + x • B₁ + y • B₂) = t • N.w₀ + x • N.w₁ + y • N.w₂ := by
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, pr1_A, smul_zero, zero_add, hw0, hw1,
        hw2]
    have := key t x y
    rw [← hp] at this
    exact this.symm

/-- **The normal form of Lemma 2.2(1)**. -/
noncomputable def mkNF22 (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hw0 : N.w₀ = Params.pr1 K r c b B₀) (hw1 : N.w₁ = Params.pr1 K r c b B₁) (hw2 : N.w₂ = Params.pr1 K r c b B₂)
    (hrq : N.rq = B₀.toBlocks₁₂.rank) (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0)
    (hHI : ∀ B ∈ N.Qn, ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0) (hKry : Kry N.setup T.ΞX)
    (Cr : Comp (N.Fr T)) (Cb : Comp (N.Fb T)) : NF.NF22 L B₀ B₁ B₂ where
  m := T.k
  ε := T.ε
  z0 := T.z0
  q := Cb.p
  n := N.b'
  p' := Cr.p
  hε := T.hε
  eR := Cr.e
  eC := Cb.e.trans (Equiv.sumComm _ _)
  S := Cr.Srow
  T := Tmat N T Cb
  hS := Matrix.isUnit_det_of_right_inverse Cr.Srow_mul_Fcol
  hT := Matrix.isUnit_det_of_right_inverse (Tmat_mul N T Cb)
  P₁ := T.Pst₁
  P₂ := T.Pst₂
  QQ₁ := T.Qst₁
  QQ₂ := T.Qst₂
  Q11 := fun v => Cr.S₁ * (![B₀, B₁, B₂] v).toBlocks₁₂ * Cb.F₂
  Q21 := fun v => Cr.S₂ * (![B₀, B₁, B₂] v).toBlocks₁₂ * Cb.F₂
  form t x y := by
    have hQ : (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ * N.Fb T = N.Fr T * Mt T t x y := by
      rw [← fst_lin N hw0 hw1 hw2, N.fst_mul_Fb_lin T hS]
    rw [Tmat, form_blocks Cr Cb _ (Mt T t x y) hQ, lin3_sand, lin3_sand]
    rfl
  crk12 := by
    have hub : ∀ v : Fin 3 → K, (NF.Q12NF T.ε T.z0 N.b' T.Pst₁ T.Pst₂ T.Qst₁ T.Qst₂ (v 0) (v 1) (v 2)).rank ≤
        Fintype.card (SyzGen.XI T.ε T.z0) := fun v => rank_Mt_le N T hS hHI hKry (v 0) (v 1) (v 2)
    have hbdd : ∀ n ∈ Set.range (fun v : Fin 3 → K =>
        (NF.Q12NF T.ε T.z0 N.b' T.Pst₁ T.Pst₂ T.Qst₁ T.Qst₂ (v 0) (v 1) (v 2)).rank),
        n ≤ Fintype.card (SyzGen.XI T.ε T.z0) := by
      rintro _ ⟨v, rfl⟩
      exact hub v
    refine le_antisymm (csSup_le ⟨_, ⟨![1, 0, 0], rfl⟩⟩ hbdd) ?_
    refine le_trans (rank_Mt_one N T hS) (le_csSup ⟨_, hbdd⟩ ⟨![1, 0, 0], ?_⟩)
    rfl
  crkQQ := by
    rw [NF.rQQ, ← crkQQ_sets N T h₁ h₂ hspan hw0 hw1 hw2 hS]
  hLQ x y := by
    obtain ⟨h1, h2, h3⟩ := T.hLQ
    have h3' : LpadY (K := K) T.ε T.z0 * T.Qst₁ = -(LpadX (K := K) T.ε T.z0 * T.Qst₂) :=
      eq_neg_of_add_eq_zero_right h3
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h1, h2, h3', smul_zero, add_zero,
      zero_add, smul_neg, smul_smul]
    rw [mul_comm y x, neg_add_cancel]
  hq := by
    have h1 : Fintype.card (SyzGen.XI T.ε T.z0) + N.b' + Cb.p = b := by
      have := Cb.hcard
      rw [Fintype.card_sum, Fintype.card_fin] at this
      convert this using 3
    have h2 : b = N.rq + N.b' := by
      have := Fintype.card_congr N.eb
      rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
      exact this
    show Cb.p + Fintype.card (SyzGen.XI T.ε T.z0) = B₀.toBlocks₁₂.rank
    rw [← hrq]
    omega

end Mk

/-- **Lemma 2.2(1)** of the paper (`stmt_lem22_normal_form`). -/
theorem lem22_normal_form : NF.stmt_lem22_normal_form := by
  intro K _ _ r c b L hA hrk B₀ B₁ B₂ h₀ h₁ h₂ hspan hli hmax hpos
  obtain ⟨N, hw0, hw1, hw2, hrq⟩ := norm_of_triple L B₀ B₁ B₂ h₀ h₁ h₂ hspan hli hmax hpos
  have hHI := fun B (hB : B ∈ N.Qn) => MLNC.lem_higher_id K N.rq N.c' N.b' N.Qn N.Aq_mem N.rank_le B hB
  have hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hHI' : ∀ B ∈ N.Qn, ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0 := fun B hB => (hHI B hB).2
  obtain ⟨T, hKry⟩ := exists_terminal kcf N.setup N.Aq_mem hHI'
  obtain ⟨Cr⟩ := exists_comp (N.Fr T) (leftInv_Fr N T)
  obtain ⟨Cb⟩ := exists_comp (N.Fb T) (leftInv_Fb N T)
  exact ⟨mkNF22 N T h₁ h₂ hspan hw0 hw1 hw2 hrq hS hHI' hKry Cr Cb⟩

end KDV.NF22
