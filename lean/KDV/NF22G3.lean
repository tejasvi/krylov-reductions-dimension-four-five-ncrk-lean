import KDV.NF22G1
import KDV.NF22G2
import KDV.SpecNFGen

/-!
# Lemma 2.2(1) for every spanning triple (`stmt_lem22_normal_form_gen`)

`mkNF22gen` assembles the normal form from a normalization with `w₀ = (Q, R)(B₀)`, coordinates
`(Q, R)(Bᵢ) = αᵢ w₀ + βᵢ w₁ + γᵢ w₂` returning the padded pencil, a terminal configuration and the completions of
`F_r`, `F_b`; `exists_coords` and `yi_empty` provide such data for every spanning triple.
-/

namespace KDV.NF22

open Matrix Module MLNC StageN Krylov

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

section Mk

variable (N : Norm (L.map (Params.pr1 K r c b))) (T : KrylovTerminal N.setup)

/-- The set of the `crk(Q_Q)` values is the set of the `r_{Q_Q}` values, in general coordinates. -/
theorem crkQQ_sets_gen {α₁ β₁ γ₁ α₂ β₂ γ₂ : K} (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hw0 : N.w₀ = Params.pr1 K r c b B₀) (hc1 : Params.pr1 K r c b B₁ = α₁ • N.w₀ + β₁ • N.w₁ + γ₁ • N.w₂)
    (hc2 : Params.pr1 K r c b B₂ = α₂ • N.w₀ + β₂ • N.w₁ + γ₂ • N.w₂) (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0) :
    Set.range (fun v : Fin 2 → K =>
        (v 0 • (β₁ • T.Qst₁ + γ₁ • T.Qst₂) + v 1 • (β₂ • T.Qst₁ + γ₂ • T.Qst₂)).rank) =
      (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        finrank K ((LinearMap.ker B₀.toBlocks₁₂.mulVecLin).map B.toBlocks₁₂.mulVecLin)) '' (L : Set _) := by
  have key : ∀ (t x y : K), finrank K ((LinearMap.ker B₀.toBlocks₁₂.mulVecLin).map
      (t • N.w₀ + x • N.w₁ + y • N.w₂).1.mulVecLin) = (x • T.Qst₁ + y • T.Qst₂).rank := by
    intro t x y
    rw [finrank_ker_map N hw0 hS (N.mem_lin t x y), rank_Φ12 N T]
  have hB : ∀ s t x y : K, finrank K ((LinearMap.ker B₀.toBlocks₁₂.mulVecLin).map
      (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ +
        y • B₂).toBlocks₁₂.mulVecLin) = ((x * β₁ + y * β₂) • T.Qst₁ + (x * γ₁ + y * γ₂) • T.Qst₂).rank := by
    intro s t x y
    have := key (t + x * α₁ + y * α₂) (x * β₁ + y * β₂) (x * γ₁ + y * γ₂)
    rw [← pr1_coords hw0 hc1 hc2 s] at this
    exact this
  have hQ : ∀ x y : K, x • (β₁ • T.Qst₁ + γ₁ • T.Qst₂) + y • (β₂ • T.Qst₁ + γ₂ • T.Qst₂) =
      (x * β₁ + y * β₂) • T.Qst₁ + (x * γ₁ + y * γ₂) • T.Qst₂ := fun x y => by module
  ext n
  constructor
  · rintro ⟨v, rfl⟩
    have hm : (0 : K) • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + (0 : K) • B₀ +
        v 0 • B₁ + v 1 • B₂ ∈ L := by
      rw [zero_smul, zero_smul, zero_add, zero_add]
      exact L.add_mem (L.smul_mem _ h₁) (L.smul_mem _ h₂)
    exact ⟨_, hm, (hB 0 0 (v 0) (v 1)).trans (congrArg Matrix.rank (hQ (v 0) (v 1))).symm⟩
  · rintro ⟨B, hB', rfl⟩
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB'
    exact ⟨![x, y], (congrArg Matrix.rank (hQ x y)).trans (hB s t x y).symm⟩

theorem lpad_coords {β₁ γ₁ β₂ γ₂ : K}
    (hLX : β₁ • LpadX (K := K) T.ε T.z0 + γ₁ • LpadY (K := K) T.ε T.z0 = LpadX (K := K) T.ε T.z0)
    (hLY : β₂ • LpadX (K := K) T.ε T.z0 + γ₂ • LpadY (K := K) T.ε T.z0 = LpadY (K := K) T.ε T.z0) (x y : K) :
    x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0 =
      (x * β₁ + y * β₂) • LpadX (K := K) T.ε T.z0 + (x * γ₁ + y * γ₂) • LpadY (K := K) T.ε T.z0 := by
  calc x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0 =
      x • (β₁ • LpadX (K := K) T.ε T.z0 + γ₁ • LpadY (K := K) T.ε T.z0) +
        y • (β₂ • LpadX (K := K) T.ε T.z0 + γ₂ • LpadY (K := K) T.ε T.z0) := by rw [hLX, hLY]
    _ = _ := by module

/-- **The normal form of Lemma 2.2(1)** in general coordinates. -/
noncomputable def mkNF22gen {α₁ β₁ γ₁ α₂ β₂ γ₂ : K} (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hw0 : N.w₀ = Params.pr1 K r c b B₀) (hc1 : Params.pr1 K r c b B₁ = α₁ • N.w₀ + β₁ • N.w₁ + γ₁ • N.w₂)
    (hc2 : Params.pr1 K r c b B₂ = α₂ • N.w₀ + β₂ • N.w₁ + γ₂ • N.w₂)
    (hLX : β₁ • LpadX (K := K) T.ε T.z0 + γ₁ • LpadY (K := K) T.ε T.z0 = LpadX (K := K) T.ε T.z0)
    (hLY : β₂ • LpadX (K := K) T.ε T.z0 + γ₂ • LpadY (K := K) T.ε T.z0 = LpadY (K := K) T.ε T.z0)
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
  P₁ := α₁ • 1 + β₁ • T.Pst₁ + γ₁ • T.Pst₂
  P₂ := α₂ • 1 + β₂ • T.Pst₁ + γ₂ • T.Pst₂
  QQ₁ := β₁ • T.Qst₁ + γ₁ • T.Qst₂
  QQ₂ := β₂ • T.Qst₁ + γ₂ • T.Qst₂
  Q11 := fun v => Cr.S₁ * (![B₀, B₁, B₂] v).toBlocks₁₂ * Cb.F₂
  Q21 := fun v => Cr.S₂ * (![B₀, B₁, B₂] v).toBlocks₁₂ * Cb.F₂
  form t x y := by
    rw [Tmat, form_blocks Cr Cb _ _ (Q_mul_Fb_gen hw0 hc1 hc2 hS t x y), lin3_sand, lin3_sand, Mt_coords hLX hLY]
  crk12 := by
    have hub : ∀ v : Fin 3 → K, (NF.Q12NF T.ε T.z0 N.b' (α₁ • 1 + β₁ • T.Pst₁ + γ₁ • T.Pst₂)
        (α₂ • 1 + β₂ • T.Pst₁ + γ₂ • T.Pst₂) (β₁ • T.Qst₁ + γ₁ • T.Qst₂) (β₂ • T.Qst₁ + γ₂ • T.Qst₂)
        (v 0) (v 1) (v 2)).rank ≤ Fintype.card (SyzGen.XI T.ε T.z0) := fun v => by
      rw [← Mt_coords hLX hLY]
      exact rank_Mt_le N T hS hHI hKry _ _ _
    have h100 : (NF.Q12NF T.ε T.z0 N.b' (α₁ • 1 + β₁ • T.Pst₁ + γ₁ • T.Pst₂)
        (α₂ • 1 + β₂ • T.Pst₁ + γ₂ • T.Pst₂) (β₁ • T.Qst₁ + γ₁ • T.Qst₂) (β₂ • T.Qst₁ + γ₂ • T.Qst₂)
        1 0 0).rank = (Mt T 1 0 0).rank := by
      rw [← Mt_coords hLX hLY]
      simp only [zero_mul, add_zero]
    have hbdd : ∀ n ∈ Set.range (fun v : Fin 3 → K => (NF.Q12NF T.ε T.z0 N.b' (α₁ • 1 + β₁ • T.Pst₁ + γ₁ • T.Pst₂)
        (α₂ • 1 + β₂ • T.Pst₁ + γ₂ • T.Pst₂) (β₁ • T.Qst₁ + γ₁ • T.Qst₂) (β₂ • T.Qst₁ + γ₂ • T.Qst₂)
        (v 0) (v 1) (v 2)).rank), n ≤ Fintype.card (SyzGen.XI T.ε T.z0) := by
      rintro _ ⟨v, rfl⟩
      exact hub v
    refine le_antisymm (csSup_le ⟨_, ⟨![1, 0, 0], rfl⟩⟩ hbdd) ?_
    exact le_trans (rank_Mt_one N T hS) (le_csSup ⟨_, hbdd⟩ ⟨![1, 0, 0], h100⟩)
  crkQQ := by
    rw [NF.rQQ, ← crkQQ_sets_gen N T h₁ h₂ hspan hw0 hc1 hc2 hS]
  hLQ x y := by
    have e2 : x • (β₁ • T.Qst₁ + γ₁ • T.Qst₂) + y • (β₂ • T.Qst₁ + γ₂ • T.Qst₂) =
        (x * β₁ + y * β₂) • T.Qst₁ + (x * γ₁ + y * γ₂) • T.Qst₂ := by module
    rw [lpad_coords N T hLX hLY, e2]
    exact hLQ_T _ _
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

/-- The padded pencil is returned by the coordinates of `exists_coords`. -/
theorem lpad_of_cases {N : Norm (L.map (Params.pr1 K r c b))} (T : KrylovTerminal N.setup) {β₁ γ₁ β₂ γ₂ : K}
    (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0) (hcase : (β₁ = 1 ∧ γ₁ = 0 ∧ β₂ = 0 ∧ γ₂ = 1) ∨ N.w₂ = 0) :
    β₁ • LpadX (K := K) T.ε T.z0 + γ₁ • LpadY (K := K) T.ε T.z0 = LpadX (K := K) T.ε T.z0 ∧
      β₂ • LpadX (K := K) T.ε T.z0 + γ₂ • LpadY (K := K) T.ε T.z0 = LpadY (K := K) T.ε T.z0 := by
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | hw2
  · constructor <;> module
  · have := yi_empty N T hS hw2
    constructor <;> (ext i j; exact isEmptyElim i)

/-- **Lemma 2.2(1)** of the paper for every spanning triple (`stmt_lem22_normal_form_gen`). -/
theorem lem22_normal_form_gen : NF.stmt_lem22_normal_form_gen := by
  intro K _ _ r c b L hA hrk B₀ B₁ B₂ h₀ h₁ h₂ hspan hmax hpos
  obtain ⟨N, α₁, β₁, γ₁, α₂, β₂, γ₂, hw0, hc1, hc2, hrq, hcase⟩ :=
    exists_coords L B₀ B₁ B₂ h₀ h₁ h₂ hspan hmax hpos
  have hHI := fun B (hB : B ∈ N.Qn) => MLNC.lem_higher_id K N.rq N.c' N.b' N.Qn N.Aq_mem N.rank_le B hB
  have hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hHI' : ∀ B ∈ N.Qn, ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0 := fun B hB => (hHI B hB).2
  obtain ⟨T, hKry⟩ := exists_terminal kcf N.setup N.Aq_mem hHI'
  obtain ⟨Cr⟩ := exists_comp (N.Fr T) (leftInv_Fr N T)
  obtain ⟨Cb⟩ := exists_comp (N.Fb T) (leftInv_Fb N T)
  obtain ⟨hLX, hLY⟩ := lpad_of_cases T hS hcase
  exact ⟨mkNF22gen N T h₁ h₂ hspan hw0 hc1 hc2 hLX hLY hrq hS hHI' hKry Cr Cb⟩

end KDV.NF22
