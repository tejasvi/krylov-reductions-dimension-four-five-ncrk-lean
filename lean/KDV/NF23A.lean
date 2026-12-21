import KDV.SpecNF23

/-!
# The block normal form of Lemma 2.3: the second-stage form

`R₂bot(B) = R2botNF F eW W B` and `Q₂₁(B) = Q21NF F B` are linear in `B` and vanish at `A` (`R2L`, `Q2L`).
Lemma 2.2(1) (`stmt_lem22_normal_form`) applied to the standalone space `Q' = R_{2,bot}ᵀ`, embedded as
`L' = span(diag(I, 0), (0 | R_{2,bot}(B'_j)ᵀ; 0 0)) ⊆ Mat_{p'×(p'+c'')}`, gives the normal form of `Q'`; its transpose,
with the columns of `S₂` reordered as `S_{2a} ⊕ S_{2b}`, is `W₂ R_{2,bot} U⁻¹ = (R_{2a,bot,1} R_{2b,bot,1};
0 R_{2b,bot,2})` with `R_{2b,bot,2}ᵀ = Q12NF` (`exists_form23`). The data are bundled as `Form23`.
-/

namespace KDV
namespace NF
namespace NF23P

open Matrix Module MLNC SyzGen

variable {K : Type} [Field K]

section Linear

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- `B ↦ R_{2,bot}(B)` is linear. -/
noncomputable def R2L (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin c'') (Fin F.p') K where
  toFun := R2botNF F eW W
  map_add' X Y := by
    ext i j
    simp only [R2botNF, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.add_apply]
    rw [show (X + Y).toBlocks₂₁ = X.toBlocks₂₁ + Y.toBlocks₂₁ from rfl, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' a X := by
    ext i j
    simp only [R2botNF, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.smul_apply, RingHom.id_apply]
    rw [show (a • X).toBlocks₂₁ = a • X.toBlocks₂₁ from rfl, Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- `B ↦ Q₂₁(B)` is linear. -/
noncomputable def Q2L (F : NF22 L B₀ B₁ B₂) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin F.p') (Fin F.q) K where
  toFun := Q21NF F
  map_add' X Y := by
    ext i j
    simp only [Q21NF, Matrix.toBlocks₂₁, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.add_apply]
    rw [show (X + Y).toBlocks₁₂ = X.toBlocks₁₂ + Y.toBlocks₁₂ from rfl, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' a X := by
    ext i j
    simp only [Q21NF, Matrix.toBlocks₂₁, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.smul_apply, RingHom.id_apply]
    rw [show (a • X).toBlocks₁₂ = a • X.toBlocks₁₂ from rfl, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem R2_A (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K) :
    R2botNF F eW W (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [R2botNF, Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_zero, Matrix.zero_mul]
  ext i j
  rfl

theorem Q2_A (F : NF22 L B₀ B₁ B₂) : Q21NF F (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [Q21NF, Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.zero_mul]
  ext i j
  rfl

end Linear

/-- **The second-stage form** (the part of `NF23` before Lemma 2.3(1)). -/
structure Form23 {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ}
    (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) where
  m : ℕ
  ε : Fin m → ℕ
  z0 : ℕ
  q : ℕ
  n : ℕ
  a : ℕ
  hε : ∀ i, 1 ≤ ε i
  eS : Fin F.p' ≃ Fin a ⊕ (XI ε z0 ⊕ YI ε)
  eR : Fin c'' ≃ Fin q ⊕ (XI ε z0 ⊕ Fin n)
  U : Matrix (Fin F.p') (Fin F.p') K
  W₂ : Matrix (Fin c'') (Fin c'') K
  hU : IsUnit U.det
  hW₂ : IsUnit W₂.det
  P₁ : Matrix (XI ε z0) (XI ε z0) K
  P₂ : Matrix (XI ε z0) (XI ε z0) K
  QQ₁ : Matrix (XI ε z0) (Fin n) K
  QQ₂ : Matrix (XI ε z0) (Fin n) K
  R2a1 : Fin 3 → Matrix (Fin q) (Fin a) K
  R2b1 : Fin 3 → Matrix (Fin q) (XI ε z0 ⊕ YI ε) K
  form : ∀ t x y : K, (W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * U⁻¹).reindex eR eS =
    Matrix.fromBlocks (Syz.SEP.lin3 R2a1 t x y) (Syz.SEP.lin3 R2b1 t x y) 0 (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y)ᵀ
  crk22 : sSup (Set.range fun v : Fin 3 → K => (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ (v 0) (v 1) (v 2)).rank) =
    Fintype.card (XI ε z0)
  crkQQ : sSup (Set.range fun v : Fin 2 → K => (v 0 • QQ₁ + v 1 • QQ₂).rank) = rRRNF F eW W B₀'
  hLQ : ∀ x y : K, (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) * (x • QQ₁ + y • QQ₂) = 0
  hq : q + Fintype.card (XI ε z0) = (R2botNF F eW W B₀').rank

/-- The embedding `M ↦ (0 | Mᵀ; 0 0)` of the rows of `R_{2,bot}` into a space with `r = p'`, `c = 0`. -/
def Emb {p n : ℕ} (M : Matrix (Fin n) (Fin p) K) : Matrix (Fin p ⊕ Fin 0) (Fin p ⊕ Fin n) K :=
  Matrix.fromBlocks 0 Mᵀ 0 0

theorem emb_blk12 {p n : ℕ} (M₀ M₁ M₂ : Matrix (Fin n) (Fin p) K) (s t x y : K) :
    (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin p ⊕ Fin 0) (Fin p ⊕ Fin n) K) + t • Emb M₀ + x • Emb M₁ +
      y • Emb M₂).toBlocks₁₂ = (t • M₀ + x • M₁ + y • M₂)ᵀ := by
  ext i j
  simp [Emb, Matrix.toBlocks₁₂]

theorem emb_blk12' {p n : ℕ} (M₀ M₁ M₂ : Matrix (Fin n) (Fin p) K) (t x y : K) :
    (t • Emb M₀ + x • Emb M₁ + y • Emb M₂).toBlocks₁₂ = (t • M₀ + x • M₁ + y • M₂)ᵀ := by
  ext i j
  simp [Emb, Matrix.toBlocks₁₂]

theorem fromBlocks_swap {α β γ δ R' : Type} (P : Matrix α γ R') (Q : Matrix α δ R') (R : Matrix β γ R')
    (S : Matrix β δ R') : (Matrix.fromBlocks P Q R S).submatrix id Sum.swap = Matrix.fromBlocks Q P S R := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

/-- **The second-stage form exists**, from Lemma 2.2(1). -/
theorem exists_form23 (h22 : stmt_lem22_normal_form) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ}
    (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (h₀ : B₀' ∈ L) (h₁ : B₁' ∈ L) (h₂ : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (hli : LinearIndependent K ![R2botNF F eW W B₀', R2botNF F eW W B₁', R2botNF F eW W B₂'])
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
  have hli' : LinearIndependent K ![E₀.toBlocks₁₂, E₁.toBlocks₁₂, E₂.toBlocks₁₂] := by
    have h := hli.map' (Matrix.transposeLinearEquiv (Fin c'') (Fin F.p') K K).toLinearMap
      (LinearEquiv.ker _)
    convert h using 1
    funext i
    fin_cases i <;> rfl
  have hmax' : ∀ B ∈ L', B.toBlocks₁₂.rank ≤ E₀.toBlocks₁₂.rank := by
    intro B hB
    obtain ⟨s, t, x, y, rfl⟩ := hspan' B hB
    rw [show E₀.toBlocks₁₂ = (R2 B₀')ᵀ from rfl, Matrix.rank_transpose, hA', hE₀, hE₁, hE₂, emb_blk12,
      Matrix.rank_transpose, ← hlin]
    exact hmax _ (hBt t x y)
  have hpos' : 1 ≤ E₀.toBlocks₁₂.rank := by
    rw [show E₀.toBlocks₁₂ = (R2 B₀')ᵀ from rfl, Matrix.rank_transpose]
    exact hpos
  obtain ⟨G⟩ := h22 K F.p' 0 c'' L' (hmem 0) hrk' E₀ E₁ E₂ (hmem 1) (hmem 2) (hmem 3) hspan' hli' hmax' hpos'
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
end NF
end KDV
