import KDV.P31NFB
import Mathlib.Tactic.Module

/-!
# Proposition 3.1 in normal-form coordinates: the coordinate change and `C° P_{2b,1} Q° ≡ 0`

* `exists_g`: with `dim L ≤ 4` and `r < 2N`, the matrices `Q(B₀), Q(B₁), Q(B₂)` are linearly independent
  (otherwise `dim Q(L) ≤ 2` and [Tom26c, Theorem 1.4(1)] gives `2 ncrk(L) ≤ 3r`), so the coordinates
  `(t', x', y') = g (t, x, y)` of `t B₀ + x B₁ + y B₂` with respect to the second spanning triple, modulo `A`, are given
  by an invertible `g`.
* `cpq_zero`: `R P Q ≡ 0` on `L`, in the coordinates of `F`, `W` and `G`, gives
  `R_{2b,bot,2}(t', x', y') P_{2b,1}(B) Q₁₂(t, x, y) = 0`, hence, on the first `s_R'` rows and `s_Q` columns,
  `C°(t', x', y') P_{2b,1}(B) Q°(t, x, y) = 0` (`SyzGen.CcircG`, `SyzGen.QcircG`).
-/

namespace KDV
namespace P31NF

open Matrix Module MLNC SyzGen NF

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

theorem toBlocks₁₂_comb (s t x y : K) (A B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    (s • A + t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ =
      s • A.toBlocks₁₂ + t • B₀.toBlocks₁₂ + x • B₁.toBlocks₁₂ + y • B₂.toBlocks₁₂ := by
  ext i j
  rfl

/-- **The coordinate change**: an invertible `g` with `t B₀ + x B₁ + y B₂ ≡ g(t, x, y) · (B₀', B₁', B₂')`
modulo `A`. -/
theorem exists_g [IsAlgClosed K] (h2 : H_dim2) (hdim : finrank K L ≤ 4)
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hN : (r : ℤ) < 2 * ((ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r))
    (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂') :
    ∃ g : Matrix (Fin 3) (Fin 3) K, IsUnit g.det ∧ ∀ t x y : K, ∃ s : K,
      t • B₀ + x • B₁ + y • B₂ = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
        Syz.pc g t x y 0 • B₀' + Syz.pc g t x y 1 • B₁' + Syz.pc g t x y 2 • B₂' := by
  set A : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K := Matrix.fromBlocks 1 0 0 0 with hAdef
  have hQA : A.toBlocks₁₂ = 0 := Matrix.toBlocks_fromBlocks₁₂ _ _ _ _
  -- `Q(B₀), Q(B₁), Q(B₂)` are linearly independent
  have hN' : 3 * r < 2 * EightFifths.ncrkB L := by
    unfold EightFifths.ncrkB
    omega
  have hr : 1 ≤ r := Stage1.one_le_r L hrk (by omega)
  let q : Fin 3 → Matrix (Fin r) (Fin b) K := ![B₀.toBlocks₁₂, B₁.toBlocks₁₂, B₂.toBlocks₁₂]
  have hsub : Submodule.span K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)) ≤
      Submodule.span K (Set.range q) := by
    rw [Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    show (s • A + t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ ∈ Submodule.span K (Set.range q)
    rw [toBlocks₁₂_comb, hQA, smul_zero, zero_add]
    have m0 : B₀.toBlocks₁₂ ∈ Submodule.span K (Set.range q) := Submodule.subset_span ⟨0, rfl⟩
    have m1 : B₁.toBlocks₁₂ ∈ Submodule.span K (Set.range q) := Submodule.subset_span ⟨1, rfl⟩
    have m2 : B₂.toBlocks₁₂ ∈ Submodule.span K (Set.range q) := Submodule.subset_span ⟨2, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ t m0) (Submodule.smul_mem _ x m1))
      (Submodule.smul_mem _ y m2)
  have h3 : 3 ≤ finrank K (Submodule.span K (Set.range q)) := by
    by_contra hlt
    have hle2 : finrank K (Submodule.span K (Set.range q)) ≤ 2 := by omega
    have hle := (Submodule.finrank_mono hsub).trans hle2
    have h4 := Span1.thm_4d_span1_of_dim2 h2 K r c b L hdim hr hA hrk (Or.inl hle)
    unfold EightFifths.ncrkB at hN'
    omega
  have hli : LinearIndependent K q := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    have hle3 : (Set.range q).finrank K ≤ 3 := (finrank_range_le_card q).trans (le_of_eq (Fintype.card_fin 3))
    exact le_antisymm h3 hle3
  -- the coefficients of `B₀, B₁, B₂`
  obtain ⟨s₀, a₀, b₀, c₀, e₀⟩ := hspan' B₀ h₀
  obtain ⟨s₁, a₁, b₁, c₁, e₁⟩ := hspan' B₁ h₁
  obtain ⟨s₂, a₂, b₂, c₂, e₂⟩ := hspan' B₂ h₂
  let g : Matrix (Fin 3) (Fin 3) K := !![a₀, a₁, a₂; b₀, b₁, b₂; c₀, c₁, c₂]
  have hpc : ∀ t x y : K, Syz.pc g t x y 0 = a₀ * t + a₁ * x + a₂ * y ∧
      Syz.pc g t x y 1 = b₀ * t + b₁ * x + b₂ * y ∧ Syz.pc g t x y 2 = c₀ * t + c₁ * x + c₂ * y := fun t x y => by
    simp [Syz.pc, g, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrel : ∀ t x y : K, t • B₀ + x • B₁ + y • B₂ = (t * s₀ + x * s₁ + y * s₂) • A +
      Syz.pc g t x y 0 • B₀' + Syz.pc g t x y 1 • B₁' + Syz.pc g t x y 2 • B₂' := fun t x y => by
    obtain ⟨p0, p1, p2⟩ := hpc t x y
    rw [p0, p1, p2]
    nth_rewrite 1 [e₀]
    nth_rewrite 1 [e₁]
    nth_rewrite 1 [e₂]
    module
  refine ⟨g, ?_, fun t x y => ⟨_, hrel t x y⟩⟩
  -- `g` is invertible
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ v : Fin 3 → K, g *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hv3 : v = ![v 0, v 1, v 2] := by
      ext i
      fin_cases i <;> rfl
    have hpc0 : Syz.pc g (v 0) (v 1) (v 2) = 0 := by
      rw [Syz.pc, ← hv3, hv]
    have e := hrel (v 0) (v 1) (v 2)
    rw [hpc0] at e
    simp only [Pi.zero_apply, zero_smul, add_zero] at e
    have eQ := congrArg Matrix.toBlocks₁₂ e
    have e' : v 0 • B₀.toBlocks₁₂ + v 1 • B₁.toBlocks₁₂ + v 2 • B₂.toBlocks₁₂ = 0 := by
      have h1 := toBlocks₁₂_comb 0 (v 0) (v 1) (v 2) A B₀ B₁ B₂
      rw [zero_smul, zero_add, zero_smul, zero_add] at h1
      have hsm : ((v 0 * s₀ + v 1 * s₁ + v 2 * s₂) • A).toBlocks₁₂ =
          (v 0 * s₀ + v 1 * s₁ + v 2 * s₂) • A.toBlocks₁₂ := by
        ext i j
        rfl
      rw [← h1, eQ, hsm, hQA, smul_zero]
    have hsum : ∑ i, v i • q i = 0 := by
      rw [Fin.sum_univ_three]
      exact e'
    exact funext fun i => Fintype.linearIndependent_iff.mp hli v hsum i
  intro v w hvw
  have h0 : g *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  exact sub_eq_zero.mp (hker _ h0)

theorem reindex_left_mul {l m n o : Type} [Fintype m] (A : Matrix l m K) (B : Matrix m n K) (e : l ≃ o) :
    A.reindex e (Equiv.refl m) * B = (A * B).reindex e (Equiv.refl n) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.reindex_apply]

theorem toRows₂_mul {m₁ m₂ n o : Type} [Fintype n] (A : Matrix (m₁ ⊕ m₂) n K) (B : Matrix n o K) :
    (A * B).toRows₂ = A.toRows₂ * B := by
  ext i j
  rfl

omit [Field K] in
theorem toRows₂_fromBlocks {m₁ m₂ n₁ n₂ : Type} (A : Matrix m₁ n₁ K) (B : Matrix m₁ n₂ K) (C : Matrix m₂ n₁ K)
    (D : Matrix m₂ n₂ K) : (Matrix.fromBlocks A B C D).toRows₂ = Matrix.fromCols C D := by
  ext i (j | j) <;> rfl

/-- **`C° P_{2b,1} Q° ≡ 0`** at a point `B = t B₀ + x B₁ + y B₂ = s A + t' B₀' + x' B₁' + y' B₂'` of `L`. -/
theorem cpq_zero [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''} {W : Matrix (Fin c) (Fin c) K}
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (G : NF23 L F eW W B₀' B₁' B₂')
    {t x y s t' x' y' : K} (hmem : t • B₀ + x • B₁ + y • B₂ ∈ L)
    (hB : t • B₀ + x • B₁ + y • B₂ = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
      t' • B₀' + x' • B₁' + y' • B₂') :
    CcircG G.ε G.z0 G.P₁ᵀ G.P₂ᵀ t' x' y' * P2b1NF G (t • B₀ + x • B₁ + y • B₂) *
      QcircG F.ε F.z0 F.P₁ F.P₂ t x y = 0 := by
  set B := t • B₀ + x • B₁ + y • B₂ with hBdef
  have hHI := MLNC.lem_higher_id K r c b L hA hrk B hmem
  have hRPQ : B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := by simpa using hHI.2 1
  -- `(W R S⁻¹)(S P S⁻¹)(S Q T) = 0`
  have hX : (W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR * PNF F B * L23M.QNF F B = 0 := by
    rw [PNF, L23M.QNF, L23M.reindex_mul_reindex, L23M.reindex_mul_reindex]
    have e : W * B.toBlocks₂₁ * F.S⁻¹ * (F.S * B.toBlocks₁₁ * F.S⁻¹) * (F.S * B.toBlocks₁₂ * F.T) =
        W * (B.toBlocks₂₁ * (F.S⁻¹ * F.S) * B.toBlocks₁₁ * (F.S⁻¹ * F.S) * B.toBlocks₁₂) * F.T := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.nonsing_inv_mul _ F.hS, Matrix.mul_one, Matrix.mul_one, hRPQ, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  have hQ : L23M.QNF F B = Matrix.fromBlocks (Syz.SEP.lin3 F.Q11 t x y)
      (Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y) (Syz.SEP.lin3 F.Q21 t x y) 0 := F.form t x y
  rw [← L23M.RX_eq hW0 hmem, hQ, ← Matrix.fromBlocks_toBlocks (PNF F B), Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at hX
  have h22 := congrArg Matrix.toBlocks₂₂ hX
  rw [Matrix.toBlocks_fromBlocks₂₂] at h22
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] at h22
  have hRPQ' : R2botNF F eW W B * (PNF F B).toBlocks₂₁ * Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y = 0 := h22
  -- `R_{2,bot}(B)` in the coordinates of `G`
  have hR2 : R2botNF F eW W B = R2botNF F eW W (t' • B₀' + x' • B₁' + y' • B₂') := by
    rw [hB]
    simp only [← L23M.R2bL_apply, map_add, map_smul, L23M.R2bL_A, smul_zero, zero_add]
  have hY : (G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS = Matrix.fromBlocks (Syz.SEP.lin3 G.R2a1 t' x' y')
      (Syz.SEP.lin3 G.R2b1 t' x' y') 0 (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ t' x' y')ᵀ := by
    rw [hR2]
    exact G.form t' x' y'
  have hYZ : (G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS *
      (G.U * (PNF F B).toBlocks₂₁).reindex G.eS (Equiv.refl _) *
        Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y = 0 := by
    rw [L23M.reindex_mul_reindex, reindex_left_mul]
    have e : G.W₂ * R2botNF F eW W B * G.U⁻¹ * (G.U * (PNF F B).toBlocks₂₁) *
        Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y =
        G.W₂ * (R2botNF F eW W B * (PNF F B).toBlocks₂₁ * Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y) := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ G.hU]
    rw [e, hRPQ', Matrix.mul_zero]
    rfl
  have h2 := congrArg Matrix.toRows₂ hYZ
  rw [toRows₂_mul, toRows₂_mul, hY, toRows₂_fromBlocks,
    ← Matrix.fromRows_toRows ((G.U * (PNF F B).toBlocks₂₁).reindex G.eS (Equiv.refl _)),
    Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add] at h2
  have h3 : (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ t' x' y')ᵀ * P2b1NF G B *
      Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y = 0 := h2
  rw [Q12NF_eq_fromCols, Q12NF_eq_fromCols, Matrix.transpose_fromCols, QcircG_transpose, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols] at h3
  have h4 := congrArg Matrix.toBlocks₁₁ h3
  rw [Matrix.toBlocks_fromBlocks₁₁] at h4
  exact h4

end P31NF
end KDV
