import KDV.L23BA
import KDV.NF23B

/-!
# Lemma 2.3(3), Phase B: the span bounds of both stages in normal-form coordinates

Instances of `L23B.drow_ge_of_lin` for the two stages:

* `drow_R1top_raw` (stage 1). Put `R_{1,top}(B) = ((W R(B) S⁻¹)` reindexed by `eW`, `F.eR`)`.toBlocks₁₁`, i.e. the top
  `k_t` rows and the columns `S₁ = XI ε z₀ ⊕ YI ε` of `W R S⁻¹`. Then
  `3 d_col(R_{1,top}) + s_Q ≤ 2 r_{1Q} + z_{0Q} + d_row(R_{1,top})`.
  The identity: for `B = t B₀ + x B₁ + y B₂`, `R(B) Q(B) = 0` (`MLNC.lem_higher_id`); by `F.form` the `(1, 2)` block of
  `(W R S⁻¹)(S Q T)` is `R_{1,top} Q12NF + R_{2,top} · 0`.
* `dcol_Q2b1L_raw` (stage 2). Put `Q_{2b,1L}(B) = ((U Q₂₁(B) W')` reindexed by `G.eS`, `G.eQ`)`.toBlocks₂₁`, i.e. the
  rows `S_{2b}` and the first `k_R'` columns of `U Q₂₁ W'`. Then
  `3 d_row(Q_{2b,1L}) + s_R' ≤ 2 r_{1R}' + z_{0R}' + d_col(Q_{2b,1L})`.
  The identity: by `G.form` the `(2, 1)` block of `(W₂ R_{2,bot} U⁻¹)(U Q₂₁ W')` is
  `0 · Q_{2a,1L} + R_{2b,bot,2} Q_{2b,1L} = Q12NF'ᵀ Q_{2b,1L}`, so `Q_{2b,1L}ᵀ Q12NF' = 0`.

Neither bound uses the invertibility of `W`, `U`, `W'` or the row-form facts. Those enter only when
`d_col(R_{1,top}) = k_Q` and `d_row(Q_{2b,1L}) = k_R'` are identified.
-/

namespace KDV
namespace L23B

open Matrix Module MLNC SyzGen NF NF.NF23P

variable {K : Type} [Field K]

section Stage1

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- `B ↦ R_{1,top}(B)` is linear. -/
noncomputable def R1topL (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin kt) (XI F.ε F.z0 ⊕ YI F.ε) K where
  toFun B := ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₁
  map_add' X Y := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.add_apply]
    rw [show (X + Y).toBlocks₂₁ = X.toBlocks₂₁ + Y.toBlocks₂₁ from rfl, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' a X := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.smul_apply, RingHom.id_apply]
    rw [show (a • X).toBlocks₂₁ = a • X.toBlocks₂₁ from rfl, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem R1topL_A (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) : R1topL F eW W (Matrix.fromBlocks 1 0 0 0) = 0 := by
  show ((W * (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K).toBlocks₂₁ * F.S⁻¹).reindex
    eW F.eR).toBlocks₁₁ = 0
  rw [Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_zero, Matrix.zero_mul]
  ext i j
  rfl

/-- **Stage 1, the identity**: `R_{1,top}(t B₀ + x B₁ + y B₂) Q12NF(t, x, y) = 0`. -/
theorem R1top_mul_Q12 [Infinite K] (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L)
    (hrk : ∀ B ∈ L, B.rank ≤ r) (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L) (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ}
    (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K) (t x y : K) :
    R1topL F eW W (t • B₀ + x • B₁ + y • B₂) * Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y = 0 := by
  have hB : t • B₀ + x • B₁ + y • B₂ ∈ L :=
    L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂)
  have hRQ : (t • B₀ + x • B₁ + y • B₂).toBlocks₂₁ * (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ = 0 := by
    simpa using (MLNC.lem_higher_id K r c b L hA hrk _ hB).2 0
  have e0 : (W * (t • B₀ + x • B₁ + y • B₂).toBlocks₂₁ * F.S⁻¹).reindex eW F.eR *
      (F.S * (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ * F.T).reindex F.eR F.eC = 0 := by
    rw [reindex_mul_reindex]
    have e : W * (t • B₀ + x • B₁ + y • B₂).toBlocks₂₁ * F.S⁻¹ *
        (F.S * (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ * F.T) = 0 := by
      calc _ = W * (t • B₀ + x • B₁ + y • B₂).toBlocks₂₁ * (F.S⁻¹ * F.S) *
            (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ * F.T := by simp only [Matrix.mul_assoc]
        _ = W * ((t • B₀ + x • B₁ + y • B₂).toBlocks₂₁ * (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂) * F.T := by
            rw [Matrix.nonsing_inv_mul _ F.hS, Matrix.mul_one, Matrix.mul_assoc W]
        _ = 0 := by rw [hRQ, Matrix.mul_zero, Matrix.zero_mul]
    rw [e]
    ext i j
    rfl
  have e1 := congrArg Matrix.toBlocks₁₂ e0
  rw [blk12_mul, F.form t x y, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_zero,
    add_zero] at e1
  exact e1

/-- **Stage 1, the span bound**: `3 d_col(R_{1,top}) + s_Q ≤ 2 r_{1Q} + z_{0Q} + d_row(R_{1,top})`. -/
theorem drow_R1top_raw [IsAlgClosed K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L)
    (hrk : ∀ B ∈ L, B.rank ≤ r) (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K) :
    3 * finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
        Set.range (((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₁).mulVecLin)) +
      Fintype.card (XI F.ε F.z0) ≤
      2 * Fintype.card (YI F.ε) + F.z0 + finrank K (Submodule.span K
        (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
          Set.range (((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₁)ᵀ.mulVecLin)) :=
  drow_ge_of_lin L h₀ h₁ h₂ hspan F.ε F.z0 F.n F.hε F.P₁ F.P₂ F.QQ₁ F.QQ₂ (R1topL F eW W) (R1topL_A F eW W)
    (R1top_mul_Q12 hA hrk h₀ h₁ h₂ F eW W)

end Stage1

section Stage2

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- `B ↦ Q_{2b,1L}(B)ᵀ` is linear. -/
noncomputable def Q2b1LT (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''}
    {W : Matrix (Fin c) (Fin c) K} {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (G : NF23 L F eW W B₀' B₁' B₂') :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin G.kR) (XI G.ε G.z0 ⊕ YI G.ε) K where
  toFun B := (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁)ᵀ
  map_add' X Y := by
    rw [show Q21NF F (X + Y) = Q21NF F X + Q21NF F Y from map_add (Q2L F) X Y, Matrix.mul_add, Matrix.add_mul]
    ext i j
    rfl
  map_smul' a X := by
    rw [show Q21NF F (a • X) = a • Q21NF F X from map_smul (Q2L F) a X, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    rfl

theorem Q2b1LT_A (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''}
    {W : Matrix (Fin c) (Fin c) K} {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (G : NF23 L F eW W B₀' B₁' B₂') : Q2b1LT F G (Matrix.fromBlocks 1 0 0 0) = 0 := by
  show (((G.U * Q21NF F (Matrix.fromBlocks 1 0 0 0) * G.W').reindex G.eS G.eQ).toBlocks₂₁)ᵀ = 0
  rw [Q2_A, Matrix.mul_zero, Matrix.zero_mul]
  ext i j
  rfl

/-- **Stage 2, the identity**: `Q_{2b,1L}(t B₀' + x B₁' + y B₂')ᵀ Q12NF'(t, x, y) = 0`. -/
theorem Q2b1LT_mul_Q12 (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) (hRQ2 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0)
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (h₀ : B₀' ∈ L) (h₁ : B₁' ∈ L) (h₂ : B₂' ∈ L)
    (G : NF23 L F eW W B₀' B₁' B₂') (t x y : K) :
    Q2b1LT F G (t • B₀' + x • B₁' + y • B₂') * Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ t x y = 0 := by
  have hB : t • B₀' + x • B₁' + y • B₂' ∈ L :=
    L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂)
  have e0 : (G.W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * G.U⁻¹).reindex G.eR G.eS *
      (G.U * Q21NF F (t • B₀' + x • B₁' + y • B₂') * G.W').reindex G.eS G.eQ = 0 := by
    rw [reindex_mul_reindex]
    have e : G.W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * G.U⁻¹ *
        (G.U * Q21NF F (t • B₀' + x • B₁' + y • B₂') * G.W') = 0 := by
      calc _ = G.W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * (G.U⁻¹ * G.U) *
            Q21NF F (t • B₀' + x • B₁' + y • B₂') * G.W' := by simp only [Matrix.mul_assoc]
        _ = G.W₂ * (R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * Q21NF F (t • B₀' + x • B₁' + y • B₂')) *
            G.W' := by rw [Matrix.nonsing_inv_mul _ G.hU, Matrix.mul_one, Matrix.mul_assoc G.W₂]
        _ = 0 := by rw [hRQ2 _ hB, Matrix.mul_zero, Matrix.zero_mul]
    rw [e]
    ext i j
    rfl
  rw [G.form t x y, ← Matrix.fromBlocks_toBlocks ((G.U * Q21NF F (t • B₀' + x • B₁' + y • B₂') * G.W').reindex
    G.eS G.eQ), Matrix.fromBlocks_multiply] at e0
  have e1 := congrArg Matrix.toBlocks₂₁ e0
  rw [Matrix.toBlocks_fromBlocks₂₁, Matrix.zero_mul, zero_add] at e1
  have e2 := congrArg Matrix.transpose e1
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at e2
  exact e2

/-- **Stage 2, the span bound**: `3 d_row(Q_{2b,1L}) + s_R' ≤ 2 r_{1R}' + z_{0R}' + d_col(Q_{2b,1L})`. -/
theorem dcol_Q2b1L_raw [IsAlgClosed K] (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) (hRQ2 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0)
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (h₀ : B₀' ∈ L) (h₁ : B₁' ∈ L) (h₂ : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (G : NF23 L F eW W B₀' B₁' B₂') :
    3 * finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
        Set.range (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁)ᵀ.mulVecLin)) +
      Fintype.card (XI G.ε G.z0) ≤
      2 * Fintype.card (YI G.ε) + G.z0 + finrank K (Submodule.span K
        (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
          Set.range (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁).mulVecLin)) := by
  have h := drow_ge_of_lin L h₀ h₁ h₂ hspan G.ε G.z0 G.n G.hε G.P₁ G.P₂ G.QQ₁ G.QQ₂ (Q2b1LT F G) (Q2b1LT_A F G)
    (Q2b1LT_mul_Q12 F eW W hRQ2 h₀ h₁ h₂ G)
  have e : Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (Q2b1LT F G B)ᵀ.mulVecLin) = Submodule.span K
        (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
          Set.range (((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toBlocks₂₁).mulVecLin) := by
    rfl
  rw [e] at h
  exact h

end Stage2

end L23B
end KDV
