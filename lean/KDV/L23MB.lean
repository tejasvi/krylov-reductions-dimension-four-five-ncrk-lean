import KDV.L23MA

/-!
# Lemma 2.2(3): the residual matrix `ℳ` in normal-form coordinates

Fix a normal form `F` of Lemma 2.2(1). In its coordinates `P(B)` (`PNF`), `Q(B)` (`QNF`) and `R(B)` (`RNF`) satisfy
`R Q = 0` and `R P Q = 0` (`nf_ident`, from Lemma 3.1(1) of [Tom26c]), and `Q = (Q₁₁ Q₁₂; Q₂₁ 0)` on `L` with
`Q₁₂ = Q12NF(t, x, y)` (`QNF_form`).

* `res_crk`: at a common generic point of `ℳ`, `R` and `Q₁₂`, `rank ℳ + rank R + rank Q₁₂ ≤ r + rank R₁`
  (`rank_residual_le'`), with `rank Q₁₂ ≥ s*` and `rank R₁ ≤ k_t`.
* `res_dcol`: `d^col(ℳ) ≥ d^col(Q₂₁) + d^col(R₁)` (`ResTilde.colDim_blocks_le`), `d^col(R₁) = k_t`, and
  `d_Q ≤ p_Q* + d^col(Q₂₁)` (the rows of `S Q T` outside `S₂` are the `p_Q*` rows of `S₁`).
* `res_N`: with row coordinates `W`: `N ≤ ncrk(R)` (Lemma 3.1(2) of [Tom26c]), `ncrk(R) ≤ k_t + ncrk(R_{2,bot})`
  (cover the `k_t` top rows of `W R S⁻¹`), `2 ncrk(R_{2,bot}) ≤ 3 crk(R_{2,bot})` ([Tom26c, Theorem 1.4(2)]),
  `ncrk(R_{2,bot}) ≤ r − p_Q*`, and `k_t + crk(R_{2,bot}) ≤ r_R` (`rank_fromBlocks_ge` at a common generic point).
-/

namespace KDV
namespace L23M

open Matrix Module MLNC NF SyzGen

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- `Q(B)` in the coordinates of `F`: `S Q(B) T`. -/
noncomputable def QNF (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') (Fin F.q ⊕ (XI F.ε F.z0 ⊕ Fin F.n)) K :=
  (F.S * B.toBlocks₁₂ * F.T).reindex F.eR F.eC

/-- `R(B)` in the coordinates of `F`: `R(B) S⁻¹`. -/
noncomputable def RNF (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (Fin c) ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K :=
  (B.toBlocks₂₁ * F.S⁻¹).reindex (Equiv.refl _) F.eR

theorem reindex_mul_reindex {l m n o p q : Type} [Fintype m] [Fintype p] (A : Matrix l m K) (B : Matrix m n K)
    (e₁ : l ≃ o) (e₂ : m ≃ p) (e₃ : n ≃ q) : A.reindex e₁ e₂ * B.reindex e₂ e₃ = (A * B).reindex e₁ e₃ := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- `R Q = 0` and `R P Q = 0` in the coordinates of `F`. -/
theorem nf_ident [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (F : NF22 L B₀ B₁ B₂) {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    RNF F B * QNF F B = 0 ∧ RNF F B * PNF F B * QNF F B = 0 := by
  have hHI := MLNC.lem_higher_id K r c b L hA hrk B hB
  have hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := by simpa using hHI.2 0
  have hRPQ : B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := by simpa using hHI.2 1
  constructor
  · rw [RNF, QNF, reindex_mul_reindex]
    have e : B.toBlocks₂₁ * F.S⁻¹ * (F.S * B.toBlocks₁₂ * F.T) = B.toBlocks₂₁ * B.toBlocks₁₂ * F.T := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ F.hS]
    rw [e, hRQ, Matrix.zero_mul]
    rfl
  · rw [RNF, PNF, QNF, reindex_mul_reindex, reindex_mul_reindex]
    have e : B.toBlocks₂₁ * F.S⁻¹ * (F.S * B.toBlocks₁₁ * F.S⁻¹) * (F.S * B.toBlocks₁₂ * F.T) =
        B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ * F.T := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ F.hS]
    rw [e, hRPQ, Matrix.zero_mul]
    rfl

/-- On `L`, `Q(B)` has the normal form of `F` at some coordinates `(t, x, y)`. -/
theorem QNF_form (F : NF22 L B₀ B₁ B₂)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    ∃ t x y : K, QNF F B = Matrix.fromBlocks (Syz.SEP.lin3 F.Q11 t x y)
      (Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y) (Syz.SEP.lin3 F.Q21 t x y) 0 := by
  obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
  refine ⟨t, x, y, ?_⟩
  have e : (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ +
      y • B₂).toBlocks₁₂ = (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ := by
    ext i j
    simp [Matrix.toBlocks₁₂]
  rw [QNF, e, F.form t x y]

theorem QNF_22 (F : NF22 L B₀ B₁ B₂)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) : (QNF F B).toBlocks₂₂ = 0 := by
  obtain ⟨t, x, y, e⟩ := QNF_form F hspan hB
  rw [e, Matrix.toBlocks_fromBlocks₂₂]

/-! ### Linear versions -/

/-- `B ↦ Q₁₂(B)`. -/
noncomputable def Q12L (F : NF22 L B₀ B₁ B₂) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (XI F.ε F.z0 ⊕ YI F.ε) (XI F.ε F.z0 ⊕ Fin F.n) K :=
  tb₁₂L ∘ₗ reindexL F.eR F.eC ∘ₗ sandL F.S F.T ∘ₗ tb₁₂L

/-- `B ↦ R₁(B)`. -/
noncomputable def R1L (F : NF22 L B₀ B₁ B₂) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin c) (XI F.ε F.z0 ⊕ YI F.ε) K :=
  toCols₁L ∘ₗ reindexL (Equiv.refl _) F.eR ∘ₗ mulRL F.S⁻¹ ∘ₗ tb₂₁L

/-- `B ↦ ℳ(B)`. -/
noncomputable def resL (F : NF22 L B₀ B₁ B₂) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin F.p' ⊕ Fin c) ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.q) K :=
  fb3L (tb₂₁L ∘ₗ reindexL F.eR F.eR ∘ₗ sandL F.S F.S⁻¹ ∘ₗ tb₁₁L)
    (tb₂₁L ∘ₗ reindexL F.eR F.eC ∘ₗ sandL F.S F.T ∘ₗ tb₁₂L) (R1L F)

theorem Q12L_apply (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Q12L F B = (QNF F B).toBlocks₁₂ := rfl

theorem R1L_apply (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : R1L F B = R1NF F B := rfl

theorem resL_apply (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    resL F B = resNF F B := rfl

/-- `s* ≤ crk(Q₁₂)` (the maximum of `rank Q12NF` is attained in `L`). -/
theorem card_XI_le_crk12 (F : NF22 L B₀ B₁ B₂) (hB₀ : B₀ ∈ L) (hB₁ : B₁ ∈ L) (hB₂ : B₂ ∈ L) :
    Fintype.card (XI F.ε F.z0) ≤ crkL L (Q12L F) := by
  have hbdd : BddAbove (Set.range fun v : Fin 3 → K =>
      (Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ (v 0) (v 1) (v 2)).rank) :=
    ⟨Fintype.card (XI F.ε F.z0 ⊕ Fin F.n), by rintro _ ⟨v, rfl⟩; exact Matrix.rank_le_card_width _⟩
  obtain ⟨v, hv⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  rw [F.crk12] at hv
  have hv' : (Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ (v 0) (v 1) (v 2)).rank = Fintype.card (XI F.ε F.z0) := hv
  have hBv : v 0 • B₀ + v 1 • B₁ + v 2 • B₂ ∈ L :=
    L.add_mem (L.add_mem (L.smul_mem _ hB₀) (L.smul_mem _ hB₁)) (L.smul_mem _ hB₂)
  have e : Q12L F (v 0 • B₀ + v 1 • B₁ + v 2 • B₂) = Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ (v 0) (v 1) (v 2) := by
    rw [Q12L_apply, QNF, F.form, Matrix.toBlocks_fromBlocks₁₂]
  rw [← hv', ← e]
  exact rank_le_crkL _ hBv

/-! ### `crk(ℳ)` -/

/-- The pointwise residual bound `rank ℳ + rank R + rank Q₁₂ ≤ r + rank R₁`. -/
theorem rank_res_le [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    (resNF F B).rank + B.toBlocks₂₁.rank + (Q12L F B).rank ≤ r + (R1NF F B).rank := by
  obtain ⟨hRQ, hRPQ⟩ := nf_ident hA hrk F hB
  have h22 := QNF_22 F hspan hB
  set Q := QNF F B with hQ
  set P := PNF F B with hP
  set R := RNF F B with hR
  have eR : R = Matrix.fromCols R.toCols₁ R.toCols₂ := (Matrix.fromCols_toCols R).symm
  have eQ : Q = Matrix.fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ 0 := by
    rw [← h22, Matrix.fromBlocks_toBlocks]
  have eP : P = Matrix.fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks P).symm
  rw [eR, eQ, Matrix.fromCols_mul_fromBlocks] at hRQ
  rw [eR, eP, eQ, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromBlocks] at hRPQ
  obtain ⟨h3, h1'⟩ := Matrix.fromCols_inj (hRQ.trans Matrix.fromCols_zero.symm)
  have h1 : R.toCols₁ * Q.toBlocks₁₂ = 0 := by
    rw [Matrix.mul_zero, add_zero] at h1'
    exact h1'
  obtain ⟨-, h2'⟩ := Matrix.fromCols_inj (hRPQ.trans Matrix.fromCols_zero.symm)
  have h2 : R.toCols₁ * P.toBlocks₁₁ * Q.toBlocks₁₂ + R.toCols₂ * P.toBlocks₂₁ * Q.toBlocks₁₂ = 0 := by
    rw [Matrix.mul_zero, add_zero, Matrix.add_mul] at h2'
    exact h2'
  have H := rank_residual_le' P.toBlocks₁₁ P.toBlocks₂₁ Q.toBlocks₁₁ Q.toBlocks₂₁ Q.toBlocks₁₂ R.toCols₁ R.toCols₂
    h1 h2 h3
  have eRk : (Matrix.fromCols R.toCols₁ R.toCols₂).rank = B.toBlocks₂₁.rank := by
    rw [← eR, hR, RNF, Matrix.rank_reindex,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ F.hS)]
  have hcard : Fintype.card (Fin F.p') + Fintype.card (XI F.ε F.z0 ⊕ YI F.ε) = r := by
    have := Fintype.card_congr F.eR
    rw [Fintype.card_fin, Fintype.card_sum] at this
    omega
  rw [eRk, hcard] at H
  exact H

/-- **`crk(ℳ) ≤ r − r_R + k_t − s*`**. -/
theorem res_crk [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hB₀ : B₀ ∈ L) (hB₁ : B₁ ∈ L) (hB₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {kt : ℕ} (hkt : crkL L (R1NF F) = kt) :
    (crkL L (resNF F) : ℤ) ≤ r - crkL L (fun B => B.toBlocks₂₁) + kt - Fintype.card (XI F.ε F.z0) := by
  obtain ⟨B, hB, e1, e2, e3⟩ := exists_generic (L := L) (resL F) Residual.blk₂₁ (Q12L F)
  have H := rank_res_le hA hrk hspan F hB
  have hs := card_XI_le_crk12 F hB₀ hB₁ hB₂
  have hR1 : (R1NF F B).rank ≤ kt := by
    rw [← hkt]
    exact rank_le_crkL _ hB
  have e1' : (resNF F B).rank = crkL L (resNF F) := e1
  have e2' : B.toBlocks₂₁.rank = crkL L (fun B => B.toBlocks₂₁) := e2
  omega

/-! ### `d^col(ℳ)` -/

theorem resNF_eq (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    resNF F B = Matrix.fromBlocks (PNF F B).toBlocks₂₁ (Q21NF F B) (R1NF F B) 0 := rfl

/-- **`d^col(ℳ) ≥ d_Q − p_Q* + k_t`**. -/
theorem res_dcol
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {kt : ℕ} (hkt : dcolL L (R1NF F) = kt) :
    (dcolL L (fun B => B.toBlocks₁₂) : ℤ) - (Fintype.card (XI F.ε F.z0) + Fintype.card (YI F.ε)) + kt ≤
      dcolL L (resNF F) := by
  -- `d^col(Q₂₁) + d^col(R₁) ≤ d^col(ℳ)`
  have hblk : dcolL L (Q21NF F) + dcolL L (R1NF F) ≤ dcolL L (resNF F) := by
    have hb := ResTilde.colDim_blocks_le (m₁ := Fin F.p') (m₂ := Fin c) (n₁ := XI F.ε F.z0 ⊕ YI F.ε)
      (n₂ := Fin F.q) (K := K) (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (resNF F)
      (fun B => (PNF F B).toBlocks₂₁) (Q21NF F) (R1NF F) (fun B _ => resNF_eq F B)
    rw [← dcolL_eq, ← dcolL_eq, ← dcolL_eq] at hb
    exact hb
  -- `d_Q ≤ p_Q* + d^col(Q₂₁)`
  have h1 : dcolL L (fun B => B.toBlocks₁₂) ≤ dcolL L (fun B => F.S * B.toBlocks₁₂ * F.T) := by
    have e : dcolL L (fun B => B.toBlocks₁₂) =
        dcolL L (fun B => F.S⁻¹ * (F.S * B.toBlocks₁₂ * F.T) * F.T⁻¹) := by
      refine dcolL_congr fun B _ => ?_
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ F.hT,
        Matrix.nonsing_inv_mul_cancel_left _ _ F.hS]
    rw [e]
    exact dcolL_mul_le _ _ _
  have h2 : dcolL L (fun B => F.S * B.toBlocks₁₂ * F.T) ≤ dcolL L (QNF F) := dcolL_le_reindex F.eR F.eC _
  have h3 := dcolL_le_toRows₂ (L := L) (QNF F)
  have h4 : dcolL L (fun B => (QNF F B).toRows₂) =
      dcolL L (fun B => Matrix.fromCols (Q21NF F B) (0 : Matrix (Fin F.p') (XI F.ε F.z0 ⊕ Fin F.n) K)) := by
    refine dcolL_congr fun B hB => ?_
    rw [← QNF_22 F hspan hB]
    ext i (j | j) <;> rfl
  have h5 := dcolL_fromCols_zero_le (L := L) (n₂ := XI F.ε F.z0 ⊕ Fin F.n) (Q21NF F)
  rw [Fintype.card_sum] at h3
  omega

end L23M
end KDV
