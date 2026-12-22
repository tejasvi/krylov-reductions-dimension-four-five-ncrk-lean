import KDV.P31NFA

/-!
# Proposition 3.1 in normal-form coordinates: the explicit blocks of both stages

In the coordinates of a normal form `F` of Lemma 2.2(1), a row form `W` of Lemma 2.2(3) and a normal form `G` of
Lemma 2.3:

* `stage1`: if `k_Q = r_{1Q}`, then `R_{1,top}(s A + t B₀ + x B₁ + y B₂) = R_b R°(t, x, y)` with `R_b` invertible and
  `R° = (−L(x, y) | t + x B₁ + y B₂)` (`SyzGen.RcircG`), and `R° Q° ≡ 0` (`SyzGen.QcircG`): `R_{1,top} Q₁₂ ≡ 0`
  (`L23M.R1top_Q12`) and `d^col(R_{1,top}) = k_Q` (no common left kernel) feed `P31NF.extract`;
* `stage2`: if `k_R' = r_{1R}'`, then `Q_{2b,1L}(s A + t' B₀' + x' B₁' + y' B₂') = D°(t', x', y') U_bᵀ` with `U_b`
  invertible and `D° = (−L'(x', y')ᵀ; t' + x' D₁ + y' D₂)` (`SyzGen.DcircG`), and `C° D° ≡ 0` for
  `C° = (t' + x' P₁'ᵀ + y' P₂'ᵀ | L'(x', y')ᵀ)` (`SyzGen.CcircG`): the transpose of the same argument for
  `Q_{2b,1L}ᵀ Q₁₂' ≡ 0` and `d^row(Q_{2b,1L}) = k_R'`.
-/

namespace KDV
namespace P31NF

open Matrix Module MLNC SyzGen NF

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- **The first stage**: `R_{1,top} = R_b R°` and `R° Q° ≡ 0` when `k_Q = r_{1Q}`. -/
theorem stage1 [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hdcol : dcolL L (R1NF F) = kt) (hkt : kt = Fintype.card (YI F.ε)) :
    ∃ (Rb : Matrix (Fin kt) (YI F.ε) K) (M : Matrix (YI F.ε) (Fin kt) K) (Bq₁ Bq₂ : Matrix (YI F.ε) (YI F.ε) K),
      M * Rb = 1 ∧ Rb * M = 1 ∧
      (∀ s t x y : K, R1topNF F eW W (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
        t • B₀ + x • B₁ + y • B₂) = Rb * RcircG F.ε F.z0 Bq₁ Bq₂ t x y) ∧
      ∀ t x y : K, RcircG F.ε F.z0 Bq₁ Bq₂ t x y * QcircG F.ε F.z0 F.P₁ F.P₂ t x y = 0 := by
  have hlin : ∀ s t x y : K, R1topNF F eW W (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c)
      (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) = s • R1topNF F eW W (Matrix.fromBlocks 1 0 0 0) +
        (t • R1topNF F eW W B₀ + x • R1topNF F eW W B₁ + y • R1topNF F eW W B₂) := fun s t x y => by
    show L23M.R1topL F eW W _ = s • L23M.R1topL F eW W _ +
      (t • L23M.R1topL F eW W B₀ + x • L23M.R1topL F eW W B₁ + y • L23M.R1topL F eW W B₂)
    simp only [map_add, map_smul]
    abel
  have hlin3 : ∀ t x y : K, R1topNF F eW W (t • B₀ + x • B₁ + y • B₂) =
      t • R1topNF F eW W B₀ + x • R1topNF F eW W B₁ + y • R1topNF F eW W B₂ := fun t x y => by
    have e := hlin 0 t x y
    rw [zero_smul, zero_add, zero_smul, zero_add] at e
    exact e
  have hmem : ∀ t x y : K, t • B₀ + x • B₁ + y • B₂ ∈ L := fun t x y =>
    L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂)
  have hRQ : ∀ t x y : K, (t • R1topNF F eW W B₀ + x • R1topNF F eW W B₁ + y • R1topNF F eW W B₂) *
      Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y = 0 := fun t x y => by
    have e := L23M.R1top_Q12 hA hrk hspan hW0 (hmem t x y)
    rw [hlin3, L23M.QNF, F.form t x y, Matrix.toBlocks_fromBlocks₁₂] at e
    exact e
  have hfull : ∀ u : Fin kt → K, u ᵥ* R1topNF F eW W B₀ = 0 → u ᵥ* R1topNF F eW W B₁ = 0 →
      u ᵥ* R1topNF F eW W B₂ = 0 → u = 0 := by
    intro u hu0 hu1 hu2
    refine L23C6.eq_zero_of_dcol (L := L) (R1topNF F eW W)
      (by rw [Fintype.card_fin, L23B.dcolL_R1top F eW W hW hW0 hdcol]) u fun B hB => ?_
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    rw [hlin, L23M.R1top_A, smul_zero, zero_add, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul,
      Matrix.vecMul_smul, Matrix.vecMul_smul, hu0, hu1, hu2]
    simp
  obtain ⟨Rb, M, Bq₁, Bq₂, hMRb, hRbM, hexp, hRQc⟩ :=
    extract F.hε hRQ hfull (by rw [Fintype.card_fin, hkt])
  refine ⟨Rb, M, Bq₁, Bq₂, hMRb, hRbM, fun s t x y => ?_, hRQc⟩
  rw [hlin, L23M.R1top_A, smul_zero, zero_add, hexp]

/-- **The second stage**: `Q_{2b,1L} = D° U_bᵀ` and `C° D° ≡ 0` when `k_R' = r_{1R}'`. -/
theorem stage2 [Infinite K]
    (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''} {W : Matrix (Fin c) (Fin c) K}
    (hRQ2 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0)
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (h₀ : B₀' ∈ L) (h₁ : B₁' ∈ L) (h₂ : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (G : NF23 L F eW W B₀' B₁' B₂') (hkR : G.kR = Fintype.card (YI G.ε)) :
    ∃ (Ub : Matrix (Fin G.kR) (YI G.ε) K) (Nb : Matrix (YI G.ε) (Fin G.kR) K) (D₁ D₂ : Matrix (YI G.ε) (YI G.ε) K),
      Nb * Ub = 1 ∧ Ub * Nb = 1 ∧
      (∀ s t x y : K, Q2b1LNF G (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
        t • B₀' + x • B₁' + y • B₂') = DcircG G.ε G.z0 D₁ D₂ t x y * Ubᵀ) ∧
      ∀ t x y : K, CcircG G.ε G.z0 G.P₁ᵀ G.P₂ᵀ t x y * DcircG G.ε G.z0 D₁ D₂ t x y = 0 := by
  have hmem : ∀ t x y : K, t • B₀' + x • B₁' + y • B₂' ∈ L := fun t x y =>
    L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂)
  have hlinQ : ∀ s t x y : K, Q2b1LNF G (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
      t • B₀' + x • B₁' + y • B₂') = s • Q2b1LNF G (Matrix.fromBlocks 1 0 0 0) +
        (t • Q2b1LNF G B₀' + x • Q2b1LNF G B₁' + y • Q2b1LNF G B₂') := fun s t x y => by
    show L23M.Q2b1LL G _ = s • L23M.Q2b1LL G _ +
      (t • L23M.Q2b1LL G B₀' + x • L23M.Q2b1LL G B₁' + y • L23M.Q2b1LL G B₂')
    simp only [map_add, map_smul]
    abel
  have hlin3 : ∀ t x y : K, Q2b1LNF G (t • B₀' + x • B₁' + y • B₂') =
      t • Q2b1LNF G B₀' + x • Q2b1LNF G B₁' + y • Q2b1LNF G B₂' := fun t x y => by
    have e := hlinQ 0 t x y
    rw [zero_smul, zero_add, zero_smul, zero_add] at e
    exact e
  have hRQ : ∀ t x y : K, (t • (Q2b1LNF G B₀')ᵀ + x • (Q2b1LNF G B₁')ᵀ + y • (Q2b1LNF G B₂')ᵀ) *
      Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ t x y = 0 := fun t x y => by
    have e0 : ((G.W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * G.U⁻¹).reindex G.eR G.eS) *
        ((G.U * Q21NF F (t • B₀' + x • B₁' + y • B₂') * G.W').reindex G.eS G.eQ) = 0 := by
      rw [L23M.reindex_mul_reindex]
      have e : G.W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * G.U⁻¹ *
          (G.U * Q21NF F (t • B₀' + x • B₁' + y • B₂') * G.W') =
          G.W₂ * (R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * Q21NF F (t • B₀' + x • B₁' + y • B₂')) * G.W' := by
        simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ G.hU]
      rw [e, hRQ2 _ (hmem t x y), Matrix.mul_zero, Matrix.zero_mul]
      rfl
    rw [G.form t x y, ← Matrix.fromBlocks_toBlocks ((G.U * Q21NF F (t • B₀' + x • B₁' + y • B₂') * G.W').reindex
      G.eS G.eQ), Matrix.fromBlocks_multiply] at e0
    have e1 := congrArg Matrix.toBlocks₂₁ e0
    rw [Matrix.toBlocks_fromBlocks₂₁, Matrix.zero_mul, zero_add] at e1
    have e2 : (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ t x y)ᵀ * Q2b1LNF G (t • B₀' + x • B₁' + y • B₂') = 0 := e1
    have e3 := congrArg Matrix.transpose e2
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero, hlin3, Matrix.transpose_add,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul] at e3
    exact e3
  have hfull : ∀ u : Fin G.kR → K, u ᵥ* (Q2b1LNF G B₀')ᵀ = 0 → u ᵥ* (Q2b1LNF G B₁')ᵀ = 0 →
      u ᵥ* (Q2b1LNF G B₂')ᵀ = 0 → u = 0 := by
    intro u hu0 hu1 hu2
    refine L23C6.eq_zero_of_dcol (L := L) (fun B => (Q2b1LNF G B)ᵀ)
      (by rw [Fintype.card_fin]; exact (L23B.drowL_Q2b1L F G).ge) u fun B hB => ?_
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    rw [hlinQ, L23M.Q2b1L_A, smul_zero, zero_add, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.vecMul_add, Matrix.vecMul_add,
      Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_smul, hu0, hu1, hu2]
    simp
  obtain ⟨Ub, Nb, Bd₁, Bd₂, hNU, hUN, hexp, hRQc⟩ :=
    extract G.hε hRQ hfull (by rw [Fintype.card_fin, hkR])
  refine ⟨Ub, Nb, Bd₁ᵀ, Bd₂ᵀ, hNU, hUN, fun s t x y => ?_, fun t x y => ?_⟩
  · rw [hlinQ, L23M.Q2b1L_A, smul_zero, zero_add, ← RcircG_transpose, ← Matrix.transpose_mul, ← hexp,
      Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose]
  · rw [← QcircG_transpose, ← RcircG_transpose, ← Matrix.transpose_mul, hRQc, Matrix.transpose_zero]

end P31NF
end KDV
