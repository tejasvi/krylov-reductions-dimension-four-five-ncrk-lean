import KDV.L23C6C

/-!
# The `z₀`-elimination bound of the second stage: `N − k_Q ≤ r_R' + s_R' − z_{0R}' − k_R'`

The same argument as for the first stage, on `(R_{2,bot}ᵀ, Q₂₁ᵀ)` in the coordinates of a normal form `G`
(Lemma 2.3):

* `(W₂ R_{2,bot} U⁻¹)ᵀ`, with its row blocks swapped, is `(R_{2b,bot,1}ᵀ  Q₁₂'; R_{2a,bot,1}ᵀ  0)` (`G.form`);
* `R_{2,bot} Q₂₁ ≡ 0` and `Q_{2b,1} W' = (Q_{2b,1L} | 0)` give `Q_{2b,1L}ᵀ Q₁₂' ≡ 0`, and `d^row(Q_{2b,1L}) = k_R'`
  (`L23B.drowL_Q2b1L`) rules out a common left kernel of `Q_{2b,1L}ᵀ`;
* so `R_{2,bot}(L)` has a compression of size `q_R'* + s_R' + (s_R' − z_{0R}' − k_R')` (`hasComp_z0`, transposition and
  fixed row and column operations), and `N − k_Q ≤ ncrk(R_{2,bot})` (Lemma 3.1(2) and `L23M.ncrkR_le`).
-/

namespace KDV
namespace L23C6

open Matrix Module MLNC SyzGen NF

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- **The second-stage `z₀`-elimination bound** `N − k_Q ≤ r_R' + s_R' − z_{0R}' − k_R'`. -/
theorem z0_stage2 [IsAlgClosed K] (h2 : H_dim2)
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hRQ2 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0)
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (h₀ : B₀' ∈ L) (h₁ : B₁' ∈ L) (h₂ : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (G : NF23 L F eW W B₀' B₁' B₂') :
    (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r - kt ≤
      (crkL L (R2botNF F eW W) : ℤ) + Fintype.card (XI G.ε G.z0) - G.z0 - G.kR := by
  have hmem : ∀ t x y : K, t • B₀' + x • B₁' + y • B₂' ∈ L := fun t x y =>
    L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂)
  -- the row block `Q_{2b,1L}ᵀ`, linear in `(t, x, y)`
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
  -- no common left kernel
  have hfull : ∀ u : Fin G.kR → K, u ᵥ* (Q2b1LNF G B₀')ᵀ = 0 → u ᵥ* (Q2b1LNF G B₁')ᵀ = 0 →
      u ᵥ* (Q2b1LNF G B₂')ᵀ = 0 → u = 0 := by
    intro u hu0 hu1 hu2
    refine eq_zero_of_dcol (L := L) (fun B => (Q2b1LNF G B)ᵀ)
      (by rw [Fintype.card_fin]; exact (L23B.drowL_Q2b1L F G).ge) u fun B hB => ?_
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    rw [hlinQ, L23M.Q2b1L_A, smul_zero, zero_add, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.vecMul_add, Matrix.vecMul_add,
      Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_smul, hu0, hu1, hu2]
    simp
  -- the compression of `R_{2,bot}(L)`
  let Φ : Matrix (Fin c'') (Fin F.p') K →
      Matrix ((XI G.ε G.z0 ⊕ YI G.ε) ⊕ Fin G.a) (Fin G.q ⊕ (XI G.ε G.z0 ⊕ Fin G.n)) K :=
    fun X => (((G.W₂ * X * G.U⁻¹).reindex G.eR G.eS)ᵀ).reindex (Equiv.sumComm _ _) (Equiv.refl _)
  have hc := hasComp_z0 h2 G.hε hRQ hfull (Φ '' ((L23M.R2bL F eW W : _ → Matrix (Fin c'') (Fin F.p') K) ''
    (L : Set _))) (by
      rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
      refine ⟨(Syz.SEP.lin3 G.R2b1 t x y)ᵀ, (Syz.SEP.lin3 G.R2a1 t x y)ᵀ, t, x, y, ?_⟩
      have e : L23M.R2bL F eW W (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
          t • B₀' + x • B₁' + y • B₂') = R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') := by
        rw [← L23M.R2bL_apply]
        simp only [map_add, map_smul, L23M.R2bL_A, smul_zero, zero_add]
      show (((G.W₂ * L23M.R2bL F eW W _ * G.U⁻¹).reindex G.eR G.eS)ᵀ).reindex (Equiv.sumComm _ _)
        (Equiv.refl _) = _
      rw [e, G.form t x y, Matrix.fromBlocks_transpose, Matrix.transpose_transpose, Matrix.transpose_zero]
      ext (i | i) (j | j) <;> rfl)
  rw [Fintype.card_fin] at hc
  have hT : Popcount.HasComp ((L23M.R2bL F eW W : _ → Matrix (Fin c'') (Fin F.p') K) '' (L : Set _))
      (G.q + Fintype.card (XI G.ε G.z0) + (Fintype.card (Σ i, Fin (G.ε i + 1)) - G.kR)) := by
    refine Popcount.HasComp.of_mul (S' := (fun X => G.W₂.reindex G.eR (Equiv.refl _) * X *
      G.U⁻¹.reindex (Equiv.refl _) G.eS) '' ((L23M.R2bL F eW W : _ → Matrix (Fin c'') (Fin F.p') K) ''
        (L : Set _))) (G.W₂.reindex G.eR (Equiv.refl _)) (G.U⁻¹.reindex (Equiv.refl _) G.eS)
      (G.W₂⁻¹.reindex (Equiv.refl _) G.eR) (G.U.reindex G.eS (Equiv.refl _)) ?_ ?_ (fun X hX => ⟨X, hX, rfl⟩) ?_
    · rw [L23M.reindex_mul_reindex, Matrix.nonsing_inv_mul _ G.hW₂, Matrix.reindex_refl_refl]
    · rw [L23M.reindex_mul_reindex, Matrix.nonsing_inv_mul _ G.hU, Matrix.reindex_refl_refl]
    · refine Span1.hasComp_transpose _ (Residual.hasComp_of_reindex (Equiv.sumComm _ _) (Equiv.refl _) _ ?_)
      refine hasComp_mono_set hc ?_
      rintro _ ⟨_, ⟨_, ⟨X, hX, rfl⟩, rfl⟩, rfl⟩
      refine ⟨X, hX, ?_⟩
      show (((G.W₂ * X * G.U⁻¹).reindex G.eR G.eS)ᵀ).reindex (Equiv.sumComm _ _) (Equiv.refl _) = _
      rw [reindex_sandwich]
  have hn := Popcount.ncrk_le_of_hasComp _ hT
  have hR := L23M.ncrkR_le (F := F) (eW := eW) (W := W) hW hW0
  have hHI := (MLNC.lem_higher_id_2 K r c b L hA hrk).2
  have hmin := min_le_right (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) ''
    (L : Set _))) (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)))
  -- `q_R'* + s_R' = rank R_{2,bot}(B₀') ≤ r_R'`
  have hq := G.hq
  have hcrk : (R2botNF F eW W B₀').rank ≤ crkL L (R2botNF F eW W) := by
    refine le_csSup ⟨F.p', ?_⟩ ⟨B₀', h₀, rfl⟩
    rintro _ ⟨B, -, rfl⟩
    exact (Matrix.rank_le_card_width _).trans (by simp)
  have hcard : Fintype.card (XI G.ε G.z0) = Fintype.card (Σ i, Fin (G.ε i + 1)) + G.z0 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hkR : G.kR ≤ Fintype.card (Σ i, Fin (G.ε i + 1)) := G.kR_le.1.trans card_YI_le
  omega

end L23C6
end KDV
