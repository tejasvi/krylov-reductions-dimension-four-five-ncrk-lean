import KDV.L23CA

/-!
# Lemmas 2.1 and 2.2(3) for the residual matrix `ℳ`: `dim ℳ ≤ 3`, `ncrk(ℳ) ≥ N`, `k_t ≤ r₁*`

* `resL_A`: `ℳ(A) = 0`, so `dim ℳ ≤ 3` (`L23M.dimL_le_three`).
* `Xfull1_eq`, `res_ncrk`: in the coordinates of `F` (`diag(S, I) B diag(S⁻¹, T)`, reindexed), the residual of the
  compression `(S₁, F^{q*})` is `ℳ` (`L23M.hasComp_res`), so `ncrk(L) ≤ r + ncrk(ℳ)`.
* `kt_le_r1`: `R₁ Q₁₂ = 0` and `crk(Q₁₂) ≥ s*` give `k_t + s* ≤ p* = s* + r₁*` at a common generic point.
-/

namespace KDV
namespace L23C

open Matrix Module MLNC NF SyzGen L23M

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

theorem resL_A (F : NF22 L B₀ B₁ B₂) : resL F (Matrix.fromBlocks 1 0 0 0) = 0 := by
  have e : R1NF F (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) = 0 := by
    rw [R1NF, Matrix.toBlocks_fromBlocks₂₁, Matrix.zero_mul]
    rfl
  rw [resL_apply, resNF, PNF_A, one_toBlocks₂₁, Q21NF_A, e, Matrix.fromBlocks_zero]

/-- `diag(S, I)`. -/
noncomputable def AF (F : NF22 L B₀ B₁ B₂) : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) K := Matrix.fromBlocks F.S 0 0 1

/-- `diag(S⁻¹, T)`. -/
noncomputable def CF (F : NF22 L B₀ B₁ B₂) : Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin b) K :=
  Matrix.fromBlocks F.S⁻¹ 0 0 F.T

/-- The full matrix in the coordinates of `F`. -/
theorem Xfull1_eq (F : NF22 L B₀ B₁ B₂) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (h22 : B.toBlocks₂₂ = 0) :
    Matrix.fromBlocks (PNF F B) (QNF F B) (RNF F B) 0 =
      (AF F * B * CF F).reindex (Equiv.sumCongr F.eR (Equiv.refl _)) (Equiv.sumCongr F.eR F.eC) := by
  have e : AF F * B * CF F =
      Matrix.fromBlocks (F.S * B.toBlocks₁₁ * F.S⁻¹) (F.S * B.toBlocks₁₂ * F.T) (B.toBlocks₂₁ * F.S⁻¹) 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
    rw [AF, CF, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, h22]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul]
  rw [e, reindex_fromBlocks]
  rfl

/-- **`ncrk(ℳ) ≥ N`**. -/
theorem res_ncrk [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) : (EightFifths.ncrkB L : ℤ) - r ≤ NF.ncrkL L (resNF F) := by
  set k := NF.ncrkL L (resNF F)
  have h22 : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (MLNC.lem_higher_id K r c b L hA hrk B hB).1
  have h0 := hasComp_ncrkL L (resNF F)
  have h2 := hasComp_res ((fun B => Matrix.fromBlocks (PNF F B) (QNF F B) (RNF F B) 0) ''
    (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
    (by rintro _ ⟨B, -, rfl⟩; exact Matrix.toBlocks_fromBlocks₂₂ _ _ _ _)
    (by rintro _ ⟨B, hB, rfl⟩; rw [Matrix.toBlocks_fromBlocks₁₂]; exact QNF_22 F hspan hB)
    (k := k) (by rw [Set.image_image]; exact h0)
  have h3 : Popcount.HasComp (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
      (Fintype.card (XI F.ε F.z0 ⊕ YI F.ε) + Fintype.card (Fin F.p') + k) := by
    refine Popcount.HasComp.of_mul (AF F) (CF F) (Matrix.fromBlocks F.S⁻¹ 0 0 1) (Matrix.fromBlocks F.S 0 0 F.T⁻¹)
      ?_ ?_ (S' := (fun B => AF F * B * CF F) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
      (fun B hB => ⟨B, hB, rfl⟩) ?_
    · rw [AF, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.nonsing_inv_mul _ F.hS,
        Matrix.mul_one, Matrix.fromBlocks_one]
    · rw [CF, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.nonsing_inv_mul _ F.hS,
        Matrix.mul_nonsing_inv _ F.hT, Matrix.fromBlocks_one]
    · refine Residual.hasComp_of_reindex (Equiv.sumCongr F.eR (Equiv.refl _)) (Equiv.sumCongr F.eR F.eC) _ ?_
      rw [Set.image_image]
      have hset : (fun B => (AF F * B * CF F).reindex (Equiv.sumCongr F.eR (Equiv.refl _))
          (Equiv.sumCongr F.eR F.eC)) ''
          (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) =
          (fun B => Matrix.fromBlocks (PNF F B) (QNF F B) (RNF F B) 0) '' (L : Set _) :=
        Set.image_congr fun B hB => (Xfull1_eq F B (h22 B hB)).symm
      rw [hset]
      exact h2
  have h4 := ncrkB_le L h3
  have hcard : Fintype.card (XI F.ε F.z0 ⊕ YI F.ε) + Fintype.card (Fin F.p') = r := by
    have := Fintype.card_congr F.eR
    rw [Fintype.card_fin, Fintype.card_sum] at this
    omega
  omega

/-- **`k_t ≤ r₁*`**. -/
theorem kt_le_r1 [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hB₀ : B₀ ∈ L) (hB₁ : B₁ ∈ L) (hB₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {kt : ℕ} (hkt : crkL L (R1NF F) = kt) : kt ≤ Fintype.card (YI F.ε) := by
  obtain ⟨B, hB, e1, e2, -⟩ := exists_generic (L := L) (R1L F) (Q12L F) (Q12L F)
  have hs := card_XI_le_crk12 F hB₀ hB₁ hB₂
  have hRQ : R1NF F B * (QNF F B).toBlocks₁₂ = 0 := by
    have h := (nf_ident hA hrk F hB).1
    have h22 := QNF_22 F hspan hB
    have eR : RNF F B = Matrix.fromCols (RNF F B).toCols₁ (RNF F B).toCols₂ := (Matrix.fromCols_toCols _).symm
    have eQ : QNF F B = Matrix.fromBlocks (QNF F B).toBlocks₁₁ (QNF F B).toBlocks₁₂ (QNF F B).toBlocks₂₁ 0 := by
      rw [← h22, Matrix.fromBlocks_toBlocks]
    rw [eR, eQ, Matrix.fromCols_mul_fromBlocks] at h
    obtain ⟨-, h2⟩ := Matrix.fromCols_inj (h.trans Matrix.fromCols_zero.symm)
    rw [Matrix.mul_zero, add_zero] at h2
    exact h2
  have hsyl := Matrix.rank_mul_ge (R1NF F B) (QNF F B).toBlocks₁₂
  rw [hRQ, Matrix.rank_zero, Fintype.card_sum] at hsyl
  have e1' : (R1NF F B).rank = kt := by
    rw [← hkt]
    exact e1
  have e2' : (QNF F B).toBlocks₁₂.rank = crkL L (Q12L F) := e2
  omega

end L23C
end KDV
