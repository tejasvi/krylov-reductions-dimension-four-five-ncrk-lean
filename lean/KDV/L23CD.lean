import KDV.L23CC

/-!
# Lemmas 2.1 and 2.2(3), the consequences (`stmt_lem22_residual_ext`)

* `ncrkQ_le`: covering the `rank Q(B₀)` columns complementary to `ker Q(B₀)` leaves the family `Q(B)|_{ker Q(B₀)}`,
  of dimension `≤ 2` (it vanishes at `A` and `B₀`), with `ncrk = crk = r_{Q_Q}` by [Tom26c, Theorem 1.4(1)]; so
  `ncrk(Q) ≤ rank Q(B₀) + r_{Q_Q}`.
* `lem22_residual_ext`: `dim ℳ ≤ 3`, `ncrk(ℳ) ≥ N` (`L23C.res_ncrk`); with `crk(ℳ) ≤ r − r_R + k_t − s*`,
  `d^col(ℳ) ≥ d_Q − p* + k_t` (`L23M.res_crk`, `L23M.res_dcol`), `k_t ≤ r₁*` and [Tom26c, Theorem 1.4(2), (3)]
  this gives `2N ≤ 3(r − r_R + k_t − s*) ≤ 3(r − r_R − (s* − r₁*))` and (eq:mstar-col); with
  `N ≤ ncrk(Q) ≤ r_Q + r_{Q_Q}` (Lemma 3.1(2) of [Tom26c]) and `r_{Q_Q} ≤ m₁^{(1)*} + z₀* ≤ s* − r₁*` it gives
  (eq:5N-side).
-/

namespace KDV
namespace L23C

open Matrix Module MLNC NF SyzGen L23M

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- **`ncrk(Q) ≤ rank Q(B₀) + r_{Q_Q}`**. -/
theorem ncrkQ_le [IsAlgClosed K]
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) :
    ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)) ≤
      B₀.toBlocks₁₂.rank + rQQ L B₀ := by
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, -, -, -, -, hV, hE₁, hp⟩ :=
    Residual.exists_adapted (LinearMap.ker B₀.toBlocks₁₂.mulVecLin)
  rw [Fintype.card_fin] at hp
  have hp' : p' = B₀.toBlocks₁₂.rank := by
    have k := LinearMap.finrank_range_add_finrank_ker B₀.toBlocks₁₂.mulVecLin
    rw [Module.finrank_fin_fun] at k
    have e : B₀.toBlocks₁₂.rank = finrank K (LinearMap.range B₀.toBlocks₁₂.mulVecLin) := rfl
    omega
  -- `Q(B₀) E₁ = 0`
  have hg0 : B₀.toBlocks₁₂ * E₁ = 0 := by
    ext i j
    have h := hE₁ (Pi.single j 1)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h
    exact congrFun h i
  -- the family `Q(B) E₁`
  let g : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K]
      Matrix (Fin r) (Fin (finrank K (LinearMap.ker B₀.toBlocks₁₂.mulVecLin))) K :=
    mulRL E₁ ∘ₗ Residual.blk₁₂
  have hgA : g (Matrix.fromBlocks 1 0 0 0) = 0 := by
    show (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K).toBlocks₁₂ * E₁ = 0
    rw [Matrix.toBlocks_fromBlocks₁₂, Matrix.zero_mul]
  have hgB₀ : g B₀ = 0 := hg0
  have hdim : finrank K (L.map g) ≤ 2 := by
    have hle : L.map g ≤ Submodule.span K (Set.range ![g B₁, g B₂]) := by
      rintro _ ⟨B, hB, rfl⟩
      obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
      have e : g (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ +
          y • B₂) = x • g B₁ + y • g B₂ := by
        simp only [map_add, map_smul, hgA, hgB₀, smul_zero, zero_add]
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    exact (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin 2))
  -- `range E₁ = ker Q(B₀)`, so `rank (Q(B) E₁) = dim Q(B)(ker Q(B₀))`
  have hrangeE : LinearMap.range E₁.mulVecLin = (LinearMap.ker B₀.toBlocks₁₂.mulVecLin) := by
    apply le_antisymm
    · rintro _ ⟨α, rfl⟩
      exact hE₁ α
    · intro v hv
      refine ⟨T₁ *ᵥ v, ?_⟩
      show E₁ *ᵥ (T₁ *ᵥ v) = v
      have := congrArg (· *ᵥ v) hE
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hV v hv, Matrix.mulVec_zero, add_zero,
        Matrix.one_mulVec] at this
      exact this
  have hrk : ∀ B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K,
      (g B).rank = finrank K ((LinearMap.ker B₀.toBlocks₁₂.mulVecLin).map B.toBlocks₁₂.mulVecLin) := by
    intro B
    show finrank K (LinearMap.range (B.toBlocks₁₂ * E₁).mulVecLin) = _
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hrangeE]
  -- [Tom26c, Theorem 1.4(1)]
  have h2 := KDV.Dim2.h_dim2_of_kcf KDV.kcf K r (finrank K (LinearMap.ker B₀.toBlocks₁₂.mulVecLin)) (L.map g) hdim
  rw [Submodule.map_coe, Set.image_image] at h2
  have hsup : sSup ((fun B => (g B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = rQQ L B₀ := by
    unfold NF.rQQ
    congr 1
    exact Set.image_congr fun B _ => hrk B
  rw [hsup] at h2
  -- the compression
  have hc1 : Popcount.HasComp ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      B.toBlocks₁₂ * Matrix.fromCols E₂ E₁) '' (L : Set _)) (Fintype.card (Fin p') + rQQ L B₀) := by
    apply hasComp_of_toCols₂
    rw [Set.image_image]
    have hset : (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => (B.toBlocks₁₂ * Matrix.fromCols E₂ E₁).toCols₂) ''
        (L : Set _) = ⇑g '' (L : Set _) := by
      refine Set.image_congr fun B _ => ?_
      rw [Matrix.mul_fromCols, Matrix.toCols₂_fromCols]
      rfl
    rw [hset, ← h2]
    exact Popcount.hasComp_ncrk _
  have hc2 : Popcount.HasComp ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _))
      (Fintype.card (Fin p') + rQQ L B₀) := by
    refine Popcount.HasComp.of_mul 1 (Matrix.fromCols E₂ E₁) 1 (Matrix.fromRows T₂ T₁) (Matrix.one_mul _) ?_
      (S' := (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂ * Matrix.fromCols E₂ E₁) ''
        (L : Set _)) ?_ hc1
    · rw [Matrix.fromCols_mul_fromRows, add_comm, hE]
    · rintro _ ⟨B, hB, rfl⟩
      exact ⟨B, hB, by rw [Matrix.one_mul]⟩
  have h3 := Popcount.ncrk_le_of_hasComp _ hc2
  rw [Fintype.card_fin] at h3
  omega

end L23C

namespace NF

open Matrix Module MLNC SyzGen L23M L23C

/-- **Lemmas 2.1 and 2.2(3)**, the residual matrix and the consequences (`stmt_lem22_residual_ext`). -/
theorem lem22_residual_ext : stmt_lem22_residual_ext := by
  intro K _ _ r c b L hA hrk N B₀ B₁ B₂ hB₀ hB₁ hB₂ hspan F kt c'' eW W _hW _hW0 hkt hdkt
  have hN : N = (EightFifths.ncrkB L : ℤ) - r := rfl
  have hdim : dimL L (resNF F) ≤ 3 := dimL_le_three (resL F) hspan (resL_A F)
  have h1 := res_ncrk hA hrk hspan F
  have h2 := res_crk hA hrk hB₀ hB₁ hB₂ hspan F hkt
  have h3 := res_dcol hspan F hdkt
  have hu : 2 * NF.ncrkL L (resNF F) ≤ 3 * crkL L (resNF F) := transfer_ub (resL F) hdim
  have hs : (dcolL L (resNF F) : ℤ) ≤ 3 * (2 * (crkL L (resNF F) : ℤ) - NF.ncrkL L (resNF F)) ∧
      (drowL L (resNF F) : ℤ) ≤ 3 * (2 * (crkL L (resNF F) : ℤ) - NF.ncrkL L (resNF F)) :=
    transfer_span (resL F) hdim
  obtain ⟨hs1, -⟩ := hs
  have hk := kt_le_r1 hA hrk hB₀ hB₁ hB₂ hspan F hkt
  -- `N ≤ ncrk(Q) ≤ r_Q + r_{Q_Q}`
  have hNQ := (MLNC.lem_higher_id_2 K r c b L hA hrk).2
  have hQ := ncrkQ_le hspan
  have hQmin := min_le_left
    (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)))
    (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)))
  have hB₀Q := rank_le_crkL (L := L) (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) hB₀
  have hncrkB : EightFifths.ncrkB L = ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) := rfl
  -- `r_{Q_Q} ≤ m₁^{(1)*} + z₀* ≤ s* − r₁*`
  have hQQ : rQQ L B₀ ≤ Fintype.card {i // F.ε i = 1} + F.z0 := lem22_rQQ.1 K r c b L B₀ B₁ B₂ F
  have hm := StageE4.m1one_le' F.ε
  have hX : Fintype.card (XI F.ε F.z0) = Fintype.card (YI F.ε) + F.m + F.z0 := StageE4.card_X' F.ε F.z0
  rw [hN]
  refine ⟨hdim, h1, by omega, by omega, by omega, by omega⟩

end NF
end KDV
