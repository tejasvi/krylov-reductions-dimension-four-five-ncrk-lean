import KDV.SpecL21
import KDV.Alpha5

/-!
# Lemma 2.1, the two `α`-bounds (`lem21_alpha_Q`, `lem21_alpha_R`)

* `lem21_alpha_Q`: Lemma 2.1 (`lem_residual`) gives a residual space `𝓜` with `dim 𝓜 ≤ m − 1`, `ncrk(𝓜) ≥ N` and
  `crk(𝓜) ≤ r − r_R − 2 r_Q + p_Q + 2 q_Q`. Every member of `𝓜` has rank `≤ crk(𝓜)`, so
  `ncrk(𝓜) ≤ α_K(m − 1) crk(𝓜)` (`Rec.ncrk_le_alpha`), and `α_K(m − 1) ≥ 0`.
* `lem21_alpha_R`: apply `lem21_alpha_Q` to `Lᵀ` (`EightFifths.tr`). It has the same dimension bound, contains `A`, has
  ranks `≤ r`, and `ncrk(L) ≤ ncrk(Lᵀ)` (`Alpha5.ncrkB_le_tr`). Its `Q`-block is `Rᵀ` and its `R`-block is `Qᵀ`, so
  `r_Q` and `r_R` swap. A compression `(U', V')` of `R(L)` (`R U' ⊆ V'`) gives the compression
  `(V'^⊥, U'^⊥)` of `R(L)ᵀ`: for `u ⊥ V'` and `w ∈ U'`, `(Rᵀ u) · w = u · (R w) = 0`. Here
  `dim U'^⊥ = r − dim U' = q_R` and `c − dim V'^⊥ = dim V' = p_R` (`Span1.finrank_perp`).
-/

namespace KDV
namespace L21

open MLNC Matrix Module

/-- **Lemma 2.1**, "Consequently": `N ≤ α_{F̄}(m − 1)(r − r_R − 2 r_Q + p_Q + 2 q_Q)`. -/
theorem lem21_alpha_Q : stmt_lem21_alpha_Q := by
  intro K _ _ m r c b L hdim hA hrank ncrkLK hN LQ LR rQ rR U V hQ
  obtain ⟨c', b', 𝓜, hd𝓜, hn𝓜, -, hc𝓜⟩ := lem_residual K m r c b L hdim hA hrank hN U V hQ
  have hrk : ∀ B ∈ 𝓜, B.rank ≤ sSup ((fun X : Matrix (Fin c') (Fin b') K => X.rank) '' (𝓜 : Set _)) :=
    fun B hB => le_csSup ⟨b', by rintro _ ⟨Y, -, rfl⟩; simpa using Matrix.rank_le_card_width Y⟩ ⟨B, hB, rfl⟩
  have hα := Rec.ncrk_le_alpha 𝓜 (m' := m - 1) (by omega) hrk
  have hα0 := Rec.alpha_nonneg K (m - 1)
  have hX : ((sSup ((fun X : Matrix (Fin c') (Fin b') K => X.rank) '' (𝓜 : Set _)) : ℕ) : ℝ) ≤
      (r : ℝ) - rR - 2 * rQ + finrank K V + 2 * ((b : ℝ) - finrank K U) := by
    exact_mod_cast hc𝓜
  have h1 : ncrkLK - r ≤ ncrkOver K (𝓜 : Set (Matrix (Fin c') (Fin b') K)) := hn𝓜
  have h2 : r + 1 ≤ ncrkLK := hN
  have hN' : (ncrkLK : ℝ) - r ≤ (ncrkOver K (𝓜 : Set (Matrix (Fin c') (Fin b') K)) : ℝ) := by
    have h3 : (ncrkLK : ℝ) - r = ((ncrkLK - r : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]
    rw [h3]
    exact_mod_cast h1
  calc (ncrkLK : ℝ) - r ≤ ncrkOver K (𝓜 : Set (Matrix (Fin c') (Fin b') K)) := hN'
    _ ≤ alphaF K (m - 1) * (sSup ((fun X : Matrix (Fin c') (Fin b') K => X.rank) '' (𝓜 : Set _)) : ℕ) := hα
    _ ≤ _ := mul_le_mul_of_nonneg_left hX hα0

/-- **Lemma 2.1**, "symmetrically": `N ≤ α_{F̄}(m − 1)(r − r_Q − 2 r_R + q_R + 2 p_R)`. -/
theorem lem21_alpha_R : stmt_lem21_alpha_R := by
  intro K _ _ m r c b L hdim hA hrank ncrkLK hN LQ LR rQ rR U' V' hR
  have hdimT : finrank K (EightFifths.tr L) ≤ m := (Submodule.finrank_map_le _ _).trans hdim
  have hAT := Alpha5.tr_mem L hA
  have hrkT := Alpha5.tr_rank L hrank
  have hle : ncrkLK ≤ EightFifths.ncrkB (EightFifths.tr L) := Alpha5.ncrkB_le_tr L
  have hNT : r + 1 ≤ EightFifths.ncrkB (EightFifths.tr L) := le_trans hN hle
  -- the compression `(V'^⊥, U'^⊥)` of `Rᵀ`
  have hQT : ∀ X ∈ (fun B : Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin c) K => B.toBlocks₁₂) ''
      (EightFifths.tr L : Set _), ∀ u ∈ Span1.perp V', X *ᵥ u ∈ Span1.perp U' := by
    rintro _ ⟨B', hB', rfl⟩ u hu
    obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hB'
    rw [Span1.mem_perp]
    intro w hw
    have hRw : B.toBlocks₂₁ *ᵥ w ∈ V' := hR _ ⟨B, hB, rfl⟩ w hw
    have hu' := (Span1.mem_perp.mp hu) _ hRw
    show ((B.toBlocks₂₁)ᵀ *ᵥ u) ⬝ᵥ w = 0
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    exact hu'
  have h := lem21_alpha_Q K m r b c (EightFifths.tr L) hdimT hAT hrkT hNT (Span1.perp V') (Span1.perp U') hQT
  -- `r_R(Lᵀ) = r_Q(L)` and `r_Q(Lᵀ) = r_R(L)`
  have e1 : sSup ((fun X : Matrix (Fin b) (Fin r) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin c) K => B.toBlocks₂₁) '' (EightFifths.tr L : Set _))) = rQ := by
    show _ = sSup ((fun X : Matrix (Fin r) (Fin b) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)))
    simp only [EightFifths.tr, Submodule.map_coe, Set.image_image]
    congr 1
    refine Set.image_congr fun B _ => ?_
    exact Matrix.rank_transpose (B.toBlocks₁₂)
  have e2 : sSup ((fun X : Matrix (Fin r) (Fin c) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin c) K => B.toBlocks₁₂) '' (EightFifths.tr L : Set _))) = rR := by
    show _ = sSup ((fun X : Matrix (Fin c) (Fin r) K => X.rank) ''
      ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)))
    simp only [EightFifths.tr, Submodule.map_coe, Set.image_image]
    congr 1
    refine Set.image_congr fun B _ => ?_
    exact Matrix.rank_transpose (B.toBlocks₂₁)
  rw [e1, e2] at h
  have hpU := Span1.finrank_perp U'
  have hpV := Span1.finrank_perp V'
  rw [Fintype.card_fin] at hpU hpV
  have hpU' : (finrank K (Span1.perp U') : ℝ) = r - finrank K U' := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hpU
  have hpV' : (c : ℝ) - finrank K (Span1.perp V') = finrank K V' := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast hpV.symm.trans (add_comm _ _)
  rw [hpU', hpV'] at h
  have hle' : (ncrkLK : ℝ) ≤ EightFifths.ncrkB (EightFifths.tr L) := by exact_mod_cast hle
  have h' : (EightFifths.ncrkB (EightFifths.tr L) : ℝ) - r ≤
      alphaF K (m - 1) * ((r : ℝ) - rQ - 2 * rR + ((r : ℝ) - finrank K U') + 2 * finrank K V') := h
  linarith

end L21
end KDV
