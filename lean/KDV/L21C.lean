import KDV.L21B

/-!
# Lemma 2.1, the residual submatrix itself (`lem21_residual_explicit : stmt_lem21_residual_explicit`)

For an admissible basis change `(S, T, eR, eC)` with `Q = (Q₁₁ Q₁₂; Q₂₁ 0)` on `L`, take the adapted coordinates
`D = L21.mkCoords eR eC hS hT` of the compression `(U₀, V₀)` (`L21.hQ_mk`). On `L`,
`resL21 S T eR eC B = resM D B` with its columns reindexed along `Fin (dim V₀) ≃ Fin p` (`L21.resL21_eq`).
`Residual.residual_explicit` then gives the four properties for `resM D`, and they transfer through the reindexing:
* the dimension (`dim resL21(L) = dim resSpace D L`);
* `ncrk` (`Residual.hasComp_of_reindex`);
* `d^row` (`Residual.finrank_rowSpan_le_reindex`), with `D.p' = p'`, `r = p + p'`;
* `crk` (`Matrix.rank_reindex`, with the common generic point of `Residual.lem_residual`), with `dim V₀ = p`,
  `D.q = q`.
-/

namespace KDV
namespace L21

open Matrix Module MLNC Residual

/-- **Lemma 2.1**, the residual submatrix `(P₂₁ Q₂₁; R₁ 0)` of an admissible basis change. -/
theorem lem21_residual_explicit : stmt_lem21_residual_explicit := by
  intro K _ _ m r c b L hdim hA hrank ncrkLK hN LQ LR rQ rR dR p p' q q' eR eC S T hS hT h22
  have hHI := fun B (hB : B ∈ L) => MLNC.lem_higher_id K r c b L hA hrank B hB
  have hS0 : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 1
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have h := HigherId2.ncrk_reindex_le (L : Set _) (⊤ : Submodule K (Fin r ⊕ Fin b → K))
      (⊥ : Submodule K (Fin r ⊕ Fin c → K)) (by
      intro B hB u _
      have hrk : finrank K (LinearMap.range B.mulVecLin) = 0 := by
        have := hrank B hB
        change finrank K (LinearMap.range B.mulVecLin) ≤ r at this
        omega
      rw [Submodule.finrank_eq_zero] at hrk
      have hu : B *ᵥ u ∈ LinearMap.range B.mulVecLin := ⟨u, rfl⟩
      rwa [hrk] at hu)
    rw [finrank_bot, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin] at h
    have hN' : r + 1 ≤ ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) := hN
    omega
  let D := mkCoords eR eC hS hT
  have hQ' : ∀ B ∈ L, ∀ u ∈ U₀ eC T, B.toBlocks₁₂ *ᵥ u ∈ V₀ eR S := fun B hB => hQ_mk eR eC (h22 B hB)
  obtain ⟨-, hdimM, hcomp, hrow, -, hpt⟩ := residual_explicit L hA hr hS0 hRQ hRPQ hQ' D
  let eCol : Fin (finrank K (V₀ eR S)) ⊕ Fin D.q ≃ Fin p ⊕ Fin q :=
    Equiv.sumCongr (finCongr (finrank_V₀ eR hS)) (Equiv.refl _)
  have hfam : ∀ B ∈ L, resL21 S T eR eC B = (resM D B).reindex (Equiv.refl _) eCol :=
    fun B hB => resL21_eq eR eC hS hT B (hS0 B hB)
  -- the family as the image of the residual space
  have himg : (fun B => resL21 S T eR eC B) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) =
      (Matrix.reindex (Equiv.refl (Fin D.p' ⊕ Fin c)) eCol) ''
        (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K)) := by
    rw [resSpace, Submodule.map_coe, Set.image_image]
    exact Set.image_congr fun B hB => hfam B hB
  have hp' : r = p + p' := card_eq_sum eR
  have hfV : finrank K (V₀ eR S) = p := finrank_V₀ eR hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `dim ℳ(L) ≤ m − 1`
    have e : NF.dimL L (resL21 S T eR eC) ≤ finrank K (resSpace D L) := by
      unfold NF.dimL
      rw [himg]
      calc finrank K (Submodule.span K ((Matrix.reindex (Equiv.refl (Fin D.p' ⊕ Fin c)) eCol) ''
            (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K))))
          ≤ finrank K ((resSpace D L).map
              (Matrix.reindexLinearEquiv K K (Equiv.refl (Fin D.p' ⊕ Fin c)) eCol).toLinearMap) :=
            Submodule.finrank_mono (Submodule.span_le.mpr (by
              rintro _ ⟨y, hy, rfl⟩
              exact Submodule.mem_map_of_mem hy))
        _ ≤ finrank K (resSpace D L) := Submodule.finrank_map_le _ _
    omega
  · -- `ncrk(ℳ) ≥ N`
    have hc := Popcount.hasComp_ncrk ((fun B => (resL21 S T eR eC B).reindex (Fintype.equivFin _)
      (Fintype.equivFin _)) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
    have hset : (fun B => (resL21 S T eR eC B).reindex (Fintype.equivFin (Fin p' ⊕ Fin c))
        (Fintype.equivFin (Fin p ⊕ Fin q))) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) =
        (Matrix.reindex ((Equiv.refl (Fin D.p' ⊕ Fin c)).trans (Fintype.equivFin _))
          (eCol.trans (Fintype.equivFin _))) ''
            (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K)) := by
      rw [resSpace, Submodule.map_coe, Set.image_image]
      refine Set.image_congr fun B hB => ?_
      rw [hfam B hB]
      ext i j
      rfl
    rw [hset] at hc
    have h := hcomp _ (hasComp_of_reindex _ _ _ hc)
    rw [← hset] at h
    have hN' : r + 1 ≤ ncrkLK := hN
    change ncrkLK ≤ r + NF.ncrkL L (resL21 S T eR eC) at h
    omega
  · -- `d^row(ℳ) ≥ d_R + p_Q − r`
    have h1' : finrank K (rowSpan (resSpace D L :
        Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K))) ≤
        NF.drowL L (resL21 S T eR eC) := by
      have h1 := finrank_rowSpan_le_reindex (Equiv.refl (Fin D.p' ⊕ Fin c)) eCol
        (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K))
      refine le_trans h1 (le_of_eq ?_)
      unfold NF.drowL rowSpan
      refine congrArg (fun s => finrank K (Submodule.span K s)) ?_
      ext x
      constructor
      · intro hx
        obtain ⟨X, hX, hxX⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨Y, hY, rfl⟩ := hX
        obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hY
        refine Set.mem_iUnion₂.mpr ⟨B, hB, ?_⟩
        rw [hfam B hB]
        exact hxX
      · intro hx
        obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hx
        rw [hfam B hB] at hxB
        exact Set.mem_iUnion₂.mpr ⟨_, ⟨resLin D B, Submodule.mem_map_of_mem hB, rfl⟩, hxB⟩
    have h2 : dR ≤ finrank K (rowSpan (resSpace D L :
        Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K))) + p' := hrow
    omega
  · -- `crk(ℳ) ≤ r − r_R − 2 r_Q + p_Q + 2 q_Q`
    have hsup : NF.crkL L (resL21 S T eR eC) =
        sSup ((fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K => X.rank) ''
          (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K))) := by
      unfold NF.crkL
      have e1 : (fun B => (resL21 S T eR eC B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) =
          (fun X : Matrix (Fin p' ⊕ Fin c) (Fin p ⊕ Fin q) K => X.rank) ''
            ((fun B => resL21 S T eR eC B) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) := by
        rw [Set.image_image]
      rw [e1, himg]
      exact sSup_rank_reindex _ _ _
    obtain ⟨_, ⟨B₁, hB₁, rfl⟩, hk₁⟩ := Nat.sSup_mem
      (s := (fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K => X.rank) ''
        (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K)))
      ⟨0, 0, zero_mem _, Matrix.rank_zero⟩
      ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
    obtain ⟨_, ⟨B₂, hB₂, rfl⟩, hk₂⟩ := Nat.sSup_mem
      (s := (fun X : Matrix (Fin c) (Fin r) K => X.rank) '' LR)
      ⟨_, _, ⟨_, hA, rfl⟩, rfl⟩
      ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
    obtain ⟨_, ⟨B₃, hB₃, rfl⟩, hk₃⟩ := Nat.sSup_mem
      (s := (fun X : Matrix (Fin r) (Fin b) K => X.rank) '' LQ)
      ⟨_, _, ⟨_, hA, rfl⟩, rfl⟩
      ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
    obtain ⟨B₀, hB₀, g1, g2, g3⟩ := exists_generic3 L (resLin D) blk₂₁ blk₁₂ hB₁ hB₂ hB₃ hk₁.symm.le
      (show rR ≤ (blk₂₁ B₂).rank from hk₂.symm.le) (show rQ ≤ (blk₁₂ B₃).rank from hk₃.symm.le)
    have hB := hpt B₀ hB₀
    change sSup ((fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K => X.rank) ''
      (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K (V₀ eR S)) ⊕ Fin D.q) K))) ≤ (resM D B₀).rank at g1
    change rR ≤ B₀.toBlocks₂₁.rank at g2
    change rQ ≤ B₀.toBlocks₁₂.rank at g3
    have hDq : D.q = q := rfl
    rw [hsup]
    omega

end L21
end KDV
