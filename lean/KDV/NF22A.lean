import KDV.SpecNF
import KDV.StageQ
import KDV.ParamsStage

/-!
# Lemma 2.2: normalizing a given spanning triple

For `L` with `A = diag(I_r, 0) ∈ L` and a spanning triple `B₀, B₁, B₂` with `Q(B₀), Q(B₁), Q(B₂)` independent and
`rank Q(B₀) = crk Q(L) ≥ 1`, the pair space `W = {(Q(B), R(B))}` has a normalization (`StageN.Norm`) whose triple is
`(Q(Bᵢ), R(Bᵢ))` (`norm_of_triple`); in particular `(Q, R)(t B₀ + x B₁ + y B₂) = t w₀ + x w₁ + y w₂`.
-/

namespace KDV.NF22

open Matrix Module MLNC StageN

variable {K : Type} [Field K] {r c b : ℕ}

theorem pr1_apply (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Params.pr1 K r c b B = (B.toBlocks₁₂, B.toBlocks₂₁) := rfl

theorem pr1_A : Params.pr1 K r c b (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [pr1_apply, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁]
  rfl

/-- **A normalization with the given triple.** -/
theorem norm_of_triple (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hli : LinearIndependent K ![B₀.toBlocks₁₂, B₁.toBlocks₁₂, B₂.toBlocks₁₂])
    (hmax : ∀ B ∈ L, B.toBlocks₁₂.rank ≤ B₀.toBlocks₁₂.rank) (hpos : 1 ≤ B₀.toBlocks₁₂.rank) :
    ∃ N : Norm (L.map (Params.pr1 K r c b)), N.w₀ = Params.pr1 K r c b B₀ ∧ N.w₁ = Params.pr1 K r c b B₁ ∧
      N.w₂ = Params.pr1 K r c b B₂ ∧ N.rq = B₀.toBlocks₁₂.rank := by
  obtain ⟨ρ₀, c', b', U₁, V₁, er, eb, hU, hV, hNF⟩ := Residual.exists_rect_normal_form B₀.toBlocks₁₂
  have hρ₀ : ρ₀ = B₀.toBlocks₁₂.rank := by
    have h1 : (U₁ * B₀.toBlocks₁₂ * V₁).rank = B₀.toBlocks₁₂.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU]
    rw [hNF, Matrix.rank_submatrix, LBlock.rank_fromBlocks_zero, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  have hsp : ∀ w ∈ L.map (Params.pr1 K r c b), ∃ t x y : K,
      w = t • Params.pr1 K r c b B₀ + x • Params.pr1 K r c b B₁ + y • Params.pr1 K r c b B₂ := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    refine ⟨t, x, y, ?_⟩
    simp only [map_add, map_smul, pr1_A, smul_zero, zero_add]
  have hli' : LinearIndependent K ![Params.pr1 K r c b B₀, Params.pr1 K r c b B₁, Params.pr1 K r c b B₂] := by
    refine LinearIndependent.of_comp (LinearMap.fst K _ _) ?_
    convert hli using 1
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨ρ₀, c', b', er, eb, U₁, V₁, hU, hV, _, _, _, Submodule.mem_map_of_mem h₀, Submodule.mem_map_of_mem h₁,
    Submodule.mem_map_of_mem h₂, hsp, Or.inl hli', hNF, ?_, by omega⟩, rfl, rfl, rfl, hρ₀⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [hρ₀]
  exact hmax B hB

end KDV.NF22
