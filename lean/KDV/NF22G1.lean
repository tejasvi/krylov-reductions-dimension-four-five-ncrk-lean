import KDV.NF22A

/-!
# Lemma 2.2(1) for every spanning triple: the choice of a normalization

`norm_of_pair` builds a normalization with `w₀ = (Q, R)(B₀)` and given `w₁`, `w₂` spanning the pair space with `w₀`.
`exists_coords`: for every spanning triple there is a normalization with `w₀ = (Q, R)(B₀)` and coordinates
`(Q, R)(Bᵢ) = αᵢ w₀ + βᵢ w₁ + γᵢ w₂`, where either `(β, γ)` is the identity or `w₂ = 0`: if the pairs of the triple are
independent take the triple itself; otherwise a relation `a w₀ + b w₁ + c w₂ = 0` with `c ≠ 0` (resp. `c = 0`,
`b ≠ 0`) shows that `w₀, (Q, R)(B₁)` (resp. `w₀, (Q, R)(B₂)`) span the pair space.
-/

namespace KDV.NF22

open Matrix Module MLNC StageN

variable {K : Type} [Field K] {r c b : ℕ}

/-- **A normalization with `w₀ = (Q, R)(B₀)` and given `w₁, w₂`.** -/
theorem norm_of_pair (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (B₀ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (v₁ v₂ : Matrix (Fin r) (Fin b) K × Matrix (Fin c) (Fin r) K)
    (h₀ : B₀ ∈ L) (hv₁ : v₁ ∈ L.map (Params.pr1 K r c b)) (hv₂ : v₂ ∈ L.map (Params.pr1 K r c b))
    (hsp : ∀ w ∈ L.map (Params.pr1 K r c b), ∃ t x y : K, w = t • Params.pr1 K r c b B₀ + x • v₁ + y • v₂)
    (hli : LinearIndependent K ![Params.pr1 K r c b B₀, v₁, v₂] ∨ v₂ = 0)
    (hmax : ∀ B ∈ L, B.toBlocks₁₂.rank ≤ B₀.toBlocks₁₂.rank) (hpos : 1 ≤ B₀.toBlocks₁₂.rank) :
    ∃ N : Norm (L.map (Params.pr1 K r c b)), N.w₀ = Params.pr1 K r c b B₀ ∧ N.w₁ = v₁ ∧ N.w₂ = v₂ ∧
      N.rq = B₀.toBlocks₁₂.rank := by
  obtain ⟨ρ₀, c', b', U₁, V₁, er, eb, hU, hV, hNF⟩ := Residual.exists_rect_normal_form B₀.toBlocks₁₂
  have hρ₀ : ρ₀ = B₀.toBlocks₁₂.rank := by
    have h1 : (U₁ * B₀.toBlocks₁₂ * V₁).rank = B₀.toBlocks₁₂.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU]
    rw [hNF, Matrix.rank_submatrix, LBlock.rank_fromBlocks_zero, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  refine ⟨⟨ρ₀, c', b', er, eb, U₁, V₁, hU, hV, _, _, _, Submodule.mem_map_of_mem h₀, hv₁, hv₂, hsp, hli, hNF, ?_,
    by omega⟩, rfl, rfl, rfl, hρ₀⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [hρ₀]
  exact hmax B hB

theorem pr1_span (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) :
    ∀ w ∈ L.map (Params.pr1 K r c b), ∃ t x y : K,
      w = t • Params.pr1 K r c b B₀ + x • Params.pr1 K r c b B₁ + y • Params.pr1 K r c b B₂ := by
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
  refine ⟨t, x, y, ?_⟩
  simp only [map_add, map_smul, pr1_A, smul_zero, zero_add]

/-- **Coordinates of the triple in a normalization**: either the identity coordinates or `w₂ = 0`. -/
theorem exists_coords (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hmax : ∀ B ∈ L, B.toBlocks₁₂.rank ≤ B₀.toBlocks₁₂.rank) (hpos : 1 ≤ B₀.toBlocks₁₂.rank) :
    ∃ (N : Norm (L.map (Params.pr1 K r c b))) (α₁ β₁ γ₁ α₂ β₂ γ₂ : K), N.w₀ = Params.pr1 K r c b B₀ ∧
      Params.pr1 K r c b B₁ = α₁ • N.w₀ + β₁ • N.w₁ + γ₁ • N.w₂ ∧
      Params.pr1 K r c b B₂ = α₂ • N.w₀ + β₂ • N.w₁ + γ₂ • N.w₂ ∧ N.rq = B₀.toBlocks₁₂.rank ∧
      ((β₁ = 1 ∧ γ₁ = 0 ∧ β₂ = 0 ∧ γ₂ = 1) ∨ N.w₂ = 0) := by
  have hsp3 := pr1_span L hspan
  have hm₁ := Submodule.mem_map_of_mem (f := Params.pr1 K r c b) h₁
  have hm₂ := Submodule.mem_map_of_mem (f := Params.pr1 K r c b) h₂
  have hw0 : Params.pr1 K r c b B₀ ≠ 0 := by
    intro h
    have h' : B₀.toBlocks₁₂ = 0 := congrArg Prod.fst h
    rw [h', Matrix.rank_zero] at hpos
    omega
  by_cases hli : LinearIndependent K ![Params.pr1 K r c b B₀, Params.pr1 K r c b B₁, Params.pr1 K r c b B₂]
  · obtain ⟨N, e0, e1, e2, erq⟩ := norm_of_pair L B₀ _ _ h₀ hm₁ hm₂ hsp3 (Or.inl hli) hmax hpos
    refine ⟨N, 0, 1, 0, 0, 0, 1, e0, ?_, ?_, erq, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · rw [e1]
      module
    · rw [e2]
      module
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, i, hi⟩ := hli
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  by_cases hc : g 2 = 0
  · by_cases hb : g 1 = 0
    · exfalso
      rw [hc, hb, zero_smul, zero_smul, add_zero, add_zero, smul_eq_zero] at hg
      have ha : g 0 = 0 := hg.resolve_right hw0
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · exact hi ha
      · exact hi hb
      · exact hi hc
      · omega
    rw [hc, zero_smul, add_zero] at hg
    have h1 : g 1 • Params.pr1 K r c b B₁ = -(g 0 • Params.pr1 K r c b B₀) := eq_neg_of_add_eq_zero_right hg
    have key : Params.pr1 K r c b B₁ = (-(g 0 / g 1)) • Params.pr1 K r c b B₀ := by
      calc Params.pr1 K r c b B₁ = (g 1)⁻¹ • (g 1 • Params.pr1 K r c b B₁) := by
            rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = _ := by
            rw [h1]
            module
    have hsp : ∀ w ∈ L.map (Params.pr1 K r c b), ∃ t x y : K,
        w = t • Params.pr1 K r c b B₀ + x • Params.pr1 K r c b B₂ + y • (0 : Matrix (Fin r) (Fin b) K ×
          Matrix (Fin c) (Fin r) K) := by
      intro w hw
      obtain ⟨t, x, y, rfl⟩ := hsp3 w hw
      refine ⟨t + x * -(g 0 / g 1), y, 0, ?_⟩
      rw [key]
      module
    obtain ⟨N, e0, e1, e2, erq⟩ := norm_of_pair L B₀ _ _ h₀ hm₂ (Submodule.zero_mem _) hsp (Or.inr rfl) hmax hpos
    refine ⟨N, -(g 0 / g 1), 0, 0, 0, 1, 0, e0, ?_, ?_, erq, Or.inr e2⟩
    · rw [e0, e2, key]
      module
    · rw [e1, e2]
      module
  · have h2 : g 2 • Params.pr1 K r c b B₂ = -(g 0 • Params.pr1 K r c b B₀ + g 1 • Params.pr1 K r c b B₁) :=
      eq_neg_of_add_eq_zero_right hg
    have key : Params.pr1 K r c b B₂ =
        (-(g 0 / g 2)) • Params.pr1 K r c b B₀ + (-(g 1 / g 2)) • Params.pr1 K r c b B₁ := by
      calc Params.pr1 K r c b B₂ = (g 2)⁻¹ • (g 2 • Params.pr1 K r c b B₂) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = _ := by
            rw [h2]
            module
    have hsp : ∀ w ∈ L.map (Params.pr1 K r c b), ∃ t x y : K,
        w = t • Params.pr1 K r c b B₀ + x • Params.pr1 K r c b B₁ + y • (0 : Matrix (Fin r) (Fin b) K ×
          Matrix (Fin c) (Fin r) K) := by
      intro w hw
      obtain ⟨t, x, y, rfl⟩ := hsp3 w hw
      refine ⟨t + y * -(g 0 / g 2), x + y * -(g 1 / g 2), 0, ?_⟩
      rw [key]
      module
    obtain ⟨N, e0, e1, e2, erq⟩ := norm_of_pair L B₀ _ _ h₀ hm₁ (Submodule.zero_mem _) hsp (Or.inr rfl) hmax hpos
    refine ⟨N, 0, 1, 0, -(g 0 / g 2), -(g 1 / g 2), 0, e0, ?_, ?_, erq, Or.inr e2⟩
    · rw [e1, e2]
      module
    · rw [e0, e1, e2, key]
      module

end KDV.NF22
