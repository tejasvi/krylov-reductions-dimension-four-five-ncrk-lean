import KDV.Alpha5

/-!
# Inequalities (vi) and (vii) of the proof of Theorem 1.1(1)

Let `L` be a space of `(r + c) × (r + b)` matrices over an algebraically closed field, `dim L ≤ 4`, all ranks `≤ r`,
containing `diag(I_r, 0)`, with `N = ncrk(L) − r ≥ 1`; write `B = (P Q; R 0)`, `r_Q = crk Q(L)`, `r_R = crk R(L)`,
`d_Q = d_col(Q(L))` and `d_R = d_row(R(L))`.

*(vi)* Lemma 2.1 with the compression `(d_Q, 0)` of `Q(L)` (`V` = the span of the column spaces, `U` = everything)
gives a residual space `𝓜` with `dim 𝓜 ≤ 3`, `ncrk 𝓜 ≥ N`, `d_row(𝓜) ≥ d_R + d_Q − r` and
`crk 𝓜 ≤ r − r_R − 2 r_Q + d_Q`. By [Tom26c, Theorem 1.4(3)], `d_row(𝓜) ≤ 3 (2 crk 𝓜 − ncrk 𝓜)`. Together:
`3N + d_R + 6 r_R + 12 r_Q − 5 d_Q ≤ 7r`.

*(vii)* Apply (vi) to `Lᵀ`: `ncrk(Lᵀ) ≥ ncrk(L)`, `Q(Lᵀ) = R(L)ᵀ`, `R(Lᵀ) = Q(L)ᵀ`, so `r_Q ↔ r_R` and `d_Q ↔ d_R`.
-/

namespace KDV.Ineq

open MLNC Matrix Module KDV.EightFifths KDV.Alpha5

variable {K : Type} [Field K]

/-- **Inequality (vi)**: `3N + d_R + 6 r_R + 12 r_Q − 5 d_Q ≤ 7r`. -/
theorem ineq_vi_of_span3 (h3 : H_span3) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) :
    3 * ((ncrkB L : ℤ) - r) + drow (Rsp L) + 6 * crk (Rsp L) + 12 * crk (Qsp L) - 5 * dcol (Qsp L) ≤ 7 * r := by
  -- Lemma 2.1 with the compression `(d_Q, 0)` of `Q(L)`
  let V : Submodule K (Fin r → K) :=
    Submodule.span K (⋃ X ∈ (Qsp L : Set (Matrix (Fin r) (Fin b) K)), Set.range X.mulVecLin)
  have hUV : ∀ X ∈ (Qsp L : Set (Matrix (Fin r) (Fin b) K)), ∀ u ∈ (⊤ : Submodule K (Fin b → K)),
      X *ᵥ u ∈ V := fun X hX u _ => Submodule.subset_span (Set.mem_biUnion hX ⟨u, rfl⟩)
  obtain ⟨c', b', 𝓜, hd𝓜, hn𝓜, hdr𝓜, hc𝓜⟩ := lem_residual K 4 r c b L hdim hA hrk hN ⊤ V hUV
  have hn𝓜' : ncrkB L - r ≤ ncrkS 𝓜 := hn𝓜
  have hdr𝓜' : (drow (Rsp L) : ℤ) + dcol (Qsp L) - r ≤ drow 𝓜 := hdr𝓜
  have htop : finrank K (⊤ : Submodule K (Fin b → K)) = b := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hc𝓜' : (crk 𝓜 : ℤ) ≤ r - crk (Rsp L) - 2 * crk (Qsp L) + dcol (Qsp L) +
      2 * (b - finrank K (⊤ : Submodule K (Fin b → K))) := hc𝓜
  rw [htop] at hc𝓜'
  -- [Tom26c, Theorem 1.4(3)] for the row spans of `𝓜`
  have hS : (drow 𝓜 : ℤ) ≤ 3 * (2 * crk 𝓜 - ncrkS 𝓜) := (h3 K c' b' 𝓜 (by omega)).2
  omega

/-- **Inequality (vii)**: `3N + d_Q + 6 r_Q + 12 r_R − 5 d_R ≤ 7r`. -/
theorem ineq_vii_of_span3 (h3 : H_span3) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) :
    3 * ((ncrkB L : ℤ) - r) + dcol (Qsp L) + 6 * crk (Qsp L) + 12 * crk (Rsp L) - 5 * drow (Rsp L) ≤ 7 * r := by
  have hdim' : finrank K (tr L) ≤ 4 := (Submodule.finrank_map_le _ _).trans hdim
  have hle := ncrkB_le_tr L
  have h := ineq_vi_of_span3 h3 (tr L) hdim' (tr_mem L hA) (tr_rank L hrk) (by omega)
  rw [crk_Qsp_tr, crk_Rsp_tr, dcol_Qsp_tr, drow_Rsp_tr] at h
  omega

/-- **Inequality (vi)** (`H_dim2` is not needed). -/
theorem ineq_vi (_h2 : H_dim2) (h3 : H_span3) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) :
    3 * ((ncrkB L : ℤ) - r) + drow (Rsp L) + 6 * crk (Rsp L) + 12 * crk (Qsp L) - 5 * dcol (Qsp L) ≤ 7 * r :=
  ineq_vi_of_span3 h3 L hdim hA hrk hN

/-- **Inequality (vii)** (`H_dim2` is not needed). -/
theorem ineq_vii (_h2 : H_dim2) (h3 : H_span3) [IsAlgClosed K] {r c b : ℕ}
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (hdim : finrank K L ≤ 4)
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) :
    3 * ((ncrkB L : ℤ) - r) + dcol (Qsp L) + 6 * crk (Qsp L) + 12 * crk (Rsp L) - 5 * drow (Rsp L) ≤ 7 * r :=
  ineq_vii_of_span3 h3 L hdim hA hrk hN

end KDV.Ineq
