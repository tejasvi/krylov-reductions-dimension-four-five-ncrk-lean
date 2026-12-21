import KDV.NF22D

/-!
# Lemma 2.2(1) for every spanning triple: the normal form in general coordinates

For a normalization with `w₀ = (Q, R)(B₀)` and coordinates `(Q, R)(Bᵢ) = αᵢ w₀ + βᵢ w₁ + γᵢ w₂`, the terminal form
`M(t', x', y')` at `t' = t + α₁ x + α₂ y`, `x' = β₁ x + β₂ y`, `y' = γ₁ x + γ₂ y` is `Q12NF` with
`P_i = αᵢ I + βᵢ P*₁ + γᵢ P*₂`, `Q_{Q,i} = βᵢ Q*₁ + γᵢ Q*₂`, provided `βᵢ L_x + γᵢ L_y` returns the padded pencil
(`Mt_coords`); this holds when `w₂ = 0`, since then `L_y = 0` and there are no blocks `L_ε` (`yi_empty`).
`mkNF22gen` assembles the normal form `NF22`.
-/

namespace KDV.NF22

open Matrix Module MLNC StageN Krylov

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

section Mk

variable (N : Norm (L.map (Params.pr1 K r c b))) (T : KrylovTerminal N.setup)

/-- With `w₂ = 0` there are no blocks `L_ε`. -/
theorem yi_empty (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0) (hw2 : N.w₂ = 0) : IsEmpty (SyzGen.YI T.ε) := by
  have h := N.fst_mul_Fb_lin T hS 0 0 1
  rw [hw2, zero_smul, zero_smul, smul_zero, add_zero, add_zero, Prod.fst_zero, Matrix.zero_mul] at h
  have hM : Mt T 0 0 1 = 0 := by
    have h' := congrArg (fun M => (T.Λ.submatrix id N.er * N.U₁) * M) h
    simp only [Matrix.mul_zero] at h'
    rw [← Matrix.mul_assoc, leftInv_Fr N T, Matrix.one_mul] at h'
    exact h'.symm
  have hL := congrArg Matrix.toBlocks₂₁ hM
  rw [Mt, Matrix.toBlocks_fromBlocks₂₁, zero_smul, one_smul, zero_add] at hL
  refine ⟨fun ⟨i, j⟩ => ?_⟩
  have := congrFun (congrFun hL ⟨i, j⟩) (Sum.inl ⟨i, ⟨j.val + 1, by omega⟩⟩)
  simp [LpadY, LBy, Matrix.fromCols_apply_inl, Matrix.blockDiagonal'_apply_eq] at this
  exact one_ne_zero this

variable {N T}

theorem pr1_coords {α₁ β₁ γ₁ α₂ β₂ γ₂ : K} (hw0 : N.w₀ = Params.pr1 K r c b B₀)
    (hc1 : Params.pr1 K r c b B₁ = α₁ • N.w₀ + β₁ • N.w₁ + γ₁ • N.w₂)
    (hc2 : Params.pr1 K r c b B₂ = α₂ • N.w₀ + β₂ • N.w₁ + γ₂ • N.w₂) (s t x y : K) :
    Params.pr1 K r c b (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ +
      x • B₁ + y • B₂) = (t + x * α₁ + y * α₂) • N.w₀ + (x * β₁ + y * β₂) • N.w₁ + (x * γ₁ + y * γ₂) • N.w₂ := by
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, pr1_A, hc1, hc2, ← hw0]
  module

theorem Q_mul_Fb_gen {α₁ β₁ γ₁ α₂ β₂ γ₂ : K} (hw0 : N.w₀ = Params.pr1 K r c b B₀)
    (hc1 : Params.pr1 K r c b B₁ = α₁ • N.w₀ + β₁ • N.w₁ + γ₁ • N.w₂)
    (hc2 : Params.pr1 K r c b B₂ = α₂ • N.w₀ + β₂ • N.w₁ + γ₂ • N.w₂) (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0)
    (t x y : K) :
    (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ * N.Fb T =
      N.Fr T * Mt T (t + x * α₁ + y * α₂) (x * β₁ + y * β₂) (x * γ₁ + y * γ₂) := by
  have h := N.fst_mul_Fb_lin T hS (t + x * α₁ + y * α₂) (x * β₁ + y * β₂) (x * γ₁ + y * γ₂)
  rw [← pr1_coords hw0 hc1 hc2 0, zero_smul, zero_add] at h
  exact h

theorem Mt_coords {α₁ β₁ γ₁ α₂ β₂ γ₂ : K}
    (hLX : β₁ • LpadX (K := K) T.ε T.z0 + γ₁ • LpadY (K := K) T.ε T.z0 = LpadX (K := K) T.ε T.z0)
    (hLY : β₂ • LpadX (K := K) T.ε T.z0 + γ₂ • LpadY (K := K) T.ε T.z0 = LpadY (K := K) T.ε T.z0) (t x y : K) :
    Mt T (t + x * α₁ + y * α₂) (x * β₁ + y * β₂) (x * γ₁ + y * γ₂) =
      NF.Q12NF T.ε T.z0 N.b' (α₁ • 1 + β₁ • T.Pst₁ + γ₁ • T.Pst₂) (α₂ • 1 + β₂ • T.Pst₁ + γ₂ • T.Pst₂)
        (β₁ • T.Qst₁ + γ₁ • T.Qst₂) (β₂ • T.Qst₁ + γ₂ • T.Qst₂) t x y := by
  have e : x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0 =
      (x * β₁ + y * β₂) • LpadX (K := K) T.ε T.z0 + (x * γ₁ + y * γ₂) • LpadY (K := K) T.ε T.z0 := by
    calc x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0 =
        x • (β₁ • LpadX (K := K) T.ε T.z0 + γ₁ • LpadY (K := K) T.ε T.z0) +
          y • (β₂ • LpadX (K := K) T.ε T.z0 + γ₂ • LpadY (K := K) T.ε T.z0) := by rw [hLX, hLY]
      _ = _ := by module
  rw [Mt, NF.Q12NF, e]
  congr 1
  · module
  · module

/-- `(L_x x + L_y y)(Q*₁ x + Q*₂ y) = 0`. -/
theorem hLQ_T (x y : K) :
    (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0) * (x • T.Qst₁ + y • T.Qst₂) = 0 := by
  obtain ⟨h1, h2, h3⟩ := T.hLQ
  have h3' : LpadY (K := K) T.ε T.z0 * T.Qst₁ = -(LpadX (K := K) T.ε T.z0 * T.Qst₂) :=
    eq_neg_of_add_eq_zero_right h3
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h1, h2, h3', smul_zero, add_zero,
    zero_add, smul_neg, smul_smul]
  rw [mul_comm y x, neg_add_cancel]

end Mk

end KDV.NF22
