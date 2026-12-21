import KDV.KrylovX
import KDV.StageFGen

/-!
# Stage items (e)–(g): the `R`-side of a Krylov stage

Let `Q'` be a normalized space with a `Setup` (members `t A + x B₁ + y B₂`) and a terminal configuration
`T : KrylovTerminal S`, and let `R(t, x, y) = t R₀ + x R₁ + y R₂` satisfy `R(t, x, y) Q'(t, x, y) = 0`. Put
`Ξ = (ΞX ⊕ 0 | ΞY)` (the basis of `V`), `s = Σ (ε_i + 1) + z₀`, `r₁ = Σ ε_i` and `k_t = d_col(R Ξ)`.

On the columns `X`, `Q'(t, x, y) (ΞX; 0) = (ΞX; 0)(t + P*(x, y)) + ΞY (x L_x + y L_y)` (`QX`), so with
`A_i = R_i (ΞX; 0)`, `B_i = R_i ΞY` the identity `R Q' (ΞX; 0) = 0` is the hypothesis of the coefficient extraction
(`tcoefG`): `A₀ = 0`, `A₁ = −B₀ L_x`, `A₂ = −B₀ L_y`, and `v B₀ = 0 ⇒ v B₁ = v B₂ = 0`. Hence:

* (e) `k_t ≤ rank B₀ ≤ r₁` and `k_t ≤ rank R₀ Ξ` (`stage_e`);
* (g) `3 k_t + s ≤ 2 r₁ + z₀ + d_row(R Ξ)` (`stage_g`, by `drowG` and the covectors of the padded `L`-form);
* (f) the `z₀`-elimination `ncrk(Q') + z₀ + k_t ≤ r_Q + s` (`stage_f`): on the columns `Z₀ ⊔ Q_Q`,
  `Q' = (ΞX; 0)(t E_z + P*_{·Z₀} | Q*)`, and `R Q' = 0` there gives `B₀ (x L'_x + y L'_y) H(x, y) = 0` for the pencil
  `H = (P*_{Σ',Z₀} | Q*_{Σ'})` on the `L`-rows, so `crk H ≤ (s − z₀) − rank B₀` (the generic `L` has a right inverse);
  `[Tom26c, Theorem 1.4(1)]` gives `ncrk H = crk H`, and covering the `z₀` rows `Z₀` and the `r_Q − z₀` columns
  outside `Z₀ ⊔ Q_Q` gives `ncrk(Q') ≤ r_Q + ncrk H`.
-/

namespace KDV.StageF

open Matrix Module MLNC KDV.Krylov

variable {K : Type} [Field K]


/-! ### The terminal configuration -/

section Krylov

variable {rq c' b' γ : ℕ} {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

/-- `Ξ = (ΞX ⊕ 0 | ΞY)`, the basis of `V`. -/
noncomputable def Xi {S : Setup Q'} (T : KrylovTerminal S) :
    Matrix (Fin rq ⊕ Fin c') (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ (Σ i, Fin (T.ε i))) K :=
  Matrix.fromCols (Matrix.fromRows T.ΞX 0) T.ΞY

/-- The inclusion of the zero columns `Z₀`. -/
noncomputable def Ez {S : Setup Q'} (T : KrylovTerminal S) :
    Matrix ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) (Fin T.z0) K :=
  Matrix.fromRows 0 1

theorem mul_fromRows_zero {s : Type} (B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) (X : Matrix (Fin rq) s K) :
    B * Matrix.fromRows X (0 : Matrix (Fin b') s K) = Matrix.fromRows (B.toBlocks₁₁ * X) (B.toBlocks₂₁ * X) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero]

theorem mul_fromRows_zero_one (B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) :
    B * Matrix.fromRows (0 : Matrix (Fin rq) (Fin b') K) (1 : Matrix (Fin b') (Fin b') K) =
      Matrix.fromRows B.toBlocks₁₂ B.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.mul_zero, zero_add, Matrix.mul_one]

/-- **On the columns `X`**: `Q'(t, x, y) (ΞX; 0) = (ΞX; 0)(t + P*(x, y)) + ΞY (x L_x + y L_y)`. -/
theorem QX (S : Setup Q') (T : KrylovTerminal S) (t x y : K) :
    (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) * Matrix.fromRows T.ΞX (0 : Matrix (Fin b') _ K) =
      Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) * (t • 1 + x • T.Pst₁ + y • T.Pst₂) +
        T.ΞY * (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0) := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, mul_fromRows_zero,
    mul_fromRows_zero, mul_fromRows_zero, T.hX₁, T.hX₂]
  have hA : Matrix.fromRows ((Aq K rq c' b').toBlocks₁₁ * T.ΞX) ((Aq K rq c' b').toBlocks₂₁ * T.ΞX) =
      Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) := by
    simp [Aq]
  rw [hA]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add]
  abel

theorem LpadX_Ez {S : Setup Q'} (T : KrylovTerminal S) : LpadX (K := K) T.ε T.z0 * Ez T = 0 := by
  rw [Ez, LpadX, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem LpadY_Ez {S : Setup Q'} (T : KrylovTerminal S) : LpadY (K := K) T.ε T.z0 * Ez T = 0 := by
  rw [Ez, LpadY, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- The generic padded `L`-form has a right inverse over `K(x, y)`. -/
theorem hL_pad {k : ℕ} (ε : Fin k → ℕ) (z0 : ℕ) :
    ∃ H : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Σ i, Fin (ε i)) (GF K),
      gen (LpadX (K := K) ε z0) (LpadY (K := K) ε z0) * H = 1 := by
  obtain ⟨H₀, hH₀⟩ := exists_rightInv_blockL (K := K) ε
  refine ⟨Matrix.fromRows H₀ 0, ?_⟩
  have e : gen (LpadX (K := K) ε z0) (LpadY (K := K) ε z0) =
      Matrix.fromCols (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))) 0 := by
    rw [← gen_blockDiagonal']
    ext i (j | j) <;> simp [gen, LpadX, LpadY]
  rw [e, Matrix.fromCols_mul_fromRows, hH₀, Matrix.zero_mul, add_zero]

/-- **The coefficient extraction on `X`** (Lemma 2.2(3)). -/
theorem coeffs [Infinite K] (S : Setup Q') (T : KrylovTerminal S) (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K)
    (hR : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) = 0) :
    R₀ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) = 0 ∧
      R₁ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) = -(R₀ * T.ΞY * LpadX (K := K) T.ε T.z0) ∧
      R₂ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) = -(R₀ * T.ΞY * LpadY (K := K) T.ε T.z0) ∧
      ∀ v : Fin γ → K, v ᵥ* (R₀ * T.ΞY) = 0 → v ᵥ* (R₁ * T.ΞY) = 0 ∧ v ᵥ* (R₂ * T.ΞY) = 0 := by
  refine tcoefG (P₁ := T.Pst₁) (P₂ := T.Pst₂) (hL_pad T.ε T.z0) fun t x y => ?_
  have e1 : t • (R₀ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)) +
      x • (R₁ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)) +
      y • (R₂ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)) =
      (t • R₀ + x • R₁ + y • R₂) * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  have e2 : t • (R₀ * T.ΞY) + x • (R₁ * T.ΞY) + y • (R₂ * T.ΞY) = (t • R₀ + x • R₁ + y • R₂) * T.ΞY := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  rw [e1, e2, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, ← QX S T t x y, ← Matrix.mul_assoc, hR,
    Matrix.zero_mul]

theorem RXi_eq {S : Setup Q'} (T : KrylovTerminal S) (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K) (t x y : K) :
    (t • R₀ + x • R₁ + y • R₂) * Xi T = Matrix.fromCols
      (t • (R₀ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)) +
        x • (R₁ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)) +
        y • (R₂ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)))
      (t • (R₀ * T.ΞY) + x • (R₁ * T.ΞY) + y • (R₂ * T.ΞY)) := by
  rw [Xi, Matrix.mul_fromCols]
  congr 1 <;> simp only [Matrix.add_mul, Matrix.smul_mul]

theorem span_RXi {S : Setup Q'} (T : KrylovTerminal S) (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K) :
    Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range ((t • R₀ + x • R₁ + y • R₂) * Xi T).mulVecLin) =
      Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range (Matrix.fromCols
        (t • (R₀ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)) +
          x • (R₁ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)) +
          y • (R₂ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)))
        (t • (R₀ * T.ΞY) + x • (R₁ * T.ΞY) + y • (R₂ * T.ΞY))).mulVecLin) := by
  congr 1
  exact Set.iUnion_congr fun t => Set.iUnion_congr fun x => Set.iUnion_congr fun y => by rw [RXi_eq]

theorem span_RXiT {S : Setup Q'} (T : KrylovTerminal S) (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K) :
    Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range ((t • R₀ + x • R₁ + y • R₂) * Xi T)ᵀ.mulVecLin) =
      Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range (Matrix.fromCols
        (t • (R₀ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)) +
          x • (R₁ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)) +
          y • (R₂ * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K)))
        (t • (R₀ * T.ΞY) + x • (R₁ * T.ΞY) + y • (R₂ * T.ΞY)))ᵀ.mulVecLin) := by
  congr 1
  exact Set.iUnion_congr fun t => Set.iUnion_congr fun x => Set.iUnion_congr fun y => by rw [RXi_eq]

/-- **(e)**: `k_t ≤ rank B₀ ≤ r₁` and `rank B₀ ≤ rank R₀ Ξ`, with `B₀ = R₀ ΞY`. -/
theorem stage_e [Infinite K] (S : Setup Q') (T : KrylovTerminal S) (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K)
    (hR : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) = 0) :
    finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range ((t • R₀ + x • R₁ + y • R₂) * Xi T).mulVecLin)) ≤ (R₀ * T.ΞY).rank ∧
      (R₀ * T.ΞY).rank ≤ Fintype.card (Σ i, Fin (T.ε i)) ∧ (R₀ * T.ΞY).rank ≤ (R₀ * Xi T).rank := by
  obtain ⟨hA₀, hA₁, hA₂, hB⟩ := coeffs S T R₀ R₁ R₂ hR
  refine ⟨?_, Matrix.rank_le_card_width _, ?_⟩
  · rw [span_RXi]
    exact colspanG hA₀ hA₁ hA₂ hB
  · have e : R₀ * T.ΞY = R₀ * Xi T * Matrix.fromRows 0 1 := by
      rw [Xi, Matrix.mul_fromCols, Matrix.fromCols_mul_fromRows, hA₀, Matrix.zero_mul, zero_add, Matrix.mul_one]
    calc (R₀ * T.ΞY).rank = (R₀ * Xi T * Matrix.fromRows 0 1).rank := by rw [← e]
      _ ≤ _ := Matrix.rank_mul_le_left _ _

/-- The covectors `u₁ L_x + u₂ L_y` of the padded `L`-form contain those vanishing on the zero columns. -/
theorem covec_Lpad {k : ℕ} (ε : Fin k → ℕ) (z0 : ℕ) (hε : ∀ i, 1 ≤ ε i) :
    Fintype.card (Σ i, Fin (ε i + 1)) ≤ finrank K (LinearMap.range
      ((LpadX (K := K) ε z0).vecMulLinear.coprod (LpadY (K := K) ε z0).vecMulLinear)) := by
  let ι : ((Σ i, Fin (ε i + 1)) → K) →ₗ[K] ((Σ i, Fin (ε i + 1)) ⊕ Fin z0 → K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  have hι : ∀ w, ι w = Sum.elim w 0 := fun w => by
    funext j
    rcases j with j | j <;> rfl
  have hinj : Function.Injective ι := by
    intro v w hvw
    rw [hι, hι] at hvw
    funext j
    exact congrFun hvw (Sum.inl j)
  have hle : (⊤ : Submodule K ((Σ i, Fin (ε i + 1)) → K)).map ι ≤ LinearMap.range
      ((LpadX (K := K) ε z0).vecMulLinear.coprod (LpadY (K := K) ε z0).vecMulLinear) := by
    rintro _ ⟨w, -, rfl⟩
    obtain ⟨u₁, u₂, hu⟩ := LBlock.block_covec_surj ε hε w
    refine ⟨(u₁, u₂), ?_⟩
    show u₁ ᵥ* LpadX (K := K) ε z0 + u₂ ᵥ* LpadY (K := K) ε z0 = ι w
    rw [hι, LpadX, LpadY, Matrix.vecMul_fromCols, Matrix.vecMul_fromCols, Matrix.vecMul_zero, Matrix.vecMul_zero,
      ← hu]
    funext j
    rcases j with j | j <;> simp
  have h := Submodule.finrank_mono hle
  rw [← (Submodule.equivMapOfInjective ι hinj ⊤).finrank_eq, finrank_top,
    Module.finrank_fintype_fun_eq_card] at h
  exact h

/-- **(g)**: `3 k_t + s ≤ 2 r₁ + z₀ + d_row(R Ξ)`. -/
theorem stage_g [Infinite K] (S : Setup Q') (T : KrylovTerminal S) (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K)
    (hR : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) = 0) :
    3 * finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
        Set.range ((t • R₀ + x • R₁ + y • R₂) * Xi T).mulVecLin)) +
      Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ≤
      2 * Fintype.card (Σ i, Fin (T.ε i)) + T.z0 + finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
        Set.range ((t • R₀ + x • R₁ + y • R₂) * Xi T)ᵀ.mulVecLin)) := by
  obtain ⟨hA₀, hA₁, hA₂, -⟩ := coeffs S T R₀ R₁ R₂ hR
  have he := (stage_e S T R₀ R₁ R₂ hR).1
  have hg := drowG (LpadX (K := K) T.ε T.z0) (LpadY (K := K) T.ε T.z0) (covec_Lpad T.ε T.z0 T.hε)
    (B₁ := R₁ * T.ΞY) (B₂ := R₂ * T.ΞY) hA₀ hA₁ hA₂
  rw [span_RXiT]
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-! ### (f): the `z₀`-elimination -/

/-- The `x`-part of the pencil `H = (P*_{Σ', Z₀} | Q*_{Σ'})` on the `L`-rows. -/
noncomputable def Hx {S : Setup Q'} (T : KrylovTerminal S) :
    Matrix (Σ i, Fin (T.ε i + 1)) (Fin T.z0 ⊕ Fin b') K :=
  (Matrix.fromCols (T.Pst₁ * Ez T) T.Qst₁).submatrix Sum.inl id

/-- The `y`-part of the pencil `H`. -/
noncomputable def Hy {S : Setup Q'} (T : KrylovTerminal S) :
    Matrix (Σ i, Fin (T.ε i + 1)) (Fin T.z0 ⊕ Fin b') K :=
  (Matrix.fromCols (T.Pst₂ * Ez T) T.Qst₂).submatrix Sum.inl id

/-- The columns `Z₀ ⊔ Q_Q` of `Q'`. -/
noncomputable def Phi {S : Setup Q'} (T : KrylovTerminal S) : Matrix (Fin rq ⊕ Fin b') (Fin T.z0 ⊕ Fin b') K :=
  Matrix.fromCols (Matrix.fromRows (T.ΞX * Ez T) 0) (Matrix.fromRows 0 1)

/-- `Q'(t, x, y)` on the columns `Z₀ ⊔ Q_Q`, in the basis `ΞX`. -/
noncomputable def Gp {S : Setup Q'} (T : KrylovTerminal S) (t x y : K) :
    Matrix ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) (Fin T.z0 ⊕ Fin b') K :=
  Matrix.fromCols ((t • 1 + x • T.Pst₁ + y • T.Pst₂) * Ez T) (x • T.Qst₁ + y • T.Qst₂)

theorem BPhi (S : Setup Q') (T : KrylovTerminal S) (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0) (t x y : K) :
    (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) * Phi T =
      Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) * Gp T t x y := by
  have hLEz : (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0) * Ez T = 0 := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, LpadX_Ez, LpadY_Ez, smul_zero, smul_zero, add_zero]
  have h1 : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) * Matrix.fromRows (T.ΞX * Ez T) (0 : Matrix (Fin b') _ K) =
      Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) * ((t • 1 + x • T.Pst₁ + y • T.Pst₂) * Ez T) := by
    have e : Matrix.fromRows (T.ΞX * Ez T) (0 : Matrix (Fin b') _ K) =
        Matrix.fromRows T.ΞX (0 : Matrix (Fin b') _ K) * Ez T := by
      rw [Matrix.fromRows_mul, Matrix.zero_mul]
    rw [e, ← Matrix.mul_assoc, QX S T t x y, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hLEz,
      Matrix.mul_zero, add_zero]
  have h12 : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂ = T.ΞX * (x • T.Qst₁ + y • T.Qst₂) := by
    have e : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂ =
        t • (Aq K rq c' b').toBlocks₁₂ + x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂ := by
      ext i j
      rfl
    rw [e, T.hQ₁, T.hQ₂, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    simp [Aq]
  have h22 : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₂₂ = 0 := by
    have e : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₂₂ =
        t • (Aq K rq c' b').toBlocks₂₂ + x • S.B₁.toBlocks₂₂ + y • S.B₂.toBlocks₂₂ := by
      ext i j
      rfl
    rw [e, hS _ S.hB₁, hS _ S.hB₂]
    simp [Aq]
  have h2 : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) *
      Matrix.fromRows (0 : Matrix (Fin rq) (Fin b') K) (1 : Matrix (Fin b') (Fin b') K) =
      Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) * (x • T.Qst₁ + y • T.Qst₂) := by
    rw [mul_fromRows_zero_one, h12, h22, Matrix.fromRows_mul, Matrix.zero_mul]
  rw [Phi, Matrix.mul_fromCols, h1, h2, Gp, Matrix.mul_fromCols]

theorem Gp_inl {S : Setup Q'} (T : KrylovTerminal S) (t x y : K) :
    (Gp T t x y).submatrix Sum.inl id = x • Hx T + y • Hy T := by
  ext i (j | j) <;> simp [Gp, Hx, Hy, Ez, Matrix.add_mul, Matrix.smul_mul]

theorem F_split {S : Setup Q'} (T : KrylovTerminal S) {n : Type}
    (G : Matrix ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) n K) :
    Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) * G =
      Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) *
          Matrix.fromRows (1 : Matrix (Σ i, Fin (T.ε i + 1)) (Σ i, Fin (T.ε i + 1)) K) 0 * G.submatrix Sum.inl id +
        Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) * Ez T * G.submatrix Sum.inr id := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add]
  congr 1
  rw [Ez, Matrix.fromRows_mul, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.one_mul]
  ext (i | i) j <;> simp

theorem fromCols_zero_mul {l m₁ m₂ n : Type} [Fintype m₁] [Fintype m₂] (M : Matrix l m₁ K)
    (G : Matrix (m₁ ⊕ m₂) n K) : Matrix.fromCols M (0 : Matrix l m₂ K) * G = M * G.submatrix Sum.inl id := by
  conv_lhs => rw [← Matrix.fromRows_toRows G]
  rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
  rfl

/-- **`B₀ (x L'_x + y L'_y) H(x, y) = 0`** with `B₀ = R₀ ΞY` and `L'` the unpadded blocks. -/
theorem key_identity [Infinite K] (S : Setup Q') (T : KrylovTerminal S) (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0)
    (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K)
    (hR : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) = 0) (x y : K) :
    (x • (R₀ * T.ΞY * Matrix.blockDiagonal' fun i => LBx (T.ε i) (K := K)) +
      y • (R₀ * T.ΞY * Matrix.blockDiagonal' fun i => LBy (T.ε i) (K := K))) * (x • Hx T + y • Hy T) = 0 := by
  obtain ⟨-, hA₁, hA₂, -⟩ := coeffs S T R₀ R₁ R₂ hR
  have h0 : (x • R₁ + y • R₂) * (x • S.B₁ + y • S.B₂) = 0 := by simpa using hR 0 x y
  have h1 : (x • R₁ + y • R₂) * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) * Gp T 0 x y = 0 := by
    rw [Matrix.mul_assoc, ← BPhi S T hS 0 x y, ← Matrix.mul_assoc, zero_smul, zero_add, h0, Matrix.zero_mul]
  have h2 : (x • R₁ + y • R₂) * Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) =
      -(R₀ * T.ΞY * (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0)) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hA₁, hA₂, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, smul_neg, smul_neg, neg_add]
  rw [h2, Matrix.neg_mul, neg_eq_zero, Matrix.mul_assoc] at h1
  have h3 : (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0) * Gp T 0 x y =
      (x • (Matrix.blockDiagonal' fun i => LBx (T.ε i) (K := K)) +
        y • (Matrix.blockDiagonal' fun i => LBy (T.ε i) (K := K))) *
        (x • Hx T + y • Hy T) := by
    have e : x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0 =
        Matrix.fromCols (x • (Matrix.blockDiagonal' fun i => LBx (T.ε i) (K := K)) +
          y • (Matrix.blockDiagonal' fun i => LBy (T.ε i) (K := K))) 0 := by
      ext i (j | j) <;> simp [LpadX, LpadY]
    rw [e, fromCols_zero_mul, Gp_inl]
  rw [h3] at h1
  calc (x • (R₀ * T.ΞY * Matrix.blockDiagonal' fun i => LBx (T.ε i) (K := K)) +
        y • (R₀ * T.ΞY * Matrix.blockDiagonal' fun i => LBy (T.ε i) (K := K))) * (x • Hx T + y • Hy T) =
      R₀ * T.ΞY * ((x • (Matrix.blockDiagonal' fun i => LBx (T.ε i) (K := K)) +
        y • (Matrix.blockDiagonal' fun i => LBy (T.ε i) (K := K))) * (x • Hx T + y • Hy T)) := by
        rw [← Matrix.mul_assoc (R₀ * T.ΞY), Matrix.mul_add (R₀ * T.ΞY), Matrix.mul_smul, Matrix.mul_smul]
    _ = 0 := h1

/-- **`rank B₀ + rank H ≤ |Σ'|`** over `K(x, y)`. -/
theorem rank_gen_H [Infinite K] (S : Setup Q') (T : KrylovTerminal S) (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0)
    (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K)
    (hR : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) = 0) :
    (R₀ * T.ΞY).rank + (gen (Hx T) (Hy T)).rank ≤ Fintype.card (Σ i, Fin (T.ε i + 1)) := by
  have hz := TCoef.gen_mul_eq_zero _ _ (Hx T) (Hy T) (key_identity S T hS R₀ R₁ R₂ hR)
  rw [gen_mul_left] at hz
  obtain ⟨H₀, hH₀⟩ := exists_rightInv_blockL (K := K) T.ε
  rw [← gen_blockDiagonal'] at hH₀
  have hsyl := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  have h1 : (R₀ * T.ΞY).rank ≤ ((R₀ * T.ΞY).map (cst K) *
      gen (Matrix.blockDiagonal' fun i => LBx (T.ε i) (K := K))
        (Matrix.blockDiagonal' fun i => LBy (T.ε i) (K := K))).rank := by
    obtain ⟨X, Y, hXY⟩ := HigherId2.exists_mul_mul_eq_one (R₀ * T.ΞY) (le_refl _)
    have e : X.map (cst K) * ((R₀ * T.ΞY).map (cst K) * gen (Matrix.blockDiagonal' fun i => LBx (T.ε i) (K := K))
        (Matrix.blockDiagonal' fun i => LBy (T.ε i) (K := K))) * (H₀ * Y.map (cst K)) = 1 := by
      calc X.map (cst K) * ((R₀ * T.ΞY).map (cst K) * gen (Matrix.blockDiagonal' fun i => LBx (T.ε i) (K := K))
            (Matrix.blockDiagonal' fun i => LBy (T.ε i) (K := K))) * (H₀ * Y.map (cst K)) =
          X.map (cst K) * (R₀ * T.ΞY).map (cst K) * (gen (Matrix.blockDiagonal' fun i => LBx (T.ε i) (K := K))
            (Matrix.blockDiagonal' fun i => LBy (T.ε i) (K := K)) * H₀) * Y.map (cst K) := by
            simp only [Matrix.mul_assoc]
        _ = X.map (cst K) * (R₀ * T.ΞY).map (cst K) * Y.map (cst K) := by rw [hH₀, Matrix.mul_one]
        _ = (X * (R₀ * T.ΞY) * Y).map (cst K) := by
            rw [Matrix.map_mul (L := X * (R₀ * T.ΞY)) (M := Y), Matrix.map_mul (L := X) (M := R₀ * T.ΞY)]
        _ = 1 := by rw [hXY, Matrix.map_one _ (map_zero _) (map_one _)]
    calc (R₀ * T.ΞY).rank = (1 : Matrix (Fin (R₀ * T.ΞY).rank) (Fin (R₀ * T.ΞY).rank) (GF K)).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]
      _ = _ := by rw [← e]
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  omega

/-- **`ncrk H + rank B₀ ≤ |Σ'|`**, by `[Tom26c, Theorem 1.4(1)]` for the `2`-dimensional pencil `H`. -/
theorem hasComp_H [IsAlgClosed K] (h2 : H_dim2) (S : Setup Q') (T : KrylovTerminal S)
    (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0) (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K)
    (hR : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) = 0) :
    ∃ k, Popcount.HasComp ((Submodule.span K (Set.range ![Hx T, Hy T]) : Submodule K _) :
      Set (Matrix (Σ i, Fin (T.ε i + 1)) (Fin T.z0 ⊕ Fin b') K)) k ∧
      k + (R₀ * T.ΞY).rank ≤ Fintype.card (Σ i, Fin (T.ε i + 1)) := by
  have hrk : ∀ X ∈ Submodule.span K (Set.range ![Hx T, Hy T]), X.rank ≤ (gen (Hx T) (Hy T)).rank := by
    intro X hX
    obtain ⟨cf, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hX
    rw [Fin.sum_univ_two]
    exact rank_eval_le ![cf 0, cf 1] (Hx T) (Hy T)
  let eR := Fintype.equivFin (Σ i, Fin (T.ε i + 1))
  let eC : Fin T.z0 ⊕ Fin b' ≃ Fin (T.z0 + b') := finSumFinEquiv
  let HF := (Submodule.span K (Set.range ![Hx T, Hy T])).map (Matrix.reindexLinearEquiv K K eR eC).toLinearMap
  have hcar : (HF : Set (Matrix (Fin (Fintype.card (Σ i, Fin (T.ε i + 1)))) (Fin (T.z0 + b')) K)) =
      (Matrix.reindex eR eC) '' (Submodule.span K (Set.range ![Hx T, Hy T]) : Set _) := by
    simp only [HF, Submodule.map_coe]
    rfl
  have hdim : finrank K HF ≤ 2 := by
    have e1 : finrank K HF = finrank K (Submodule.span K (Set.range ![Hx T, Hy T])) :=
      LinearEquiv.finrank_map_eq _ _
    have e2 := finrank_range_le_card (R := K) ![Hx T, Hy T]
    rw [Fintype.card_fin] at e2
    have e3 : finrank K (Submodule.span K (Set.range ![Hx T, Hy T])) ≤ 2 := e2
    omega
  have hn := h2 K _ _ HF hdim
  rw [hcar] at hn
  have hsup : sSup ((fun X : Matrix (Fin (Fintype.card (Σ i, Fin (T.ε i + 1)))) (Fin (T.z0 + b')) K => X.rank) ''
      ((Matrix.reindex eR eC) '' (Submodule.span K (Set.range ![Hx T, Hy T]) : Set _))) =
      sSup ((fun X : Matrix (Σ i, Fin (T.ε i + 1)) (Fin T.z0 ⊕ Fin b') K => X.rank) ''
      (Submodule.span K (Set.range ![Hx T, Hy T]) : Set _)) :=
    Residual.sSup_rank_reindex _ _ _
  have hle : sSup ((fun X : Matrix (Σ i, Fin (T.ε i + 1)) (Fin T.z0 ⊕ Fin b') K => X.rank) ''
      (Submodule.span K (Set.range ![Hx T, Hy T]) : Set _)) ≤ (gen (Hx T) (Hy T)).rank :=
    csSup_le' (by rintro _ ⟨X, hX, rfl⟩; exact hrk X hX)
  have hc := Popcount.hasComp_ncrk (HF : Set (Matrix (Fin (Fintype.card (Σ i, Fin (T.ε i + 1)))) (Fin (T.z0 + b')) K))
  rw [hcar] at hc
  have hc2 := Residual.hasComp_of_reindex eR eC _ hc
  refine ⟨_, hc2, ?_⟩
  have hg := rank_gen_H S T hS R₀ R₁ R₂ hR
  omega

/-- **The cover**: a compression of `H` of size `k` gives one of `Q'` of size `r_Q + k` (the `z₀` rows `Z₀` and the
`r_Q − z₀` columns outside `Z₀ ⊔ Q_Q`). -/
theorem cover (S : Setup Q') (T : KrylovTerminal S) (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0) {k : ℕ}
    (h : Popcount.HasComp ((Submodule.span K (Set.range ![Hx T, Hy T]) : Submodule K _) :
      Set (Matrix (Σ i, Fin (T.ε i + 1)) (Fin T.z0 ⊕ Fin b') K)) k) :
    Popcount.HasComp (Q' : Set (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)) (rq + k) := by
  obtain ⟨UH, VH, hUV, hk⟩ := h
  -- `Φ` is injective
  have hL₁ : T.Λ.submatrix Sum.inl Sum.inl * T.ΞX = 1 := by
    ext i j
    have := congrFun (congrFun T.hΛ (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using this
  have hEE : (Ez T)ᵀ * Ez T = (1 : Matrix (Fin T.z0) (Fin T.z0) K) := by
    rw [Ez, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.zero_mul, zero_add, Matrix.one_mul]
  have hΦl : Matrix.fromRows (Matrix.fromCols ((Ez T)ᵀ * T.Λ.submatrix Sum.inl Sum.inl)
      (0 : Matrix (Fin T.z0) (Fin b') K)) (Matrix.fromCols (0 : Matrix (Fin b') (Fin rq) K) 1) * Phi T = 1 := by
    rw [Phi, Matrix.fromRows_mul_fromCols, Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (T.Λ.submatrix Sum.inl Sum.inl), hL₁, Matrix.one_mul, hEE,
      Matrix.fromBlocks_one]
  have hinj : Function.Injective (Phi T).mulVecLin := by
    intro v w hvw
    have h1 := congrArg (fun z => Matrix.fromRows (Matrix.fromCols ((Ez T)ᵀ * T.Λ.submatrix Sum.inl Sum.inl)
      (0 : Matrix (Fin T.z0) (Fin b') K)) (Matrix.fromCols (0 : Matrix (Fin b') (Fin rq) K) 1) *ᵥ z) hvw
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hΦl, Matrix.one_mulVec] at h1
    exact h1
  let Ψ := Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) *
    Matrix.fromRows (1 : Matrix (Σ i, Fin (T.ε i + 1)) (Σ i, Fin (T.ε i + 1)) K) 0
  let Zm := Matrix.fromRows T.ΞX (0 : Matrix (Fin c') _ K) * Ez T
  refine ⟨UH.map (Phi T).mulVecLin, VH.map Ψ.mulVecLin ⊔ LinearMap.range Zm.mulVecLin, ?_, ?_⟩
  · intro B hB u hu
    obtain ⟨t, x, y, rfl⟩ := S.hspan B hB
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    have hH : x • Hx T + y • Hy T ∈ Submodule.span K (Set.range ![Hx T, Hy T]) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    show (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) *ᵥ ((Phi T) *ᵥ v) ∈ _
    rw [Matrix.mulVec_mulVec, BPhi S T hS t x y, F_split, Gp_inl, Matrix.add_mulVec]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [← Matrix.mulVec_mulVec]
      exact Submodule.mem_map_of_mem (hUV _ hH v hv)
    · rw [← Matrix.mulVec_mulVec]
      exact LinearMap.mem_range_self _ _
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (VH.map Ψ.mulVecLin) (LinearMap.range Zm.mulVecLin)
    have h2 := Submodule.finrank_map_le Ψ.mulVecLin VH
    have h3 : finrank K (LinearMap.range Zm.mulVecLin) ≤ T.z0 := by
      have := Matrix.rank_le_card_width Zm
      rw [Fintype.card_fin] at this
      exact this
    have h4 : finrank K (UH.map (Phi T).mulVecLin) = finrank K UH :=
      (Submodule.equivMapOfInjective _ hinj UH).finrank_eq.symm
    have h5 := Submodule.finrank_le UH
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h5
    have h6 := Submodule.finrank_le (UH.map (Phi T).mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h6
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hk ⊢
    omega

/-- **(f), the `z₀`-elimination** (Lemma 2.3(2)): `ncrk(Q') + z₀ + k_t ≤ r_Q + s`. -/
theorem stage_f [IsAlgClosed K] (h2 : H_dim2) (S : Setup Q') (T : KrylovTerminal S)
    (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0) (R₀ R₁ R₂ : Matrix (Fin γ) (Fin rq ⊕ Fin c') K)
    (hR : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) = 0) :
    ∃ k : ℕ, Popcount.HasComp (Q' : Set (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)) k ∧
      k + T.z0 + finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
        Set.range ((t • R₀ + x • R₁ + y • R₂) * Xi T).mulVecLin)) ≤
        rq + Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) := by
  obtain ⟨k, hk, hkr⟩ := hasComp_H h2 S T hS R₀ R₁ R₂ hR
  have he := (stage_e S T R₀ R₁ R₂ hR).1
  refine ⟨rq + k, cover S T hS hk, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Row spans grow when `Ξ` is replaced by any `E` with `im Ξ ⊆ im E` (so `Ξ = E D`); used for the form
`∀ E, im E = V → …` of the row-span bound. -/
theorem drow_le_of_range_le {m p n n' : Type} [Fintype m] [Fintype p] [Fintype n] [Fintype n'] [DecidableEq n]
    (R₀ R₁ R₂ : Matrix m p K) (Ξ : Matrix p n K) (E : Matrix p n' K)
    (h : LinearMap.range Ξ.mulVecLin ≤ LinearMap.range E.mulVecLin) :
    finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range ((t • R₀ + x • R₁ + y • R₂) * Ξ)ᵀ.mulVecLin)) ≤
      finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
        Set.range ((t • R₀ + x • R₁ + y • R₂) * E)ᵀ.mulVecLin)) := by
  have hcol : ∀ j, ∃ d : n' → K, E *ᵥ d = Ξ *ᵥ Pi.single j 1 := fun j => h ⟨Pi.single j 1, rfl⟩
  choose d hd using hcol
  let D : Matrix n' n K := Matrix.of fun k j => d j k
  have hED : Ξ = E * D := by
    ext i j
    have := congrFun (hd j) i
    rw [Matrix.mulVec_single_one] at this
    rw [Matrix.mul_apply]
    exact this.symm
  have hle : Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range ((t • R₀ + x • R₁ + y • R₂) * Ξ)ᵀ.mulVecLin) ≤
      (Submodule.span K (⋃ (t : K) (x : K) (y : K),
        Set.range ((t • R₀ + x • R₁ + y • R₂) * E)ᵀ.mulVecLin)).map Dᵀ.mulVecLin := by
    rw [Submodule.span_le]
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_range] at hw
    obtain ⟨t, x, y, v, rfl⟩ := hw
    refine ⟨((t • R₀ + x • R₁ + y • R₂) * E)ᵀ *ᵥ v, Submodule.subset_span ?_, ?_⟩
    · simp only [Set.mem_iUnion, Set.mem_range]
      exact ⟨t, x, y, v, rfl⟩
    · show Dᵀ *ᵥ (((t • R₀ + x • R₁ + y • R₂) * E)ᵀ *ᵥ v) = ((t • R₀ + x • R₁ + y • R₂) * Ξ)ᵀ *ᵥ v
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_assoc, ← hED]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

end Krylov

end KDV.StageF
