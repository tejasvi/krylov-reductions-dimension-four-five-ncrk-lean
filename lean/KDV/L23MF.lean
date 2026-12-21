import KDV.L23ME

/-!
# Lemma 2.3(4)–(5): the ranks and the column and row dimensions of `𝒩_BIG` and `𝒩̃`

* `nbig_crk`: in the second-stage coordinates, `R₂ Q₂ = 0`, `R₂ P₂ Q₂ = 0` and `Q_{2b} = (Q_{2b,1L} | 0)` give
  `rank 𝒩_BIG + rank R + rank Q₁₂' ≤ r + rank (R_{1,top} R_{2a,top}; 0 R_{2a,bot,1})` (`rank_res_generic`); with
  `rank R ≥ rank Z + rank R_{2b,bot,2}` and `rank Q ≤ k_R' + rank Q₁₂'` this is `crk(𝒩_BIG) ≤ r − r_Q + k_R' − s_R'`.
* `nbig_drow`, `nbig_dcol`: `d^row(Q_{2b,1L}) ≥ k_R'`, `d_R ≤ |S_{2b}| + d^row(Z)` and
  `d^col(Z) ≥ d^col(R_{1,top}) ≥ k_Q`.
* `ntilde_crk`: `R_{1,top} Q₁₂ = 0`, `R_{2b,bot,2} P_{2b,1} Q₁₂ = 0` and `R_{2b,bot,2} Q_{2b,1L} = 0`, so
  `diag(R_{2b,bot,2}, I) 𝒩̃ diag(Q₁₂, I) = 0` and `rank 𝒩̃ + rank R_{2b,bot,2} + rank Q₁₂ ≤ |S_{2b}| + |S₁|`.
* `ntilde_dcol`, `ntilde_drow`: the column and row dimensions of the off-diagonal blocks of `𝒩̃`.
* `a_eq`: `a = r − p_Q* − p_R'*`.
-/

namespace KDV
namespace L23M

open Matrix Module MLNC NF SyzGen

variable {K : Type} [Field K]

/-! ### Generic lemmas -/

theorem rank_fromRows_zero_eq {m n m₂ : Type} [Fintype m] [Fintype n] [Fintype m₂] [DecidableEq m]
    (X : Matrix m n K) : (Matrix.fromRows X (0 : Matrix m₂ n K)).rank = X.rank := by
  have e1 : Matrix.fromRows X (0 : Matrix m₂ n K) =
      Matrix.fromRows (1 : Matrix m m K) (0 : Matrix m₂ m K) * X := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have e2 : X = Matrix.fromCols (1 : Matrix m m K) (0 : Matrix m m₂ K) * Matrix.fromRows X (0 : Matrix m₂ n K) := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  apply le_antisymm
  · rw [e1]
    exact Matrix.rank_mul_le_right _ _
  · calc X.rank = _ := congrArg Matrix.rank e2
      _ ≤ _ := Matrix.rank_mul_le_right _ _

/-- `rank (A B) ≤ rank A + rank B`. -/
theorem rank_fromCols_le {m n₁ n₂ : Type} [Fintype m] [Fintype n₁] [Fintype n₂] (A : Matrix m n₁ K)
    (B : Matrix m n₂ K) : (Matrix.fromCols A B).rank ≤ A.rank + B.rank := by
  have k2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have k4 : (Matrix.fromCols A B).rank ≤
      finrank K (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin : Submodule K _) := by
    apply Submodule.finrank_mono
    rintro _ ⟨w, rfl⟩
    show Matrix.fromCols A B *ᵥ w ∈ _
    rw [Matrix.fromCols_mulVec]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  have e1 : A.rank = finrank K (LinearMap.range A.mulVecLin) := rfl
  have e2 : B.rank = finrank K (LinearMap.range B.mulVecLin) := rfl
  omega

/-- **`E M D = 0 ⟹ rank E + rank M + rank D ≤ |m| + |n|`** (two applications of Sylvester's inequality). -/
theorem rank_add_rank_add_rank_le {p m n q : Type} [Fintype p] [Fintype m] [Fintype n] [Fintype q]
    (E : Matrix p m K) (M : Matrix m n K) (D : Matrix n q K) (h : E * M * D = 0) :
    E.rank + M.rank + D.rank ≤ Fintype.card m + Fintype.card n := by
  have h1 := Matrix.rank_mul_ge E (M * D)
  have h2 := Matrix.rank_mul_ge M D
  rw [← Matrix.mul_assoc, h, Matrix.rank_zero] at h1
  omega

/-- `diag(E₁, I) X diag(D₁, I) = 0 ⟹ rank X + rank E₁ + rank D₁ ≤ |γ| + |α|`. -/
theorem rank_sandwich_le {α β γ δ ι κ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ι]
    [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq δ] [DecidableEq ι]
    (X : Matrix (γ ⊕ δ) (α ⊕ β) K) (E₁ : Matrix ι γ K) (D₁ : Matrix α κ K)
    (h : Matrix.fromBlocks E₁ (0 : Matrix ι δ K) 0 (1 : Matrix δ δ K) * X *
      Matrix.fromBlocks D₁ (0 : Matrix α β K) 0 (1 : Matrix β β K) = 0) :
    X.rank + E₁.rank + D₁.rank ≤ Fintype.card γ + Fintype.card α := by
  have H := rank_add_rank_add_rank_le _ _ _ h
  have hE := rank_fromBlocks_ge E₁ (0 : Matrix ι δ K) (1 : Matrix δ δ K)
  have hD := rank_fromBlocks_ge D₁ (0 : Matrix α β K) (1 : Matrix β β K)
  rw [Matrix.rank_one] at hE hD
  rw [Fintype.card_sum, Fintype.card_sum] at H
  omega

/-- **The residual bound** for `X = (P Q; R 0)` with `R Q = 0`, `R P Q = 0` and `Q₂₂ = 0`. -/
theorem rank_res_generic {ι₁ ι₂ κ μ γ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ] [Fintype μ] [Fintype γ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ] [DecidableEq μ] [DecidableEq γ]
    (P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) K) (Q : Matrix (ι₁ ⊕ ι₂) (κ ⊕ μ) K) (R : Matrix γ (ι₁ ⊕ ι₂) K)
    (hRQ : R * Q = 0) (hRPQ : R * P * Q = 0) (h22 : Q.toBlocks₂₂ = 0) :
    (Matrix.fromBlocks P.toBlocks₂₁ Q.toBlocks₂₁ R.toCols₁ (0 : Matrix γ κ K)).rank + R.rank +
      Q.toBlocks₁₂.rank ≤ Fintype.card ι₂ + Fintype.card ι₁ + R.toCols₁.rank := by
  have eR : R = Matrix.fromCols R.toCols₁ R.toCols₂ := (Matrix.fromCols_toCols R).symm
  have eQ : Q = Matrix.fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ 0 := by
    rw [← h22, Matrix.fromBlocks_toBlocks]
  have eP : P = Matrix.fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks P).symm
  rw [eR, eQ, Matrix.fromCols_mul_fromBlocks] at hRQ
  rw [eR, eP, eQ, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromBlocks] at hRPQ
  obtain ⟨h3, h1'⟩ := Matrix.fromCols_inj (hRQ.trans Matrix.fromCols_zero.symm)
  have h1 : R.toCols₁ * Q.toBlocks₁₂ = 0 := by
    rw [Matrix.mul_zero, add_zero] at h1'
    exact h1'
  obtain ⟨-, h2'⟩ := Matrix.fromCols_inj (hRPQ.trans Matrix.fromCols_zero.symm)
  have h2 : R.toCols₁ * P.toBlocks₁₁ * Q.toBlocks₁₂ + R.toCols₂ * P.toBlocks₂₁ * Q.toBlocks₁₂ = 0 := by
    rw [Matrix.mul_zero, add_zero, Matrix.add_mul] at h2'
    exact h2'
  have H := rank_residual_le' P.toBlocks₁₁ P.toBlocks₂₁ Q.toBlocks₁₁ Q.toBlocks₂₁ Q.toBlocks₁₂ R.toCols₁ R.toCols₂
    h1 h2 h3
  rw [Matrix.fromCols_toCols] at H
  exact H

/-- The lower rows of `Y Z` for `Y₂₁ = 0`. -/
theorem toRows₂_mul_of_toBlocks₂₁ {α β γ δ n : Type} [Fintype γ] [Fintype δ] (Y : Matrix (α ⊕ β) (γ ⊕ δ) K)
    (Z : Matrix (γ ⊕ δ) n K) (h : Y.toBlocks₂₁ = 0) : (Y * Z).toRows₂ = Y.toBlocks₂₂ * Z.toRows₂ := by
  have e : Y * Z = Matrix.fromCols Y.toCols₁ Y.toCols₂ * Matrix.fromRows Z.toRows₁ Z.toRows₂ := by
    rw [Matrix.fromCols_toCols, Matrix.fromRows_toRows]
  have e2 : (Y.toCols₁ * Z.toRows₁ + Y.toCols₂ * Z.toRows₂).toRows₂ =
      Y.toBlocks₂₁ * Z.toRows₁ + Y.toBlocks₂₂ * Z.toRows₂ := by
    ext i j
    rfl
  rw [e, Matrix.fromCols_mul_fromRows, e2, h, Matrix.zero_mul, zero_add]

theorem reindex_refl_mul_eq_zero {l m n o : Type} [Fintype m] (A : Matrix l m K) (B : Matrix m n K) (e : l ≃ o)
    (h : A * B = 0) : A.reindex e (Equiv.refl m) * B = 0 := by
  ext i k
  exact congrFun (congrFun h (e.symm i)) k

theorem toBlocks₁₁_eq_mul {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K) :
    M.toBlocks₁₁ = Matrix.fromCols (1 : Matrix m₁ m₁ K) (0 : Matrix m₁ m₂ K) * M *
      Matrix.fromRows (1 : Matrix n₁ n₁ K) (0 : Matrix n₂ n₁ K) := by
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_zero]

section Fam

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}

/-- Zero rows do not increase `d^row`. -/
theorem drowL_fromRows_zero_le {m n : Type} [Fintype m] [Fintype n] {m₂ : Type} [Fintype m₂]
    (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.drowL L (fun B => Matrix.fromRows (M B) (0 : Matrix m₂ n K)) ≤ NF.drowL L M := by
  unfold NF.drowL
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_iUnion] at hv
  obtain ⟨B, hB, w, rfl⟩ := hv
  apply Submodule.subset_span
  refine Set.mem_iUnion₂.2 ⟨B, hB, w ∘ Sum.inl, ?_⟩
  show (M B)ᵀ *ᵥ (w ∘ Sum.inl) = (Matrix.fromRows (M B) 0)ᵀ *ᵥ w
  rw [Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]

/-- `d^col` of the upper-left block is at most `d^col` of the matrix. -/
theorem dcolL_toBlocks₁₁_le {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K) :
    NF.dcolL L (fun B => (M B).toBlocks₁₁) ≤ NF.dcolL L M := by
  have e : NF.dcolL L (fun B => (M B).toBlocks₁₁) = NF.dcolL L (fun B =>
      Matrix.fromCols (1 : Matrix m₁ m₁ K) (0 : Matrix m₁ m₂ K) * M B *
        Matrix.fromRows (1 : Matrix n₁ n₁ K) (0 : Matrix n₂ n₁ K)) :=
    dcolL_congr fun B _ => toBlocks₁₁_eq_mul (M B)
  rw [e]
  exact dcolL_mul_le _ _ M

end Fam

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-! ### The first-stage identities -/

section Stage1

variable {F : NF22 L B₀ B₁ B₂} {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''} {W : Matrix (Fin c) (Fin c) K}

/-- `R_{1,top} Q₁₂ = 0`. -/
theorem R1top_Q12 [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    R1topNF F eW W B * (QNF F B).toBlocks₁₂ = 0 := by
  have hHI := MLNC.lem_higher_id K r c b L hA hrk B hB
  have hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := by simpa using hHI.2 0
  have hX : (W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR * QNF F B = 0 := by
    rw [QNF, reindex_mul_reindex]
    have e : W * B.toBlocks₂₁ * F.S⁻¹ * (F.S * B.toBlocks₁₂ * F.T) = W * (B.toBlocks₂₁ * B.toBlocks₁₂) * F.T := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ F.hS]
    rw [e, hRQ, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  rw [← RX_eq hW0 hB, ← Matrix.fromBlocks_toBlocks (QNF F B), QNF_22 F hspan hB, Matrix.fromBlocks_multiply] at hX
  have h := congrArg Matrix.toBlocks₁₂ hX
  rw [Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_zero, add_zero] at h
  exact h

/-- `R_{2,bot} P₂₁ Q₁₂ = 0`. -/
theorem R2bot_P21_Q12 [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    R2botNF F eW W B * (PNF F B).toBlocks₂₁ * (QNF F B).toBlocks₁₂ = 0 := by
  have hHI := MLNC.lem_higher_id K r c b L hA hrk B hB
  have hRPQ : B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := by simpa using hHI.2 1
  have hX : (W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR * PNF F B * QNF F B = 0 := by
    rw [PNF, QNF, reindex_mul_reindex, reindex_mul_reindex]
    have e : W * B.toBlocks₂₁ * F.S⁻¹ * (F.S * B.toBlocks₁₁ * F.S⁻¹) * (F.S * B.toBlocks₁₂ * F.T) =
        W * (B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂) * F.T := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ F.hS]
    rw [e, hRPQ, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  rw [← RX_eq hW0 hB, ← Matrix.fromBlocks_toBlocks (PNF F B), ← Matrix.fromBlocks_toBlocks (QNF F B),
    QNF_22 F hspan hB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hX
  have h := congrArg Matrix.toBlocks₂₂ hX
  rw [Matrix.toBlocks_fromBlocks₂₂] at h
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] at h
  exact h

end Stage1

section Stage2

variable {F : NF22 L B₀ B₁ B₂} {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''} {W : Matrix (Fin c) (Fin c) K}
  {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (G : NF23 L F eW W B₀' B₁' B₂')

theorem NBigNF_eq (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    NBigNF G B = Matrix.fromBlocks (Matrix.fromCols (P2b1NF G B) (P2b2aNF G B)) (Q2b1LNF G B) (ZNF G B) 0 := rfl

theorem NTildeNF_eq (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    NTildeNF G B = Matrix.fromBlocks (P2b1NF G B) (Q2b1LNF G B) (R1topNF F eW W B) 0 := rfl

/-- `s_R' ≤ crk(R_{2b,bot,2})` (the maximum of `rank Q12NF` is attained in `L`). -/
theorem card_XI_le_crk22 (hB₀' : B₀' ∈ L) (hB₁' : B₁' ∈ L) (hB₂' : B₂' ∈ L) :
    Fintype.card (XI G.ε G.z0) ≤ crkL L (R2bb2NF G) := by
  have hbdd : BddAbove (Set.range fun v : Fin 3 → K =>
      (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ (v 0) (v 1) (v 2)).rank) :=
    ⟨Fintype.card (XI G.ε G.z0 ⊕ Fin G.n), by rintro _ ⟨v, rfl⟩; exact Matrix.rank_le_card_width _⟩
  obtain ⟨v, hv⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  rw [G.crk22] at hv
  have hv' : (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ (v 0) (v 1) (v 2)).rank = Fintype.card (XI G.ε G.z0) := hv
  have hBv : v 0 • B₀' + v 1 • B₁' + v 2 • B₂' ∈ L :=
    L.add_mem (L.add_mem (L.smul_mem _ hB₀') (L.smul_mem _ hB₁')) (L.smul_mem _ hB₂')
  have e : R2bb2NF G (v 0 • B₀' + v 1 • B₁' + v 2 • B₂') =
      (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ (v 0) (v 1) (v 2))ᵀ := by
    rw [R2bb2NF, G.form, Matrix.toBlocks_fromBlocks₂₂]
  calc Fintype.card (XI G.ε G.z0) = (R2bb2NF G (v 0 • B₀' + v 1 • B₁' + v 2 • B₂')).rank := by
        rw [e, Matrix.rank_transpose, hv']
    _ ≤ crkL L (R2bb2NF G) := rank_le_crkL _ hBv

/-- **`a = r − p_Q* − p_R'*`**. -/
theorem a_eq : (G.a : ℤ) = r - (Fintype.card (XI F.ε F.z0) + Fintype.card (YI F.ε) + Fintype.card (XI G.ε G.z0) +
    Fintype.card (YI G.ε)) := by
  have h1 := Fintype.card_congr F.eR
  have h2 := Fintype.card_congr G.eS
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at h1 h2
  omega

/-! ### `crk(𝒩_BIG)` -/

/-- The pointwise bound `rank 𝒩_BIG + rank R_{2b,bot,2} + rank Q ≤ r + k_R'`. -/
theorem rank_nbig_le [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    (NBigNF G B).rank + (R2bb2NF G B).rank + B.toBlocks₁₂.rank ≤ r + G.kR := by
  have H := rank_res_generic (P₂ G B) (Q₂ G B) (R₂ G B) (R₂Q₂ G hA hrk hB) (R₂P₂Q₂ G hA hrk hB)
    (Q₂_blocks G hspan hB).2
  have hres : (Matrix.fromBlocks (P₂ G B).toBlocks₂₁ (Q₂ G B).toBlocks₂₁ (R₂ G B).toCols₁
      (0 : Matrix (Fin kt ⊕ (Fin G.q ⊕ (XI G.ε G.z0 ⊕ Fin G.n))) (Fin G.kR) K)).rank = (NBigNF G B).rank := by
    have e : Matrix.fromBlocks (P₂ G B).toBlocks₂₁ (Q₂ G B).toBlocks₂₁ (R₂ G B).toCols₁
        (0 : Matrix (Fin kt ⊕ (Fin G.q ⊕ (XI G.ε G.z0 ⊕ Fin G.n))) (Fin G.kR) K) = res₂ G B := rfl
    rw [e, res₂_eq G hW0 hspan hspan' hB, Matrix.rank_reindex, rank_fromRows_zero_eq]
  have hR1 : (R₂ G B).toCols₁.rank = (ZNF G B).rank := by
    rw [R₂_cols₁ G hW0 hspan' hB, Matrix.rank_reindex, rank_fromRows_zero_eq]
  have hRR : (ZNF G B).rank + (R2bb2NF G B).rank ≤ (R₂ G B).rank := by
    rw [← Matrix.rank_reindex (Equiv.sumAssoc _ _ _).symm (Equiv.refl _) (R₂ G B), R₂_reassoc G hW0 hspan' hB]
    exact rank_fromBlocks_ge _ _ _
  have hQr : B.toBlocks₁₂.rank ≤ (Q₂ G B).rank := by
    have e : Sbi G * (Sb G * B.toBlocks₁₂ * Tb G) * Tbi G = B.toBlocks₁₂ := by
      simp only [Matrix.mul_assoc]
      rw [Tb_mul_Tbi, Matrix.mul_one, ← Matrix.mul_assoc, Sbi_mul_Sb, Matrix.one_mul]
    rw [Q₂, Matrix.rank_reindex]
    calc B.toBlocks₁₂.rank = (Sbi G * (Sb G * B.toBlocks₁₂ * Tb G) * Tbi G).rank := by rw [e]
      _ ≤ (Sb G * B.toBlocks₁₂ * Tb G).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hQ2 : (Q₂ G B).rank ≤ G.kR + (Q₂ G B).toBlocks₁₂.rank := by
    have h1 := rank_fromCols_le (Q₂ G B).toCols₁ (Q₂ G B).toCols₂
    rw [Matrix.fromCols_toCols] at h1
    have h2 : (Q₂ G B).toCols₁.rank ≤ G.kR := by
      have := Matrix.rank_le_card_width (Q₂ G B).toCols₁
      rwa [Fintype.card_fin] at this
    have h3 : (Q₂ G B).toCols₂ = Matrix.fromRows (Q₂ G B).toBlocks₁₂ 0 := by
      rw [← (Q₂_blocks G hspan hB).2]
      ext (i | i) j <;> rfl
    rw [h3, rank_fromRows_zero_eq] at h1
    omega
  have hcard : Fintype.card ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) + Fintype.card (XI G.ε G.z0 ⊕ YI G.ε) = r := by
    have := Fintype.card_congr (eRS G)
    rw [Fintype.card_fin, Fintype.card_sum] at this
    omega
  omega

/-- **`crk(𝒩_BIG) ≤ r − r_Q + k_R' − s_R'`**. -/
theorem nbig_crk [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hB₀' : B₀' ∈ L) (hB₁' : B₁' ∈ L) (hB₂' : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) :
    (crkL L (NBigNF G) : ℤ) ≤ r - crkL L (fun B => B.toBlocks₁₂) + G.kR - Fintype.card (XI G.ε G.z0) := by
  have : DecidableEq ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) := inferInstance
  have : DecidableEq (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ Fin G.kR) := inferInstance
  obtain ⟨B, hB, e1, e2, e3⟩ := exists_generic (L := L) (NBigL G) Residual.blk₁₂ (R2bb2L G)
  have H := rank_nbig_le G hA hrk hspan hspan' hW0 hB
  have hs := card_XI_le_crk22 G hB₀' hB₁' hB₂'
  have e1' : (NBigNF G B).rank = crkL L (NBigNF G) := e1
  have e2' : B.toBlocks₁₂.rank = crkL L (fun B => B.toBlocks₁₂) := e2
  have e3' : (R2bb2NF G B).rank = crkL L (R2bb2NF G) := e3
  omega

/-! ### `d^row(𝒩_BIG)` and `d^col(𝒩_BIG)` -/

/-- `k_R' = d^row(Q_{2b,1}) ≤ d^row(Q_{2b,1L})`. -/
theorem drow_Q2b1L_ge : G.kR ≤ drowL L (Q2b1LNF G) := by
  have h0 : drowL L (fun B => ((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂) = G.kR := G.drow2b
  have h1 : drowL L (fun B => ((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂) =
      drowL L (fun B => (1 : Matrix (XI G.ε G.z0 ⊕ YI G.ε) (XI G.ε G.z0 ⊕ YI G.ε) K) *
        ((G.U * Q21NF F B * G.W').reindex G.eS (Equiv.refl _)).toRows₂ * G.W'⁻¹) := by
    refine drowL_congr fun B _ => ?_
    have e : ((G.U * Q21NF F B * G.W').reindex G.eS (Equiv.refl _)).toRows₂ =
        ((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂ * G.W' := rfl
    rw [e, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ G.hW', Matrix.mul_one]
  have h2 := drowL_mul_le (L := L) (1 : Matrix (XI G.ε G.z0 ⊕ YI G.ε) (XI G.ε G.z0 ⊕ YI G.ε) K) G.W'⁻¹
    (fun B => ((G.U * Q21NF F B * G.W').reindex G.eS (Equiv.refl _)).toRows₂)
  have h3 := drowL_le_reindex (L := L) (Equiv.refl (XI G.ε G.z0 ⊕ YI G.ε)) G.eQ
    (fun B => ((G.U * Q21NF F B * G.W').reindex G.eS (Equiv.refl _)).toRows₂)
  have h4 : drowL L (fun B => (((G.U * Q21NF F B * G.W').reindex G.eS (Equiv.refl _)).toRows₂).reindex
      (Equiv.refl (XI G.ε G.z0 ⊕ YI G.ε)) G.eQ) =
      drowL L (fun B => Matrix.fromCols (Q2b1LNF G B) (0 : Matrix (XI G.ε G.z0 ⊕ YI G.ε) (Fin G.q₂) K)) := by
    refine drowL_congr fun B hB => ?_
    rw [← G.hQ2b B hB]
    ext i (j | j) <;> rfl
  have h5 := drowL_fromCols_zero_le (L := L) (n₂ := Fin G.q₂) (Q2b1LNF G)
  omega

/-- `d_R = d^row(R) ≤ |S_{2b}| + d^row(Z)`. -/
theorem drow_R_le (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂') :
    drowL L (fun B => B.toBlocks₂₁) ≤ Fintype.card (XI G.ε G.z0 ⊕ YI G.ε) + drowL L (ZNF G) := by
  have h1 : drowL L (fun B => B.toBlocks₂₁) =
      drowL L (fun B => Wbi G * (Wb G * B.toBlocks₂₁ * Sbi G) * Sb G) := by
    refine drowL_congr fun B _ => ?_
    simp only [Matrix.mul_assoc]
    rw [Sbi_mul_Sb, Matrix.mul_one, ← Matrix.mul_assoc, Wbi_mul_Wb G hW, Matrix.one_mul]
  have h2 := drowL_mul_le (L := L) (Wbi G) (Sb G) (fun B => Wb G * B.toBlocks₂₁ * Sbi G)
  have h3 := drowL_le_reindex (L := L) (eRR G) (eRS G) (fun B => Wb G * B.toBlocks₂₁ * Sbi G)
  have e : drowL L (fun B => (Wb G * B.toBlocks₂₁ * Sbi G).reindex (eRR G) (eRS G)) = drowL L (R₂ G) := rfl
  have h4 := drowL_le_toCols₁ (L := L) (R₂ G)
  have h5 := drowL_le_reindex (L := L) (Equiv.sumAssoc (Fin kt) (Fin G.q) (XI G.ε G.z0 ⊕ Fin G.n)).symm
    (Equiv.refl _) (fun B => (R₂ G B).toCols₁)
  have h6 : drowL L (fun B => ((R₂ G B).toCols₁).reindex
      (Equiv.sumAssoc (Fin kt) (Fin G.q) (XI G.ε G.z0 ⊕ Fin G.n)).symm (Equiv.refl _)) =
      drowL L (fun B => Matrix.fromRows (ZNF G B) (0 : Matrix (XI G.ε G.z0 ⊕ Fin G.n) _ K)) := by
    refine drowL_congr fun B hB => ?_
    rw [R₂_cols₁ G hW0 hspan' hB]
    ext ((i | i) | i) j <;> rfl
  have h7 := drowL_fromRows_zero_le (L := L) (m₂ := XI G.ε G.z0 ⊕ Fin G.n) (ZNF G)
  omega

/-- **`d^row(𝒩_BIG) ≥ k_R' + d_R − s_R' − r_{1R}'`**. -/
theorem nbig_drow (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂') :
    (G.kR : ℤ) + drowL L (fun B => B.toBlocks₂₁) - Fintype.card (XI G.ε G.z0) - Fintype.card (YI G.ε) ≤
      drowL L (NBigNF G) := by
  have h1 := drow_Q2b1L_ge G
  have h2 := drow_R_le G hW hW0 hspan'
  have h3 : drowL L (Q2b1LNF G) + drowL L (ZNF G) ≤ drowL L (NBigNF G) := by
    have hb := ResTilde.rowDim_blocks_le (m₁ := XI G.ε G.z0 ⊕ YI G.ε) (m₂ := Fin kt ⊕ Fin G.q)
      (n₁ := (XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) (n₂ := Fin G.kR) (K := K)
      (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (NBigNF G)
      (fun B => Matrix.fromCols (P2b1NF G B) (P2b2aNF G B)) (Q2b1LNF G) (ZNF G) (fun B _ => NBigNF_eq G B)
    rw [← drowL_eq, ← drowL_eq, ← drowL_eq] at hb
    exact hb
  rw [Fintype.card_sum] at h2
  omega

/-- **`d^col(𝒩_BIG) ≥ k_Q + d^col(Q_{2b,1L})`**. -/
theorem nbig_dcol (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hkt : dcolL L (R1NF F) = kt) : kt + dcolL L (Q2b1LNF G) ≤ dcolL L (NBigNF G) := by
  have h1 := dcol_R1top_ge hW0 hW hkt
  have h2 : dcolL L (R1topNF F eW W) ≤ dcolL L (ZNF G) := by
    have e : dcolL L (R1topNF F eW W) = dcolL L (fun B => (ZNF G B).toBlocks₁₁) := dcolL_congr fun B _ => rfl
    rw [e]
    exact dcolL_toBlocks₁₁_le (ZNF G)
  have h3 : dcolL L (Q2b1LNF G) + dcolL L (ZNF G) ≤ dcolL L (NBigNF G) := by
    have hb := ResTilde.colDim_blocks_le (m₁ := XI G.ε G.z0 ⊕ YI G.ε) (m₂ := Fin kt ⊕ Fin G.q)
      (n₁ := (XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) (n₂ := Fin G.kR) (K := K)
      (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (NBigNF G)
      (fun B => Matrix.fromCols (P2b1NF G B) (P2b2aNF G B)) (Q2b1LNF G) (ZNF G) (fun B _ => NBigNF_eq G B)
    rw [← dcolL_eq, ← dcolL_eq, ← dcolL_eq] at hb
    exact hb
  omega

/-! ### `crk(𝒩̃)` -/

/-- `R_{2b,bot,2} P_{2b,1} Q₁₂ = 0`. -/
theorem R2bb2_P2b1_Q12 [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    R2bb2NF G B * P2b1NF G B * (QNF F B).toBlocks₁₂ = 0 := by
  have h0 := R2bot_P21_Q12 hA hrk hspan hW0 hB
  have hYZ : (G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS *
      (G.U * (PNF F B).toBlocks₂₁).reindex G.eS (Equiv.refl _) * (QNF F B).toBlocks₁₂ = 0 := by
    rw [reindex_mul_reindex]
    apply reindex_refl_mul_eq_zero
    have e : G.W₂ * R2botNF F eW W B * G.U⁻¹ * (G.U * (PNF F B).toBlocks₂₁) * (QNF F B).toBlocks₁₂ =
        G.W₂ * (R2botNF F eW W B * (PNF F B).toBlocks₂₁ * (QNF F B).toBlocks₁₂) := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ G.hU]
    rw [e, h0, Matrix.mul_zero]
  have e1 := toRows₂_mul_of_toBlocks₂₁ ((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS)
    ((G.U * (PNF F B).toBlocks₂₁).reindex G.eS (Equiv.refl _)) (G_form_21 G hspan' hB)
  calc R2bb2NF G B * P2b1NF G B * (QNF F B).toBlocks₁₂ =
      ((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS).toBlocks₂₂ *
        ((G.U * (PNF F B).toBlocks₂₁).reindex G.eS (Equiv.refl _)).toRows₂ * (QNF F B).toBlocks₁₂ := rfl
    _ = ((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS *
        (G.U * (PNF F B).toBlocks₂₁).reindex G.eS (Equiv.refl _)).toRows₂ * (QNF F B).toBlocks₁₂ := by rw [e1]
    _ = ((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS *
        (G.U * (PNF F B).toBlocks₂₁).reindex G.eS (Equiv.refl _) * (QNF F B).toBlocks₁₂).toRows₂ := rfl
    _ = 0 := (congrArg Matrix.toRows₂ hYZ).trans rfl

/-- `R_{2b,bot,2} Q_{2b,1L} = 0`. -/
theorem R2bb2_Q2b1L (hRQ0 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) : R2bb2NF G B * Q2b1LNF G B = 0 := by
  have hYV : (G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS * (G.U * Q21NF F B * G.W').reindex G.eS G.eQ = 0 := by
    rw [reindex_mul_reindex]
    have e : G.W₂ * R2botNF F eW W B * G.U⁻¹ * (G.U * Q21NF F B * G.W') =
        G.W₂ * (R2botNF F eW W B * Q21NF F B) * G.W' := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ G.hU]
    rw [e, hRQ0 B hB, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  have e1 := toRows₂_mul_of_toBlocks₂₁ ((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS)
    ((G.U * Q21NF F B * G.W').reindex G.eS G.eQ) (G_form_21 G hspan' hB)
  calc R2bb2NF G B * Q2b1LNF G B = (((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS).toBlocks₂₂ *
        ((G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toRows₂).toCols₁ := rfl
    _ = (((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS *
        (G.U * Q21NF F B * G.W').reindex G.eS G.eQ).toRows₂).toCols₁ := by rw [e1]
    _ = 0 := (congrArg (fun M => Matrix.toCols₁ (Matrix.toRows₂ M)) hYV).trans rfl

/-- The pointwise bound `rank 𝒩̃ + rank R_{2b,bot,2} + rank Q₁₂ ≤ |S_{2b}| + |S₁|`. -/
theorem rank_ntilde_le [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hRQ0 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    (NTildeNF G B).rank + (R2bb2NF G B).rank + (QNF F B).toBlocks₁₂.rank ≤
      Fintype.card (XI G.ε G.z0 ⊕ YI G.ε) + Fintype.card (XI F.ε F.z0 ⊕ YI F.ε) := by
  have t1 := R1top_Q12 hA hrk hspan hW0 hB
  have t2 := R2bb2_P2b1_Q12 G hA hrk hspan hspan' hW0 hB
  have t3 := R2bb2_Q2b1L G hRQ0 hspan' hB
  refine rank_sandwich_le (NTildeNF G B) (R2bb2NF G B) (QNF F B).toBlocks₁₂ ?_
  rw [NTildeNF, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, Matrix.mul_zero]
  rw [Matrix.mul_one, t1, t2, t3, Matrix.fromBlocks_zero]

/-- **`crk(𝒩̃) ≤ r_{1Q} + r_{1R}'`**. -/
theorem ntilde_crk [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hB₀ : B₀ ∈ L) (hB₁ : B₁ ∈ L) (hB₂ : B₂ ∈ L) (hB₀' : B₀' ∈ L) (hB₁' : B₁' ∈ L) (hB₂' : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hRQ0 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0) :
    crkL L (NTildeNF G) ≤ Fintype.card (YI F.ε) + Fintype.card (YI G.ε) := by
  obtain ⟨B, hB, e1, e2, e3⟩ := exists_generic (L := L) (NTildeL G) (Q12L F) (R2bb2L G)
  have H := rank_ntilde_le G hA hrk hspan hspan' hW0 hRQ0 hB
  have hs := card_XI_le_crk12 F hB₀ hB₁ hB₂
  have hs' := card_XI_le_crk22 G hB₀' hB₁' hB₂'
  have e1' : (NTildeNF G B).rank = crkL L (NTildeNF G) := e1
  have e2' : (QNF F B).toBlocks₁₂.rank = crkL L (Q12L F) := e2
  have e3' : (R2bb2NF G B).rank = crkL L (R2bb2NF G) := e3
  have hc1 : Fintype.card (XI G.ε G.z0 ⊕ YI G.ε) = Fintype.card (XI G.ε G.z0) + Fintype.card (YI G.ε) :=
    Fintype.card_sum
  have hc2 : Fintype.card (XI F.ε F.z0 ⊕ YI F.ε) = Fintype.card (XI F.ε F.z0) + Fintype.card (YI F.ε) :=
    Fintype.card_sum
  omega

/-! ### `d^col(𝒩̃)` and `d^row(𝒩̃)` -/

/-- **`d^col(𝒩̃) ≥ k_Q + d^col(Q_{2b,1L})`**. -/
theorem ntilde_dcol (hW : IsUnit W.det)
    (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hkt : dcolL L (R1NF F) = kt) : kt + dcolL L (Q2b1LNF G) ≤ dcolL L (NTildeNF G) := by
  have h1 := dcol_R1top_ge hW0 hW hkt
  have hb := ResTilde.colDim_blocks_le (m₁ := XI G.ε G.z0 ⊕ YI G.ε) (m₂ := Fin kt)
    (n₁ := XI F.ε F.z0 ⊕ YI F.ε) (n₂ := Fin G.kR) (K := K)
    (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (NTildeNF G)
    (P2b1NF G) (Q2b1LNF G) (R1topNF F eW W) (fun B _ => NTildeNF_eq G B)
  rw [← dcolL_eq, ← dcolL_eq, ← dcolL_eq] at hb
  omega

/-- **`d^row(𝒩̃) ≥ k_R' + d^row(R_{1,top})`**. -/
theorem ntilde_drow : G.kR + drowL L (R1topNF F eW W) ≤ drowL L (NTildeNF G) := by
  have h1 := drow_Q2b1L_ge G
  have hb := ResTilde.rowDim_blocks_le (m₁ := XI G.ε G.z0 ⊕ YI G.ε) (m₂ := Fin kt)
    (n₁ := XI F.ε F.z0 ⊕ YI F.ε) (n₂ := Fin G.kR) (K := K)
    (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (NTildeNF G)
    (P2b1NF G) (Q2b1LNF G) (R1topNF F eW W) (fun B _ => NTildeNF_eq G B)
  rw [← drowL_eq, ← drowL_eq, ← drowL_eq] at hb
  omega

end Stage2

end L23M
end KDV
