import KDV.Ineq
import KDV.ResidualCol

/-!
# Stage 1 of the Krylov reduction: the consequences of Lemma 2.2(3)

Let `L` be a space of `(r + c) × (r + b)` matrices over an algebraically closed field `K`, `dim L ≤ 4`, all ranks
`≤ r`, containing `A = diag(I_r, 0)`, with `N := ncrk(L) − r ≥ 1`; write `B = (P Q; R 0)`, `r_R = crk R(L)`,
`d_Q = d_col Q(L)`. Fix a compression `(U, V)` of `Q(L)` with adapted coordinates `D` (`Residual.Coords`), let
`C := span ⋃_{B ∈ L} R(B) V ⊆ K^c` (`Csp`), `k_t := dim C`, and fix adapted coordinates `DC` of `C` (`AdaptedC`,
with `T₂ : K^c → K^{c − k_t}` killing `C`). Put `R₂bot(B) := T₂_C R(B) E₂` and `Q₂₁(B) := T₂ Q(B) G₂` (linear in
`B`: `R₂botLin`, `Q₂₁Lin`).

* `ineq_v` **(v)**: if `dim V ≤ s + r₁` and some `B ∈ L` has `dim Q(B) U ≥ s`, then
  `3N + d_Q + 6 r_R + 5s − r₁ − 5 k_t ≤ 6r` (the residual space `𝓜` of `(U, V)` at a common generic point: `crk 𝓜 ≤
  r − r_R − s + k_t`; `d_Q + k_t ≤ d_col 𝓜 + dim V`; `ncrk 𝓜 ≥ N`; `[Tom26c, Theorem 1.4(3)]` for `𝓜`).
* `rank_split`: `rank R ≥ dim R(V) + rank(T₂_C R E₂)` when `R(V) ⊆ C`; `ineq_viii` **(viii)**: if some `B ∈ L` has
  `dim R(B) V ≥ k_t`, then `crk R₂bot(L) + k_t ≤ r_R`.
* `ineq_N2` **(N2)**: `N ≤ k_t + ncrk R₂bot(L)` (Lemma 3.1(2) of the MLNC library and the compression
  `(V + E₂ U', C + E₂_C V')` of `R(L)` built from a compression `(U', V')` of `R₂bot(L)`).
* `ineq_si` **(s-i)**: `d_col R(L) + 3N + 2 k_t ≤ 6 r_R` (`d_col R ≤ k_t + d_col R₂bot`, `dim R₂bot(L) ≤ 3`,
  `[Tom26c, Theorem 1.4(3)]` for `R₂bot(L)`, (viii) and (N2)).
* `R₂bot_mul_Q₂₁`, `R₂bot_A`, `Q₂₁_A`: `R₂bot(B) Q₂₁(B) = 0` on `L`, `R₂bot(A) = 0`, `Q₂₁(A) = 0`.
* `ineq_col` **(col)**: `d_col(L) ≤ r + d_col R(L)`.
-/

namespace KDV.Stage1

open MLNC Matrix Module KDV.EightFifths KDV.Alpha5

variable {K : Type} [Field K]

/-! ### Adapted coordinates of a subspace -/

/-- Adapted coordinates `K^ι = C ⊕ C'` for a subspace `C`: embeddings `E₁, E₂`, coordinate maps `T₁, T₂`, with `T₂`
killing `C` and `E₁` landing in `C`. -/
structure AdaptedC {ι : Type} [Fintype ι] [DecidableEq ι] (C : Submodule K (ι → K)) where
  /-- `dim C' = |ι| − dim C`. -/
  p' : ℕ
  E₁ : Matrix ι (Fin (finrank K C)) K
  E₂ : Matrix ι (Fin p') K
  T₁ : Matrix (Fin (finrank K C)) ι K
  T₂ : Matrix (Fin p') ι K
  hE : E₁ * T₁ + E₂ * T₂ = 1
  hT₁E₁ : T₁ * E₁ = 1
  hT₁E₂ : T₁ * E₂ = 0
  hT₂E₁ : T₂ * E₁ = 0
  hT₂E₂ : T₂ * E₂ = 1
  hC : ∀ v ∈ C, T₂ *ᵥ v = 0
  hE₁ : ∀ α, E₁ *ᵥ α ∈ C
  hp : finrank K C + p' = Fintype.card ι

theorem exists_adaptedC {ι : Type} [Fintype ι] [DecidableEq ι] (C : Submodule K (ι → K)) :
    Nonempty (AdaptedC C) := by
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, h11, h12, h21, h22, hC, hE₁, hp⟩ := Residual.exists_adapted C
  exact ⟨⟨p', E₁, E₂, T₁, T₂, hE, h11, h12, h21, h22, hC, hE₁, hp⟩⟩

theorem AdaptedC.split {ι : Type} [Fintype ι] [DecidableEq ι] {C : Submodule K (ι → K)} (DC : AdaptedC C)
    (x : ι → K) : x = DC.E₁ *ᵥ (DC.T₁ *ᵥ x) + DC.E₂ *ᵥ (DC.T₂ *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, DC.hE, Matrix.one_mulVec]

/-- `dim ker T₂ ≤ dim C`. -/
theorem AdaptedC.finrank_ker_le {ι : Type} [Fintype ι] [DecidableEq ι] {C : Submodule K (ι → K)}
    (DC : AdaptedC C) : finrank K (LinearMap.ker DC.T₂.mulVecLin) ≤ finrank K C := by
  have h1 := LinearMap.finrank_range_add_finrank_ker DC.T₂.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have e1 : DC.p' ≤ DC.T₂.rank := by
    have := Matrix.rank_mul_le_left DC.T₂ DC.E₂
    rw [DC.hT₂E₂, Matrix.rank_one, Fintype.card_fin] at this
    exact this
  have e2 : DC.T₂.rank = finrank K (LinearMap.range DC.T₂.mulVecLin) := rfl
  have hp := DC.hp
  omega

/-! ### Adapted coordinates of a compression -/

section Coords

variable {r b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- `E₁` lands in `V`. -/
theorem E₁_mem (D : Residual.Coords r b U V) (α : Fin (finrank K V) → K) : D.E₁ *ᵥ α ∈ V := by
  have hker : V = LinearMap.ker D.T₂.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro v hv
      rw [LinearMap.mem_ker]
      exact D.hV v hv
    · have h1 := LinearMap.finrank_range_add_finrank_ker D.T₂.mulVecLin
      rw [Module.finrank_fin_fun] at h1
      have e1 : D.p' ≤ D.T₂.rank := by
        have := Matrix.rank_mul_le_left D.T₂ D.E₂
        rw [D.hT₂E₂, Matrix.rank_one, Fintype.card_fin] at this
        exact this
      have e2 : D.T₂.rank = finrank K (LinearMap.range D.T₂.mulVecLin) := rfl
      have hp := D.hp
      omega
  have h : D.E₁ *ᵥ α ∈ LinearMap.ker D.T₂.mulVecLin := by
    rw [LinearMap.mem_ker]
    show D.T₂ *ᵥ (D.E₁ *ᵥ α) = 0
    rw [Matrix.mulVec_mulVec, D.hT₂E₁, Matrix.zero_mulVec]
  exact hker.ge h

theorem mem_eq (D : Residual.Coords r b U V) {v : Fin r → K} (hv : v ∈ V) : D.E₁ *ᵥ (D.T₁ *ᵥ v) = v := by
  have h : (D.E₁ * D.T₁ + D.E₂ * D.T₂) *ᵥ v = v := by rw [D.hE, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.hV v hv, Matrix.mulVec_zero,
    add_zero] at h
  exact h

/-- `R(V) = im (R E₁)`. -/
theorem map_eq_range (D : Residual.Coords r b U V) {m : Type} [Fintype m] (R : Matrix m (Fin r) K) :
    V.map R.mulVecLin = LinearMap.range (R * D.E₁).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨D.T₁ *ᵥ v, ?_⟩
    show (R * D.E₁) *ᵥ (D.T₁ *ᵥ v) = R *ᵥ v
    rw [← Matrix.mulVec_mulVec, mem_eq D hv]
  · rintro _ ⟨α, rfl⟩
    refine ⟨D.E₁ *ᵥ α, E₁_mem D α, ?_⟩
    show R *ᵥ (D.E₁ *ᵥ α) = (R * D.E₁) *ᵥ α
    rw [Matrix.mulVec_mulVec]

/-- `dim Q(U) ≤ rank Q₁₂` for `Q₁₂ = T₁ Q G₁`. -/
theorem finrank_map_U_le (D : Residual.Coords r b U V) {Q : Matrix (Fin r) (Fin b) K}
    (hQ : ∀ u ∈ U, Q *ᵥ u ∈ V) : finrank K (U.map Q.mulVecLin) ≤ (D.T₁ * Q * D.G₁).rank := by
  have hU : LinearMap.range D.G₁.mulVecLin = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨α, rfl⟩
      exact D.hU α
    · have := Matrix.rank_mul_le_right D.H₁ D.G₁
      rw [D.hH₁G₁, Matrix.rank_one, Fintype.card_fin] at this
      exact this
  have h1 : U.map Q.mulVecLin = LinearMap.range (Q * D.G₁).mulVecLin := by
    calc U.map Q.mulVecLin = (LinearMap.range D.G₁.mulVecLin).map Q.mulVecLin :=
          congrArg (fun S => Submodule.map Q.mulVecLin S) hU.symm
      _ = LinearMap.range (Q * D.G₁).mulVecLin := by
          rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hY := Residual.T₂_mul_G₁ D hQ
  have hEY := Residual.split_E D hY
  calc finrank K (U.map Q.mulVecLin) = (Q * D.G₁).rank :=
        congrArg (fun S : Submodule K (Fin r → K) => finrank K S) h1
    _ = (D.E₁ * (D.T₁ * (Q * D.G₁))).rank := by rw [hEY]
    _ ≤ (D.T₁ * (Q * D.G₁)).rank := Matrix.rank_mul_le_right _ _
    _ = (D.T₁ * Q * D.G₁).rank := by rw [Matrix.mul_assoc]

end Coords

/-! ### The space `C` and the blocks `R₂bot`, `Q₂₁` -/

section Blocks

variable {r c b : ℕ}

/-- `C = span ⋃_{B ∈ L} R(B) V ⊆ K^c`, the span of the column spaces of `R₁ = R E₁`. -/
noncomputable def Csp (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (V : Submodule K (Fin r → K)) :
    Submodule K (Fin c → K) :=
  Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    (V.map B.toBlocks₂₁.mulVecLin : Set (Fin c → K)))

theorem map_le_Csp {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)} {V : Submodule K (Fin r → K)}
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) : V.map B.toBlocks₂₁.mulVecLin ≤ Csp L V :=
  fun _ hx => Submodule.subset_span (Set.mem_biUnion hB hx)

variable {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)} {C : Submodule K (Fin c → K)}

/-- `B ↦ R₂bot(B) = T₂_C R(B) E₂`. -/
noncomputable def R₂botLin (D : Residual.Coords r b U V) (DC : AdaptedC C) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin DC.p') (Fin D.p') K where
  toFun B := DC.T₂ * B.toBlocks₂₁ * D.E₂
  map_add' A B := by
    show DC.T₂ * (A.toBlocks₂₁ + B.toBlocks₂₁) * D.E₂ =
      DC.T₂ * A.toBlocks₂₁ * D.E₂ + DC.T₂ * B.toBlocks₂₁ * D.E₂
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by
    show DC.T₂ * (t • A.toBlocks₂₁) * D.E₂ = t • (DC.T₂ * A.toBlocks₂₁ * D.E₂)
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- `B ↦ Q₂₁(B) = T₂ Q(B) G₂`. -/
noncomputable def Q₂₁Lin (D : Residual.Coords r b U V) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin D.p') (Fin D.q) K where
  toFun B := D.T₂ * B.toBlocks₁₂ * D.G₂
  map_add' A B := by
    show D.T₂ * (A.toBlocks₁₂ + B.toBlocks₁₂) * D.G₂ = D.T₂ * A.toBlocks₁₂ * D.G₂ + D.T₂ * B.toBlocks₁₂ * D.G₂
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by
    show D.T₂ * (t • A.toBlocks₁₂) * D.G₂ = t • (D.T₂ * A.toBlocks₁₂ * D.G₂)
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- `B ↦ R₁(B) = R(B) E₁`. -/
noncomputable def R₁Lin (D : Residual.Coords r b U V) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin c) (Fin (finrank K V)) K where
  toFun B := B.toBlocks₂₁ * D.E₁
  map_add' A B := by
    show (A.toBlocks₂₁ + B.toBlocks₂₁) * D.E₁ = A.toBlocks₂₁ * D.E₁ + B.toBlocks₂₁ * D.E₁
    rw [Matrix.add_mul]
  map_smul' t A := by
    show (t • A.toBlocks₂₁) * D.E₁ = t • (A.toBlocks₂₁ * D.E₁)
    rw [Matrix.smul_mul]

/-- `B ↦ Q₁₂(B) = T₁ Q(B) G₁`. -/
noncomputable def Q₁₂Lin (D : Residual.Coords r b U V) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin (finrank K V)) (Fin (finrank K U)) K where
  toFun B := D.T₁ * B.toBlocks₁₂ * D.G₁
  map_add' A B := by
    show D.T₁ * (A.toBlocks₁₂ + B.toBlocks₁₂) * D.G₁ = D.T₁ * A.toBlocks₁₂ * D.G₁ + D.T₁ * B.toBlocks₁₂ * D.G₁
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by
    show D.T₁ * (t • A.toBlocks₁₂) * D.G₁ = t • (D.T₁ * A.toBlocks₁₂ * D.G₁)
    rw [Matrix.mul_smul, Matrix.smul_mul]

theorem R₂botLin_apply (D : Residual.Coords r b U V) (DC : AdaptedC C) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    R₂botLin D DC B = DC.T₂ * B.toBlocks₂₁ * D.E₂ := rfl

theorem Q₂₁Lin_apply (D : Residual.Coords r b U V) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Q₂₁Lin D B = D.T₂ * B.toBlocks₁₂ * D.G₂ := rfl

/-- `T₂_C R E₁ = 0` when `R(V) ⊆ C`. -/
theorem T₂_mul_R_mul_E₁ (D : Residual.Coords r b U V) (DC : AdaptedC C) {R : Matrix (Fin c) (Fin r) K}
    (hR : V.map R.mulVecLin ≤ C) : DC.T₂ * R * D.E₁ = 0 := by
  have h : ∀ w, (DC.T₂ * R * D.E₁) *ᵥ w = 0 := fun w => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact DC.hC _ (hR (Submodule.mem_map_of_mem (E₁_mem D w)))
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- `T₂_C R = T₂_C R E₂ T₂` when `R(V) ⊆ C`. -/
theorem T₂R_eq (D : Residual.Coords r b U V) (DC : AdaptedC C) {R : Matrix (Fin c) (Fin r) K}
    (hR : V.map R.mulVecLin ≤ C) : DC.T₂ * R = DC.T₂ * R * D.E₂ * D.T₂ := by
  calc DC.T₂ * R = DC.T₂ * R * (D.E₁ * D.T₁ + D.E₂ * D.T₂) := by rw [D.hE, Matrix.mul_one]
    _ = DC.T₂ * R * D.E₁ * D.T₁ + DC.T₂ * R * D.E₂ * D.T₂ := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = DC.T₂ * R * D.E₂ * D.T₂ := by rw [T₂_mul_R_mul_E₁ D DC hR, Matrix.zero_mul, zero_add]

end Blocks

/-! ### General facts -/

/-- **The block-triangular rank bound**: `rank R ≥ dim R(V) + rank(T₂_C R E₂)` when `R(V) ⊆ C`. -/
theorem rank_split {m : Type} [Fintype m] [DecidableEq m] {C : Submodule K (m → K)} (DC : AdaptedC C)
    {n p : Type} [Fintype n] [Fintype p] (R : Matrix m n K) (V : Submodule K (n → K))
    (hRV : V.map R.mulVecLin ≤ C) (E₂ : Matrix n p K) :
    finrank K (V.map R.mulVecLin) + (DC.T₂ * R * E₂).rank ≤ R.rank := by
  have h := Residual.finrank_map_add_inf_ker_le DC.T₂.mulVecLin (LinearMap.range R.mulVecLin)
  have h1 : V.map R.mulVecLin ≤ LinearMap.range R.mulVecLin ⊓ LinearMap.ker DC.T₂.mulVecLin := by
    intro x hx
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · obtain ⟨v, -, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨v, rfl⟩
    · rw [LinearMap.mem_ker]
      exact DC.hC x (hRV hx)
  have h2 : LinearMap.range (DC.T₂ * R * E₂).mulVecLin ≤
      (LinearMap.range R.mulVecLin).map DC.T₂.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    refine ⟨R *ᵥ (E₂ *ᵥ w), ⟨E₂ *ᵥ w, rfl⟩, ?_⟩
    show DC.T₂ *ᵥ (R *ᵥ (E₂ *ᵥ w)) = (DC.T₂ * R * E₂) *ᵥ w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  have e1 : (DC.T₂ * R * E₂).rank = finrank K (LinearMap.range (DC.T₂ * R * E₂).mulVecLin) := rfl
  have e2 : R.rank = finrank K (LinearMap.range R.mulVecLin) := rfl
  omega

/-- The maximal rank of a space of matrices is attained. -/
theorem exists_crk {p q : ℕ} (S : Submodule K (Matrix (Fin p) (Fin q) K)) : ∃ X ∈ S, X.rank = crk S := by
  obtain ⟨X, hX, h⟩ := Nat.sSup_mem (s := (fun X : Matrix (Fin p) (Fin q) K => X.rank) '' (S : Set _))
    ⟨0, 0, S.zero_mem, Matrix.rank_zero⟩ ⟨_, by rintro _ ⟨Y, -, rfl⟩; exact Y.rank_le_card_width⟩
  exact ⟨X, hX, h⟩

/-- A space of rank-`≤ r` matrices with `ncrk ≥ r + 1` has `r ≥ 1`. -/
theorem one_le_r {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) : 1 ≤ r := by
  by_contra h0
  have hr0 : r = 0 := by omega
  have h := HigherId2.ncrk_reindex_le (L : Set _) (⊤ : Submodule K (Fin r ⊕ Fin b → K))
    (⊥ : Submodule K (Fin r ⊕ Fin c → K)) (by
    intro B hB u _
    have hrk' : finrank K (LinearMap.range B.mulVecLin) = 0 := by
      have := hrk B hB
      change finrank K (LinearMap.range B.mulVecLin) ≤ r at this
      omega
    rw [Submodule.finrank_eq_zero] at hrk'
    have hu : B *ᵥ u ∈ LinearMap.range B.mulVecLin := ⟨u, rfl⟩
    rwa [hrk'] at hu)
  rw [finrank_bot, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at h
  have hN' : r + 1 ≤ ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) := hN
  omega

/-- A linear image of `L` killing a nonzero member of `L` has smaller dimension. -/
theorem finrank_map_succ_le {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [FiniteDimensional K M] (L : Submodule K M) (f : M →ₗ[K] N) {A : M} (hA : A ∈ L) (hA0 : A ≠ 0)
    (hfA : f A = 0) : finrank K (L.map f) + 1 ≤ finrank K L := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict L)
  rw [LinearMap.range_domRestrict] at h
  have hpos : 0 < finrank K (LinearMap.ker (f.domRestrict L)) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    have hmem : (⟨A, hA⟩ : L) ∈ LinearMap.ker (f.domRestrict L) := by
      rw [LinearMap.mem_ker]
      exact hfA
    rw [hbot, Submodule.mem_bot] at hmem
    exact hA0 (congrArg Subtype.val hmem)
  omega

theorem A_ne_zero {r c b : ℕ} (hr : 1 ≤ r) :
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ≠ 0 := by
  intro h
  have := congrArg (fun M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => M (Sum.inl ⟨0, hr⟩) (Sum.inl ⟨0, hr⟩)) h
  simp at this

/-! ### The inequalities -/

section Ineqs

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-- **(v)**: `3N + d_Q + 6 r_R + 5s − r₁ − 5 k_t ≤ 6r`, for a compression `(U, V)` of `Q(L)` with
`dim V ≤ s + r₁` and `dim Q(B) U ≥ s` for some `B ∈ L`. -/
theorem ineq_v (h3 : H_span3) [IsAlgClosed K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hN : r + 1 ≤ ncrkB L) (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) {s r₁ : ℕ}
    (hV : finrank K V ≤ s + r₁) (hc : ∃ B ∈ L, s ≤ finrank K (U.map B.toBlocks₁₂.mulVecLin)) :
    3 * ((ncrkB L : ℤ) - r) + dcol (Qsp L) + 6 * crk (Rsp L) + 5 * s - r₁ - 5 * finrank K (Csp L V) ≤ 6 * r := by
  classical
  have hHI := fun B (hB : B ∈ L) => MLNC.lem_higher_id K r c b L hA hrk B hB
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 1
  have hr := one_le_r L hrk hN
  obtain ⟨D⟩ := Residual.exists_coords (K := K) U V
  let 𝓜 := (Residual.resSpace D L).map (Matrix.reindexLinearEquiv K K finSumFinEquiv finSumFinEquiv).toLinearMap
  have hcar : (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' (Residual.resSpace D L : Set _) := by
    simp only [𝓜, Submodule.map_coe]
    rfl
  obtain ⟨-, hdimM, hcomp, -, hpt, -⟩ := Residual.residual_explicit L hA hr hS hRQ hRPQ hQ D
  -- `dim 𝓜 ≤ 3`
  have hdim𝓜 : finrank K 𝓜 ≤ 3 := by
    have h2 : finrank K 𝓜 = finrank K (Residual.resSpace D L) := LinearEquiv.finrank_map_eq _ _
    omega
  -- `ncrk L ≤ r + ncrk 𝓜`
  have hn𝓜 : ncrkB L ≤ r + ncrkS 𝓜 := by
    have hc := Popcount.hasComp_ncrk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K))
    rw [hcar] at hc
    have h := hcomp _ (Residual.hasComp_of_reindex finSumFinEquiv finSumFinEquiv _ hc)
    rw [← hcar] at h
    exact h
  -- `crk 𝓜` is the maximal rank on the residual space
  have hsup : crk 𝓜 = sSup ((fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) ''
      (Residual.resSpace D L : Set _)) := by
    show sSup ((fun X : Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K => X.rank) '' (𝓜 : Set _)) = _
    rw [hcar]
    exact Residual.sSup_rank_reindex _ _ _
  -- column spans: `d_Q + k_t ≤ d_col 𝓜 + dim V`
  obtain ⟨-, -, hcol⟩ := Residual.residual_dcol L hS hQ D
  have hcol' : finrank K (Residual.colSpan (Residual.resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c)
      (Fin (finrank K V) ⊕ Fin D.q) K))) ≤ dcol 𝓜 := by
    show _ ≤ finrank K (Residual.colSpan (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)))
    rw [hcar]
    exact Residual.finrank_colSpan_le_reindex _ _ _
  have hQcol : finrank K (Residual.colSpan ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      B.toBlocks₁₂) '' (L : Set _))) = dcol (Qsp L) := rfl
  have hRcol : finrank K (Csp L V) ≤ finrank K (Residual.colSpan ((fun B : Matrix (Fin r ⊕ Fin c)
      (Fin r ⊕ Fin b) K => B.toBlocks₂₁ * D.E₁) '' (L : Set _))) := by
    apply Submodule.finrank_mono
    unfold Csp Residual.colSpan
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨B, hB, hx⟩ := hx
    have hx' : x ∈ LinearMap.range (B.toBlocks₂₁ * D.E₁).mulVecLin := by
      rw [← map_eq_range D]
      exact hx
    apply Submodule.subset_span
    simp only [Set.mem_iUnion]
    exact ⟨_, ⟨B, hB, rfl⟩, hx'⟩
  -- `[Tom26c, Theorem 1.4(3)]` for `𝓜`
  have hS3 : (dcol 𝓜 : ℤ) ≤ 3 * (2 * crk 𝓜 - ncrkS 𝓜) := (h3 K _ _ 𝓜 hdim𝓜).1
  -- a common generic point for `𝓜`, `R` and `Q₁₂`
  obtain ⟨B₃, hB₃, hk₃⟩ := hc
  have hk₃' : s ≤ (Q₁₂Lin D B₃).rank := hk₃.trans (finrank_map_U_le D (hQ B₃ hB₃))
  obtain ⟨_, ⟨B₁, hB₁, rfl⟩, hk₁⟩ := Nat.sSup_mem
    (s := (fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) ''
      (Residual.resSpace D L : Set _))
    ⟨0, 0, zero_mem _, Matrix.rank_zero⟩
    ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
  obtain ⟨X₂, hX₂, hk₂⟩ := exists_crk (Rsp L)
  obtain ⟨B₂, hB₂, rfl⟩ := Submodule.mem_map.mp hX₂
  obtain ⟨B, hB, g1, g2, g3⟩ := Residual.exists_generic3 L (Residual.resLin D) (Span1.TR K r c b) (Q₁₂Lin D)
    hB₁ hB₂ hB₃ hk₁.symm.le hk₂.ge hk₃'
  change sSup ((fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) ''
    (Residual.resSpace D L : Set _)) ≤ (Residual.resM D B).rank at g1
  change crk (Rsp L) ≤ B.toBlocks₂₁.rank at g2
  change s ≤ (D.T₁ * B.toBlocks₁₂ * D.G₁).rank at g3
  have hB' := hpt B hB
  have hR1 : (B.toBlocks₂₁ * D.E₁).rank ≤ finrank K (Csp L V) := by
    have h := Submodule.finrank_mono (map_le_Csp (V := V) hB)
    rw [map_eq_range D] at h
    exact h
  omega

/-- **(viii)**: `crk R₂bot(L) + k_t ≤ r_R`, if some `B ∈ L` has `dim R(B) V ≥ k_t`. -/
theorem ineq_viii [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (D : Residual.Coords r b U V) (DC : AdaptedC (Csp L V))
    (he : ∃ B ∈ L, finrank K (Csp L V) ≤ finrank K (V.map B.toBlocks₂₁.mulVecLin)) :
    crk (L.map (R₂botLin D DC)) + finrank K (Csp L V) ≤ crk (Rsp L) := by
  classical
  obtain ⟨B₂, hB₂, hk₂⟩ := he
  obtain ⟨X₁, hX₁, hrk₁⟩ := exists_crk (L.map (R₂botLin D DC))
  obtain ⟨B₁, hB₁, rfl⟩ := Submodule.mem_map.mp hX₁
  rw [map_eq_range D] at hk₂
  obtain ⟨B, hB, g1, g2, -⟩ := Residual.exists_generic3 L (R₂botLin D DC) (R₁Lin D) (R₁Lin D) hB₁ hB₂ hB₂
    hrk₁.ge (show finrank K (Csp L V) ≤ (R₁Lin D B₂).rank from hk₂) (Nat.zero_le _)
  change crk (L.map (R₂botLin D DC)) ≤ (DC.T₂ * B.toBlocks₂₁ * D.E₂).rank at g1
  change finrank K (Csp L V) ≤ (B.toBlocks₂₁ * D.E₁).rank at g2
  have hs := rank_split DC B.toBlocks₂₁ V (map_le_Csp hB) D.E₂
  rw [map_eq_range D] at hs
  have hle := le_crk (Rsp L) (Submodule.mem_map.mpr ⟨B, hB, rfl⟩ : B.toBlocks₂₁ ∈ Rsp L)
  have e : finrank K (LinearMap.range (B.toBlocks₂₁ * D.E₁).mulVecLin) = (B.toBlocks₂₁ * D.E₁).rank := rfl
  omega

/-- **(N2)**: `N ≤ k_t + ncrk R₂bot(L)`. -/
theorem ineq_N2 [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (D : Residual.Coords r b U V)
    (DC : AdaptedC (Csp L V)) :
    (ncrkB L : ℤ) - r ≤ finrank K (Csp L V) + ncrkS (L.map (R₂botLin D DC)) := by
  obtain ⟨-, hHI2⟩ := lem_higher_id_2 K r c b L hA hrk
  have h1 : ncrkB L ≤ r + ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) ''
      (L : Set _)) :=
    hHI2.trans (Nat.add_le_add_left (min_le_right _ _) _)
  have h2 : ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)) ≤
      finrank K (Csp L V) + ncrkS (L.map (R₂botLin D DC)) := by
    apply Popcount.ncrk_le_of_hasComp
    obtain ⟨U', V', hUV', hk⟩ := Popcount.hasComp_ncrk
      ((L.map (R₂botLin D DC) : Submodule K (Matrix (Fin DC.p') (Fin D.p') K)) :
        Set (Matrix (Fin DC.p') (Fin D.p') K))
    refine ⟨V ⊔ U'.map D.E₂.mulVecLin, Csp L V ⊔ V'.map DC.E₂.mulVecLin, ?_, ?_⟩
    · intro X hX u hu
      obtain ⟨B, hB, rfl⟩ := hX
      obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hw
      have hmem : DC.T₂ * B.toBlocks₂₁ * D.E₂ ∈ L.map (R₂botLin D DC) := Submodule.mem_map_of_mem hB
      have hV' : (DC.T₂ * B.toBlocks₂₁ * D.E₂) *ᵥ u' ∈ V' := hUV' _ hmem u' hu'
      have hsplit := DC.split (B.toBlocks₂₁ *ᵥ (D.E₂ *ᵥ u'))
      show B.toBlocks₂₁ *ᵥ (v + D.E₂ *ᵥ u') ∈ Csp L V ⊔ V'.map DC.E₂.mulVecLin
      rw [Matrix.mulVec_add, hsplit]
      have hT : DC.T₂ *ᵥ (B.toBlocks₂₁ *ᵥ (D.E₂ *ᵥ u')) ∈ V' := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        exact hV'
      have hm2 : DC.E₂ *ᵥ (DC.T₂ *ᵥ (B.toBlocks₂₁ *ᵥ (D.E₂ *ᵥ u'))) ∈ V'.map DC.E₂.mulVecLin :=
        Submodule.mem_map_of_mem hT
      have hm1 : B.toBlocks₂₁ *ᵥ v ∈ Csp L V := map_le_Csp hB (Submodule.mem_map_of_mem hv)
      exact add_mem (Submodule.mem_sup_left hm1)
        (add_mem (Submodule.mem_sup_left (DC.hE₁ _)) (Submodule.mem_sup_right hm2))
    · rw [Fintype.card_fin] at hk
      rw [Fintype.card_fin]
      change finrank K V' + (D.p' - finrank K U') ≤ ncrkS (L.map (R₂botLin D DC)) at hk
      have hd1 : finrank K (Csp L V ⊔ V'.map DC.E₂.mulVecLin : Submodule K (Fin c → K)) ≤
          finrank K (Csp L V) + finrank K V' :=
        (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          (Nat.add_le_add_left (Submodule.finrank_map_le _ _) _)
      have hinf : V ⊓ U'.map D.E₂.mulVecLin = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_inf] at hx
        obtain ⟨hxV, hxU⟩ := hx
        obtain ⟨u', -, rfl⟩ := Submodule.mem_map.mp hxU
        have h0 : D.T₂ *ᵥ (D.E₂ *ᵥ u') = 0 := D.hV _ hxV
        rw [Matrix.mulVec_mulVec, D.hT₂E₂, Matrix.one_mulVec] at h0
        rw [Submodule.mem_bot]
        show D.E₂ *ᵥ u' = 0
        rw [h0, Matrix.mulVec_zero]
      have hmapE : finrank K U' ≤ finrank K (U'.map D.E₂.mulVecLin) := by
        have h := Submodule.finrank_map_le D.T₂.mulVecLin (U'.map D.E₂.mulVecLin)
        rwa [← Submodule.map_comp, ← Matrix.mulVecLin_mul, D.hT₂E₂, Matrix.mulVecLin_one,
          Submodule.map_id] at h
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq V (U'.map D.E₂.mulVecLin)
      rw [hinf, finrank_bot] at hsum
      have hp := D.hp
      omega
  omega

/-- `d_col R(L) ≤ k_t + d_col R₂bot(L)`. -/
theorem dcol_R_le (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D : Residual.Coords r b U V)
    (DC : AdaptedC (Csp L V)) : dcol (Rsp L) ≤ finrank K (Csp L V) + dcol (L.map (R₂botLin D DC)) := by
  have h1 := Residual.finrank_le_map_add DC.T₂.mulVecLin
    (Submodule.span K (⋃ X ∈ (Rsp L : Set (Matrix (Fin c) (Fin r) K)), Set.range X.mulVecLin))
  have h2 : (Submodule.span K (⋃ X ∈ (Rsp L : Set (Matrix (Fin c) (Fin r) K)), Set.range X.mulVecLin)).map
      DC.T₂.mulVecLin ≤ Submodule.span K (⋃ X ∈ (L.map (R₂botLin D DC) : Set (Matrix (Fin DC.p') (Fin D.p') K)),
        Set.range X.mulVecLin) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, hX, w, rfl⟩ := hx
    obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hX
    apply Submodule.subset_span
    simp only [Set.mem_iUnion]
    refine ⟨R₂botLin D DC B, Submodule.mem_map_of_mem hB, D.T₂ *ᵥ w, ?_⟩
    show (DC.T₂ * B.toBlocks₂₁ * D.E₂) *ᵥ (D.T₂ *ᵥ w) = DC.T₂ *ᵥ (B.toBlocks₂₁ *ᵥ w)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← T₂R_eq D DC (map_le_Csp hB)]
  have h3 : finrank K ((Submodule.span K (⋃ X ∈ (Rsp L : Set (Matrix (Fin c) (Fin r) K)),
      Set.range X.mulVecLin)).map DC.T₂.mulVecLin) ≤ dcol (L.map (R₂botLin D DC)) :=
    Submodule.finrank_mono h2
  have h1' : dcol (Rsp L) ≤ finrank K ((Submodule.span K (⋃ X ∈ (Rsp L : Set (Matrix (Fin c) (Fin r) K)),
      Set.range X.mulVecLin)).map DC.T₂.mulVecLin) + finrank K (LinearMap.ker DC.T₂.mulVecLin) := h1
  have h4 := DC.finrank_ker_le
  omega

/-- **(s-i)**: `d_col R(L) + 3N + 2 k_t ≤ 6 r_R`. -/
theorem ineq_si (h3 : H_span3) [IsAlgClosed K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hN : r + 1 ≤ ncrkB L) (D : Residual.Coords r b U V) (DC : AdaptedC (Csp L V))
    (he : ∃ B ∈ L, finrank K (Csp L V) ≤ finrank K (V.map B.toBlocks₂₁.mulVecLin)) :
    (dcol (Rsp L) : ℤ) + 3 * ((ncrkB L : ℤ) - r) + 2 * finrank K (Csp L V) ≤ 6 * crk (Rsp L) := by
  have h8 := ineq_viii L D DC he
  have hN2 := ineq_N2 L hA hrk D DC
  have hd := dcol_R_le L D DC
  have hr := one_le_r L hrk hN
  have hdim3 : finrank K (L.map (R₂botLin D DC)) ≤ 3 := by
    have h := finrank_map_succ_le L (R₂botLin D DC) hA (A_ne_zero hr) (by
      show DC.T₂ * (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K).toBlocks₂₁ * D.E₂ = 0
      rw [Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_zero, Matrix.zero_mul])
    omega
  have hS : (dcol (L.map (R₂botLin D DC)) : ℤ) ≤
      3 * (2 * crk (L.map (R₂botLin D DC)) - ncrkS (L.map (R₂botLin D DC))) :=
    (h3 K _ _ (L.map (R₂botLin D DC)) hdim3).1
  omega

/-- **Interface**: `R₂bot(B) Q₂₁(B) = 0` for `B ∈ L`. -/
theorem R₂bot_mul_Q₂₁ [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (D : Residual.Coords r b U V)
    (DC : AdaptedC (Csp L V)) : ∀ B ∈ L, R₂botLin D DC B * Q₂₁Lin D B = 0 := by
  intro B hB
  have hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := by
    simpa using (MLNC.lem_higher_id K r c b L hA hrk B hB).2 0
  show DC.T₂ * B.toBlocks₂₁ * D.E₂ * (D.T₂ * B.toBlocks₁₂ * D.G₂) = 0
  calc DC.T₂ * B.toBlocks₂₁ * D.E₂ * (D.T₂ * B.toBlocks₁₂ * D.G₂)
      = DC.T₂ * B.toBlocks₂₁ * D.E₂ * D.T₂ * B.toBlocks₁₂ * D.G₂ := by simp only [Matrix.mul_assoc]
    _ = DC.T₂ * B.toBlocks₂₁ * B.toBlocks₁₂ * D.G₂ := by rw [← T₂R_eq D DC (map_le_Csp hB)]
    _ = 0 := by rw [Matrix.mul_assoc DC.T₂, hRQ, Matrix.mul_zero, Matrix.zero_mul]

/-- **Interface**: `R₂bot(A) = 0`. -/
theorem R₂bot_A (D : Residual.Coords r b U V) {C : Submodule K (Fin c → K)} (DC : AdaptedC C) :
    R₂botLin D DC (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) = 0 := by
  show DC.T₂ * (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K).toBlocks₂₁ * D.E₂ = 0
  rw [Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_zero, Matrix.zero_mul]

/-- **Interface**: `Q₂₁(A) = 0`. -/
theorem Q₂₁_A (D : Residual.Coords r b U V) :
    Q₂₁Lin (c := c) D (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) = 0 := by
  show D.T₂ * (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K).toBlocks₁₂ * D.G₂ = 0
  rw [Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.zero_mul]

/-- **(col)**: `d_col(L) ≤ r + d_col R(L)`. -/
theorem ineq_col [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) :
    (finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range B.mulVecLin)) : ℤ) ≤ r + dcol (Rsp L) := by
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (MLNC.lem_higher_id K r c b L hA hrk B hB).1
  let g : (Fin r ⊕ Fin c → K) →ₗ[K] (Fin c → K) := LinearMap.funLeft K K Sum.inr
  have h1 := Residual.finrank_le_map_add g (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c)
    (Fin r ⊕ Fin b) K)), Set.range B.mulVecLin))
  have h2 : (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range B.mulVecLin)).map g ≤
      Submodule.span K (⋃ X ∈ (Rsp L : Set (Matrix (Fin c) (Fin r) K)), Set.range X.mulVecLin) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨B, hB, w, rfl⟩ := hx
    apply Submodule.subset_span
    simp only [Set.mem_iUnion]
    refine ⟨B.toBlocks₂₁, Submodule.mem_map_of_mem hB, w ∘ Sum.inl, ?_⟩
    have key : B *ᵥ w = Sum.elim (B.toBlocks₁₁ *ᵥ (w ∘ Sum.inl) + B.toBlocks₁₂ *ᵥ (w ∘ Sum.inr))
        (B.toBlocks₂₁ *ᵥ (w ∘ Sum.inl) + B.toBlocks₂₂ *ᵥ (w ∘ Sum.inr)) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
      exact Matrix.fromBlocks_mulVec _ _ _ _ _
    show B.toBlocks₂₁ *ᵥ (w ∘ Sum.inl) = (B *ᵥ w) ∘ Sum.inr
    rw [key, hS B hB, Matrix.zero_mulVec, add_zero]
    all_goals rfl
  have h2' : finrank K ((Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range B.mulVecLin)).map g) ≤ dcol (Rsp L) := Submodule.finrank_mono h2
  have h3 : finrank K (LinearMap.ker g) ≤ r := by
    have hle : LinearMap.ker g ≤ LinearMap.range
        (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) (0 : Matrix (Fin c) (Fin r) K)).mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      refine ⟨x ∘ Sum.inl, ?_⟩
      show Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) (0 : Matrix (Fin c) (Fin r) K) *ᵥ (x ∘ Sum.inl) = x
      rw [Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec]
      funext i
      rcases i with i | j
      · rfl
      · exact (congrFun hx j).symm
    have h := Submodule.finrank_mono hle
    have h' := Matrix.rank_le_card_width
      (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) (0 : Matrix (Fin c) (Fin r) K))
    rw [Fintype.card_fin] at h'
    exact h.trans h'
  omega

end Ineqs

end KDV.Stage1
