import KDV.L23MD

/-!
# Lemma 2.3(4)–(5): `dim ≤ 3` and the compression sizes of `𝒩_BIG` and `𝒩̃`

* `hasComp_res`: for `X = (P Q; R 0)` with `Q₂₂ = 0`, covering the rows `ι₁` and the columns `ι₂` turns a compression
  of the residual `(P₂₁ Q₂₁; R₁ 0)` (`resX`) into one of `X`, `|ι₁| + |ι₂|` larger.
* `nbig_ncrk`: in the second-stage coordinates (`diag(Sb, Wb) B diag(Sbi, Tb)`, reindexed), the residual of the
  compression `(S₁ ⊕ S_{2a}, F^{k_R'})` is `𝒩_BIG` with zero rows added (`res₂_eq`), so `ncrk(L) ≤ r + ncrk(𝒩_BIG)`.
* `ntilde_ncrk`: covering the `a` columns `S_{2a}` of `𝒩_BIG` leaves `𝒩̃` with zero rows added, so
  `ncrk(𝒩_BIG) ≤ a + ncrk(𝒩̃)`.
* `nbig_dim`, `ntilde_dim`: `𝒩_BIG` and `𝒩̃` are linear in `B` and vanish at `A`, so their spans have dimension `≤ 3`.
-/

namespace KDV
namespace L23M

open Matrix Module MLNC NF SyzGen

variable {K : Type} [Field K]

/-! ### Generic lemmas -/

omit [Field K] in
theorem reindex_fromBlocks {m₁ m₂ n₁ n₂ m₁' m₂' n₁' n₂' : Type} (e₁ : m₁ ≃ m₁') (e₂ : m₂ ≃ m₂') (f₁ : n₁ ≃ n₁')
    (f₂ : n₂ ≃ n₂') (A : Matrix m₁ n₁ K) (B : Matrix m₁ n₂ K) (C : Matrix m₂ n₁ K) (D : Matrix m₂ n₂ K) :
    (Matrix.fromBlocks A B C D).reindex (Equiv.sumCongr e₁ e₂) (Equiv.sumCongr f₁ f₂) =
      Matrix.fromBlocks (A.reindex e₁ f₁) (B.reindex e₁ f₂) (C.reindex e₂ f₁) (D.reindex e₂ f₂) := by
  ext (i | i) (j | j) <;> rfl

/-- Compressions are transported by reindexing. -/
theorem hasComp_push {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] (e₁ : m ≃ m')
    (e₂ : n ≃ n') (S : Set (Matrix m n K)) {k : ℕ} (h : Popcount.HasComp S k) :
    Popcount.HasComp ((Matrix.reindex e₁ e₂) '' S) k := by
  refine Residual.hasComp_of_reindex e₁.symm e₂.symm _ ?_
  rw [Set.image_image]
  have e : (fun X : Matrix m n K => Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ X)) = id := by
    funext X
    exact reindex_symm_reindex' e₁.symm e₂.symm X
  rw [e, Set.image_id]
  exact h

/-- `ncrk(L) ≤ k` from a compression of `L` of size `k`. -/
theorem ncrkB_le {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) {k : ℕ}
    (h : Popcount.HasComp (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) k) : EightFifths.ncrkB L ≤ k :=
  Popcount.ncrk_le_of_hasComp _ (hasComp_push finSumFinEquiv finSumFinEquiv _ h)

theorem hasComp_ncrkL {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) {m n : Type}
    [Fintype m] [Fintype n] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    Popcount.HasComp (M '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) (NF.ncrkL L M) := by
  refine Residual.hasComp_of_reindex (Fintype.equivFin _) (Fintype.equivFin _) _ ?_
  rw [Set.image_image]
  exact Popcount.hasComp_ncrk _

theorem ncrkL_le {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) {m n : Type}
    [Fintype m] [Fintype n] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) {k : ℕ}
    (h : Popcount.HasComp (M '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) k) : NF.ncrkL L M ≤ k := by
  have := hasComp_push (Fintype.equivFin m) (Fintype.equivFin n) _ h
  rw [Set.image_image] at this
  exact Popcount.ncrk_le_of_hasComp _ this

section Res

variable {ι₁ ι₂ γ κ μ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype γ] [Fintype κ] [Fintype μ]

/-- The residual `(P₂₁ Q₂₁; R₁ 0)` of `X = (P Q; R *)` for the compression `(ι₁, κ)`. -/
def resX (X : Matrix ((ι₁ ⊕ ι₂) ⊕ γ) ((ι₁ ⊕ ι₂) ⊕ (κ ⊕ μ)) K) : Matrix (ι₂ ⊕ γ) (ι₁ ⊕ κ) K :=
  Matrix.fromBlocks X.toBlocks₁₁.toBlocks₂₁ X.toBlocks₁₂.toBlocks₂₁ X.toBlocks₂₁.toCols₁ 0

omit [Fintype ι₁] [Fintype ι₂] [Fintype γ] [Fintype κ] [Fintype μ] in
/-- `(ι₁ ⊕ ι₂) ⊕ (κ ⊕ μ) ≃ ι₂ ⊕ ((ι₁ ⊕ κ) ⊕ μ)`. -/
def colE : (ι₁ ⊕ ι₂) ⊕ (κ ⊕ μ) ≃ ι₂ ⊕ ((ι₁ ⊕ κ) ⊕ μ) where
  toFun
    | .inl (.inl a) => .inr (.inl (.inl a))
    | .inl (.inr b) => .inl b
    | .inr (.inl k) => .inr (.inl (.inr k))
    | .inr (.inr m) => .inr (.inr m)
  invFun
    | .inl b => .inl (.inr b)
    | .inr (.inl (.inl a)) => .inl (.inl a)
    | .inr (.inl (.inr k)) => .inr (.inl k)
    | .inr (.inr m) => .inr (.inr m)
  left_inv x := by rcases x with (a | b) | (k | m) <;> rfl
  right_inv y := by rcases y with b | ((a | k) | m) <;> rfl

/-- **Covering the rows `ι₁` and the columns `ι₂`.** -/
theorem hasComp_res [DecidableEq ι₁] [DecidableEq κ] [DecidableEq μ]
    (S : Set (Matrix ((ι₁ ⊕ ι₂) ⊕ γ) ((ι₁ ⊕ ι₂) ⊕ (κ ⊕ μ)) K))
    (h22 : ∀ X ∈ S, X.toBlocks₂₂ = 0) (hQ22 : ∀ X ∈ S, X.toBlocks₁₂.toBlocks₂₂ = 0) {k : ℕ}
    (h : Popcount.HasComp (resX '' S) k) : Popcount.HasComp S (Fintype.card ι₁ + Fintype.card ι₂ + k) := by
  have h1 := hasComp_fromCols_zero (n₂ := μ) _ h
  have hset : (fun X : Matrix (ι₂ ⊕ γ) (ι₂ ⊕ ((ι₁ ⊕ κ) ⊕ μ)) K => X.toCols₂) ''
      ((fun X : Matrix (ι₁ ⊕ (ι₂ ⊕ γ)) (ι₂ ⊕ ((ι₁ ⊕ κ) ⊕ μ)) K => X.toRows₂) ''
        ((Matrix.reindex (Equiv.sumAssoc ι₁ ι₂ γ) colE) '' S)) =
      (fun X => Matrix.fromCols X (0 : Matrix (ι₂ ⊕ γ) μ K)) '' (resX '' S) := by
    rw [Set.image_image, Set.image_image, Set.image_image]
    refine Set.image_congr fun X hX => ?_
    have a := h22 X hX
    have q := hQ22 X hX
    ext (b | g) ((a' | k') | m)
    · rfl
    · rfl
    · exact congrFun (congrFun q b) m
    · rfl
    · exact congrFun (congrFun a g) (Sum.inl k')
    · exact congrFun (congrFun a g) (Sum.inr m)
  have h1' : Popcount.HasComp ((fun X : Matrix (ι₂ ⊕ γ) (ι₂ ⊕ ((ι₁ ⊕ κ) ⊕ μ)) K => X.toCols₂) ''
      ((fun X : Matrix (ι₁ ⊕ (ι₂ ⊕ γ)) (ι₂ ⊕ ((ι₁ ⊕ κ) ⊕ μ)) K => X.toRows₂) ''
        ((Matrix.reindex (Equiv.sumAssoc ι₁ ι₂ γ) colE) '' S))) k := by
    rw [hset]
    exact h1
  have h2 := hasComp_of_toCols₂ _ h1'
  have h3 := hasComp_of_toRows₂ _ h2
  have h4 := Residual.hasComp_of_reindex (Equiv.sumAssoc ι₁ ι₂ γ) colE S h3
  rw [Nat.add_assoc]
  exact h4

end Res

omit [Field K] in
/-- `(α ⊕ β) ⊕ γ ≃ β ⊕ (α ⊕ γ)`. -/
def colE2 {α β γ : Type} : (α ⊕ β) ⊕ γ ≃ β ⊕ (α ⊕ γ) where
  toFun
    | .inl (.inl a) => .inr (.inl a)
    | .inl (.inr x) => .inl x
    | .inr k => .inr (.inr k)
  invFun
    | .inl x => .inl (.inr x)
    | .inr (.inl a) => .inl (.inl a)
    | .inr (.inr k) => .inr k
  left_inv x := by rcases x with (a | x) | k <;> rfl
  right_inv y := by rcases y with x | a | k <;> rfl

theorem one_toBlocks₂₁ {α β : Type} [DecidableEq α] [DecidableEq β] :
    (1 : Matrix (α ⊕ β) (α ⊕ β) K).toBlocks₂₁ = 0 := by
  ext i j
  simp [Matrix.toBlocks₂₁]

theorem one_toBlocks₂₂ {α β : Type} [DecidableEq α] [DecidableEq β] :
    (1 : Matrix (α ⊕ β) (α ⊕ β) K).toBlocks₂₂ = 1 := by
  ext i j
  simp [Matrix.toBlocks₂₂, Matrix.one_apply]

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

theorem PNF_A (F : NF22 L B₀ B₁ B₂) : PNF F (Matrix.fromBlocks 1 0 0 0) = 1 := by
  rw [PNF, Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_one, Matrix.mul_nonsing_inv _ F.hS, reindex_one']

theorem Q21NF_A (F : NF22 L B₀ B₁ B₂) : Q21NF F (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [Q21NF, Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.zero_mul]
  rfl

theorem RX_A (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K) :
    (W * (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K).toBlocks₂₁ * F.S⁻¹).reindex eW F.eR =
      0 := by
  rw [Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_zero, Matrix.zero_mul]
  rfl

section Stage2

variable {F : NF22 L B₀ B₁ B₂} {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''} {W : Matrix (Fin c) (Fin c) K}
  {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (G : NF23 L F eW W B₀' B₁' B₂')

/-! ### Linear versions of the blocks -/

/-- `B ↦ P(B)` in the coordinates of `F`. -/
noncomputable def PNFL (F : NF22 L B₀ B₁ B₂) : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K]
    Matrix ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K :=
  reindexL F.eR F.eR ∘ₗ sandL F.S F.S⁻¹ ∘ₗ tb₁₁L

/-- `B ↦ W R(B) S⁻¹`, reindexed. -/
noncomputable def RXL (F : NF22 L B₀ B₁ B₂) (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin kt ⊕ Fin c'') ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K :=
  reindexL eW F.eR ∘ₗ sandL W F.S⁻¹ ∘ₗ tb₂₁L

/-- `B ↦ P_{2b,1}(B)`. -/
noncomputable def P2b1L : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K]
    Matrix (XI G.ε G.z0 ⊕ YI G.ε) (XI F.ε F.z0 ⊕ YI F.ε) K :=
  toRows₂L ∘ₗ reindexL G.eS (Equiv.refl _) ∘ₗ mulLL G.U ∘ₗ tb₂₁L ∘ₗ PNFL F

/-- `B ↦ P_{2b,2a}(B)`. -/
noncomputable def P2b2aL : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K]
    Matrix (XI G.ε G.z0 ⊕ YI G.ε) (Fin G.a) K :=
  tb₂₁L ∘ₗ reindexL G.eS G.eS ∘ₗ sandL G.U G.U⁻¹ ∘ₗ tb₂₂L ∘ₗ PNFL F

/-- `B ↦ Q_{2b,1L}(B)`. -/
noncomputable def Q2b1LL : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K]
    Matrix (XI G.ε G.z0 ⊕ YI G.ε) (Fin G.kR) K :=
  tb₂₁L ∘ₗ reindexL G.eS G.eQ ∘ₗ sandL G.U G.W' ∘ₗ tb₂₁L ∘ₗ reindexL F.eR F.eC ∘ₗ sandL F.S F.T ∘ₗ tb₁₂L

/-- `B ↦ R_{1,top}(B)`. -/
noncomputable def R1topL (F : NF22 L B₀ B₁ B₂) (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin kt) (XI F.ε F.z0 ⊕ YI F.ε) K :=
  tb₁₁L ∘ₗ RXL F eW W

/-- `B ↦ R_{2a,top}(B)`. -/
noncomputable def R2aTopL : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin kt) (Fin G.a) K :=
  toCols₁L ∘ₗ reindexL (Equiv.refl _) G.eS ∘ₗ mulRL G.U⁻¹ ∘ₗ tb₁₂L ∘ₗ RXL F eW W

/-- `B ↦ R_{2a,bot,1}(B)`. -/
noncomputable def R2aBot1L : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin G.q) (Fin G.a) K :=
  tb₁₁L ∘ₗ reindexL G.eR G.eS ∘ₗ sandL G.W₂ G.U⁻¹ ∘ₗ R2bL F eW W

/-- `B ↦ R_{2b,bot,2}(B)`. -/
noncomputable def R2bb2L : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K]
    Matrix (XI G.ε G.z0 ⊕ Fin G.n) (XI G.ε G.z0 ⊕ YI G.ε) K :=
  tb₂₂L ∘ₗ reindexL G.eR G.eS ∘ₗ sandL G.W₂ G.U⁻¹ ∘ₗ R2bL F eW W

/-- `B ↦ 𝒩_BIG(B)`. -/
noncomputable def NBigL : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K]
    Matrix ((XI G.ε G.z0 ⊕ YI G.ε) ⊕ (Fin kt ⊕ Fin G.q)) (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ Fin G.kR) K :=
  fb3L (fcL (P2b1L G) (P2b2aL G)) (Q2b1LL G) (fbUL (R1topL F eW W) (R2aTopL G) (R2aBot1L G))

/-- `B ↦ 𝒩̃(B)`. -/
noncomputable def NTildeL : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K]
    Matrix ((XI G.ε G.z0 ⊕ YI G.ε) ⊕ Fin kt) ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.kR) K :=
  fb3L (P2b1L G) (Q2b1LL G) (R1topL F eW W)

theorem NBigL_apply (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : NBigL G B = NBigNF G B := rfl

theorem NTildeL_apply (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : NTildeL G B = NTildeNF G B := rfl

theorem R2bb2L_apply (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) : R2bb2L G B = R2bb2NF G B := rfl

/-! ### The blocks at `A` -/

theorem P2b1_A : P2b1NF G (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [P2b1NF, PNF_A, one_toBlocks₂₁, Matrix.mul_zero]
  rfl

theorem P2b2a_A : P2b2aNF G (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [P2b2aNF, PNF_A, one_toBlocks₂₂, Matrix.mul_one, Matrix.mul_nonsing_inv _ G.hU, reindex_one', one_toBlocks₂₁]

theorem Q2b1L_A : Q2b1LNF G (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [Q2b1LNF, Q21NF_A, Matrix.mul_zero, Matrix.zero_mul]
  rfl

theorem R1top_A : R1topNF F eW W (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [R1topNF, RX_A]
  rfl

theorem R2aTop_A : R2aTopNF G (Matrix.fromBlocks 1 0 0 0) = 0 := by
  have e0 : (0 : Matrix (Fin kt ⊕ Fin c'') ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K).toBlocks₁₂ = 0 := rfl
  rw [R2aTopNF, RX_A, e0, Matrix.zero_mul]
  rfl

theorem R2aBot1_A : R2aBot1NF G (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [R2aBot1NF, ← R2bL_apply, R2bL_A, Matrix.mul_zero, Matrix.zero_mul]
  rfl

theorem NBig_A : NBigNF G (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [NBigNF, P2b1_A, P2b2a_A, Q2b1L_A, R1top_A, R2aTop_A, R2aBot1_A, Matrix.fromCols_zero, Matrix.fromBlocks_zero,
    Matrix.fromBlocks_zero]

theorem NTilde_A : NTildeNF G (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [NTildeNF, P2b1_A, Q2b1L_A, R1top_A, Matrix.fromBlocks_zero]

/-! ### `dim ≤ 3` -/

theorem nbig_dim
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) :
    dimL L (NBigNF G) ≤ 3 :=
  dimL_le_three (NBigL G) hspan (NBig_A G)

theorem ntilde_dim
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂) :
    dimL L (NTildeNF G) ≤ 3 :=
  dimL_le_three (NTildeL G) hspan (NTilde_A G)

/-! ### `ncrk(𝒩_BIG) ≥ N` -/

/-- `diag(Sb, Wb)`. -/
noncomputable def Abig : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) K := Matrix.fromBlocks (Sb G) 0 0 (Wb G)

/-- `diag(Sbi, Tb)`. -/
noncomputable def Cbig : Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin b) K := Matrix.fromBlocks (Sbi G) 0 0 (Tb G)

theorem Xfull_eq (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (h22 : B.toBlocks₂₂ = 0) :
    Matrix.fromBlocks (P₂ G B) (Q₂ G B) (R₂ G B) 0 =
      (Abig G * B * Cbig G).reindex (Equiv.sumCongr (eRS G) (eRR G)) (Equiv.sumCongr (eRS G) (eCQ G)) := by
  have e : Abig G * B * Cbig G =
      Matrix.fromBlocks (Sb G * B.toBlocks₁₁ * Sbi G) (Sb G * B.toBlocks₁₂ * Tb G) (Wb G * B.toBlocks₂₁ * Sbi G) 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
    rw [Abig, Cbig, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, h22]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [e, reindex_fromBlocks]
  rfl

/-- **`ncrk(𝒩_BIG) ≥ N`**. -/
theorem nbig_ncrk [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0) :
    (EightFifths.ncrkB L : ℤ) - r ≤ NF.ncrkL L (NBigNF G) := by
  set k := NF.ncrkL L (NBigNF G)
  have h22 : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (MLNC.lem_higher_id K r c b L hA hrk B hB).1
  have h0 := hasComp_ncrkL L (NBigNF G)
  -- the residual `res₂`
  have h1 : Popcount.HasComp ((res₂ G) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) k := by
    have := hasComp_push (ePad G) (Equiv.refl _) _ (hasComp_fromRows_zero (m₂ := XI G.ε G.z0 ⊕ Fin G.n) _ h0)
    rw [Set.image_image, Set.image_image] at this
    have hset : (res₂ G) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) =
        (fun B => (Matrix.fromRows (NBigNF G B) (0 : Matrix (XI G.ε G.z0 ⊕ Fin G.n) _ K)).reindex (ePad G)
          (Equiv.refl _)) '' (L : Set _) :=
      Set.image_congr fun B hB => res₂_eq G hW0 hspan hspan' hB
    rw [hset]
    exact this
  -- the full second-stage matrices
  have h2 := hasComp_res ((fun B => Matrix.fromBlocks (P₂ G B) (Q₂ G B) (R₂ G B) 0) ''
    (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
    (by rintro _ ⟨B, -, rfl⟩; exact Matrix.toBlocks_fromBlocks₂₂ _ _ _ _)
    (by rintro _ ⟨B, hB, rfl⟩; rw [Matrix.toBlocks_fromBlocks₁₂]; exact (Q₂_blocks G hspan hB).2)
    (k := k) (by rw [Set.image_image]; exact h1)
  -- back to `L`
  have h3 : Popcount.HasComp (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
      (Fintype.card ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) + Fintype.card (XI G.ε G.z0 ⊕ YI G.ε) + k) := by
    refine Popcount.HasComp.of_mul (Abig G) (Cbig G) (Matrix.fromBlocks (Sbi G) 0 0 (Wbi G))
      (Matrix.fromBlocks (Sb G) 0 0 (Tbi G)) ?_ ?_
      (S' := (fun B => Abig G * B * Cbig G) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
      (fun B hB => ⟨B, hB, rfl⟩) ?_
    · rw [Abig, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Sbi_mul_Sb, Wbi_mul_Wb G hW,
        Matrix.fromBlocks_one]
    · rw [Cbig, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Sbi_mul_Sb, Tb_mul_Tbi,
        Matrix.fromBlocks_one]
    · refine Residual.hasComp_of_reindex (Equiv.sumCongr (eRS G) (eRR G)) (Equiv.sumCongr (eRS G) (eCQ G)) _ ?_
      rw [Set.image_image]
      have hset : (fun B => (Abig G * B * Cbig G).reindex (Equiv.sumCongr (eRS G) (eRR G))
          (Equiv.sumCongr (eRS G) (eCQ G))) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) =
          (fun B => Matrix.fromBlocks (P₂ G B) (Q₂ G B) (R₂ G B) 0) '' (L : Set _) :=
        Set.image_congr fun B hB => (Xfull_eq G B (h22 B hB)).symm
      rw [hset]
      exact h2
  have h4 := ncrkB_le L h3
  have hcard : Fintype.card ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) + Fintype.card (XI G.ε G.z0 ⊕ YI G.ε) = r := by
    have := Fintype.card_congr (eRS G)
    rw [Fintype.card_fin, Fintype.card_sum] at this
    omega
  omega

/-! ### `ncrk(𝒩̃) ≥ N − a` -/

/-- **`ncrk(𝒩_BIG) ≤ a + ncrk(𝒩̃)`**. -/
theorem ntilde_ncrk : NF.ncrkL L (NBigNF G) ≤ G.a + NF.ncrkL L (NTildeNF G) := by
  set k := NF.ncrkL L (NTildeNF G)
  have h0 := hasComp_ncrkL L (NTildeNF G)
  have h1 := hasComp_push (Equiv.sumAssoc _ _ _) (Equiv.refl _) _ (hasComp_fromRows_zero (m₂ := Fin G.q) _ h0)
  have hset : (fun X : Matrix ((XI G.ε G.z0 ⊕ YI G.ε) ⊕ (Fin kt ⊕ Fin G.q))
      (Fin G.a ⊕ ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.kR)) K => X.toCols₂) ''
      ((Matrix.reindex (Equiv.refl _) colE2) '' ((NBigNF G) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))) =
      (Matrix.reindex (Equiv.sumAssoc _ _ _) (Equiv.refl _)) ''
        ((fun X => Matrix.fromRows X (0 : Matrix (Fin G.q) _ K)) '' ((NTildeNF G) '' (L : Set _))) := by
    rw [Set.image_image, Set.image_image, Set.image_image, Set.image_image]
    refine Set.image_congr fun B _ => ?_
    ext (s | i | q) (j | j) <;> rfl
  have h1' : Popcount.HasComp ((fun X : Matrix ((XI G.ε G.z0 ⊕ YI G.ε) ⊕ (Fin kt ⊕ Fin G.q))
      (Fin G.a ⊕ ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.kR)) K => X.toCols₂) ''
      ((Matrix.reindex (Equiv.refl _) colE2) '' ((NBigNF G) '' (L : Set _)))) k := by
    rw [hset]
    exact h1
  have h2 := hasComp_of_toCols₂ _ h1'
  have h3 := Residual.hasComp_of_reindex (Equiv.refl _) colE2 _ h2
  rw [Fintype.card_fin] at h3
  exact ncrkL_le L (NBigNF G) h3

end Stage2

end L23M
end KDV
