import KDV.Syz
import KDV.ResidualLA
import KDV.LBlock

/-!
# Direct sums in independent variables: `crk` and `ncrk` are additive

For linear matrices `M₁(x) = ∑ x_j A_j` and `M₂(y) = ∑ y_k B_k` in disjoint variables, the direct sum
`M₁ ⊕ M₂ = ∑ x_j diag(A_j, 0) + ∑ y_k diag(0, B_k)` (`dsum`, rows and columns reindexed by `finSumFinEquiv`) has
`crk(M₁ ⊕ M₂) = crk(M₁) + crk(M₂)` (`commRank_dsum`) and `ncrk(M₁ ⊕ M₂) = ncrk(M₁) + ncrk(M₂)` (`ncrkL_dsum`).

* `ncrk`: compressions over `F` (`Rec.ncrkL_eq`). A compression `(U, V)` of the block family restricts to the
  compressions `(π₁ U, V ∩ (F^{c₁} ⊕ 0))` and `(π₂ U, V ∩ (0 ⊕ F^{c₂}))` of the two summands, with
  `dim V ≥ dim V₁ + dim V₂` and `codim U ≥ codim π₁U + codim π₂U` (`hasComp_split`); conversely the product of two
  compressions is a compression (`hasComp_prod`). Both dimension counts come from `finrank_prodSub`:
  `{z : z ∘ inl ∈ W₁, z ∘ inr ∈ W₂}` has dimension `dim W₁ + dim W₂`.
* `crk`: over `F̄`, `crk` is the maximal rank on the span of the coefficient matrices (`Syz.syz_crk_span`,
  `Rec.commRank_bc`); the span of the block family consists of the `diag(X, Y)` with `X`, `Y` in the two spans
  (`sum_dsumFam`), and `rank diag(X, Y) = rank X + rank Y` (`rank_blk`).
-/

namespace KDV
namespace DirSum

open Matrix Module MLNC MLNC.Popcount

section Linear

variable {K : Type} [Field K]

/-- `z ↦ z ∘ inl`. -/
def projL (a b : Type) : (a ⊕ b → K) →ₗ[K] (a → K) := LinearMap.funLeft K K Sum.inl

/-- `z ↦ z ∘ inr`. -/
def projR (a b : Type) : (a ⊕ b → K) →ₗ[K] (b → K) := LinearMap.funLeft K K Sum.inr

/-- `w ↦ (w, 0)`. -/
def inclL (a b : Type) : (a → K) →ₗ[K] (a ⊕ b → K) where
  toFun w := Sum.elim w (0 : b → K)
  map_add' x y := by
    funext i
    rcases i with i | i <;> simp
  map_smul' c x := by
    funext i
    rcases i with i | i <;> simp

/-- `w ↦ (0, w)`. -/
def inclR (a b : Type) : (b → K) →ₗ[K] (a ⊕ b → K) where
  toFun w := Sum.elim (0 : a → K) w
  map_add' x y := by
    funext i
    rcases i with i | i <;> simp
  map_smul' c x := by
    funext i
    rcases i with i | i <;> simp

@[simp] theorem projL_eq (a b : Type) (z : a ⊕ b → K) : projL a b z = z ∘ Sum.inl := rfl

@[simp] theorem projR_eq (a b : Type) (z : a ⊕ b → K) : projR a b z = z ∘ Sum.inr := rfl

@[simp] theorem inclL_eq (a b : Type) (w : a → K) : inclL a b w = Sum.elim w (0 : b → K) := rfl

@[simp] theorem inclR_eq (a b : Type) (w : b → K) : inclR a b w = Sum.elim (0 : a → K) w := rfl

variable {a b : Type} [Fintype a] [Fintype b]

/-- **`dim {z : z ∘ inl ∈ W₁, z ∘ inr ∈ W₂} = dim W₁ + dim W₂`**. -/
theorem finrank_prodSub (W₁ : Submodule K (a → K)) (W₂ : Submodule K (b → K)) :
    finrank K (W₁.comap (projL a b) ⊓ W₂.comap (projR a b) : Submodule K (a ⊕ b → K)) =
      finrank K W₁ + finrank K W₂ := by
  apply le_antisymm
  · let f : (W₁.comap (projL a b) ⊓ W₂.comap (projR a b) : Submodule K (a ⊕ b → K)) →ₗ[K] W₁ × W₂ :=
      ((projL a b).restrict fun z hz => (Submodule.mem_inf.mp hz).1).prod
        ((projR a b).restrict fun z hz => (Submodule.mem_inf.mp hz).2)
    have hf : Function.Injective f := by
      intro x y hxy
      have h1 : projL a b (x : a ⊕ b → K) = projL a b y :=
        congrArg (fun p : W₁ × W₂ => (p.1 : a → K)) hxy
      have h2 : projR a b (x : a ⊕ b → K) = projR a b y :=
        congrArg (fun p : W₁ × W₂ => (p.2 : b → K)) hxy
      apply Subtype.ext
      funext i
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i
    have h := LinearMap.finrank_le_finrank_of_injective hf
    rwa [Module.finrank_prod] at h
  · let g : W₁ × W₂ →ₗ[K] (W₁.comap (projL a b) ⊓ W₂.comap (projR a b) : Submodule K (a ⊕ b → K)) :=
      ((inclL a b).restrict fun w hw => Submodule.mem_inf.mpr
          ⟨show (Sum.elim w (0 : b → K)) ∘ Sum.inl ∈ W₁ from hw,
            show (Sum.elim w (0 : b → K)) ∘ Sum.inr ∈ W₂ from W₂.zero_mem⟩).coprod
        ((inclR a b).restrict fun w hw => Submodule.mem_inf.mpr
          ⟨show (Sum.elim (0 : a → K) w) ∘ Sum.inl ∈ W₁ from W₁.zero_mem,
            show (Sum.elim (0 : a → K) w) ∘ Sum.inr ∈ W₂ from hw⟩)
    have hg : Function.Injective g := by
      intro p q hpq
      have h : Sum.elim (p.1 : a → K) (0 : b → K) + Sum.elim (0 : a → K) (p.2 : b → K) =
          Sum.elim (q.1 : a → K) (0 : b → K) + Sum.elim (0 : a → K) (q.2 : b → K) := congrArg Subtype.val hpq
      refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
      · simpa using congrFun h (Sum.inl i)
      · simpa using congrFun h (Sum.inr i)
    have h := LinearMap.finrank_le_finrank_of_injective hg
    rwa [Module.finrank_prod] at h

end Linear

/-! ### Compressions of block families -/

section Comp

variable {K : Type} [Field K] {m₁ n₁ m₂ n₂ : Type} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]

omit [Fintype m₁] [Fintype m₂] in
theorem blk1_mulVec (X : Matrix m₁ n₁ K) (u : n₁ ⊕ n₂ → K) :
    fromBlocks X (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) (0 : Matrix m₂ n₂ K) *ᵥ u =
      Sum.elim (X *ᵥ (u ∘ Sum.inl)) (0 : m₂ → K) := by
  funext i
  rcases i with i | i <;> simp [Matrix.fromBlocks_mulVec]

omit [Fintype m₁] [Fintype m₂] in
theorem blk2_mulVec (Y : Matrix m₂ n₂ K) (u : n₁ ⊕ n₂ → K) :
    fromBlocks (0 : Matrix m₁ n₁ K) (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) Y *ᵥ u =
      Sum.elim (0 : m₁ → K) (Y *ᵥ (u ∘ Sum.inr)) := by
  funext i
  rcases i with i | i <;> simp [Matrix.fromBlocks_mulVec]

theorem finrank_le_card {ι : Type} [Fintype ι] (W : Submodule K (ι → K)) : finrank K W ≤ Fintype.card ι := by
  have h := Submodule.finrank_le W
  rwa [Module.finrank_fintype_fun_eq_card] at h

/-- A compression of the block family restricts to compressions of the two summands. -/
theorem hasComp_split {S₁ : Set (Matrix m₁ n₁ K)} {S₂ : Set (Matrix m₂ n₂ K)}
    {S : Set (Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K)} (h₁ : ∀ X ∈ S₁, fromBlocks X 0 0 0 ∈ S)
    (h₂ : ∀ Y ∈ S₂, fromBlocks 0 0 0 Y ∈ S) {k : ℕ} (h : HasComp S k) :
    ∃ k₁ k₂ : ℕ, HasComp S₁ k₁ ∧ HasComp S₂ k₂ ∧ k₁ + k₂ ≤ k := by
  obtain ⟨U, V, hUV, hk⟩ := h
  refine ⟨finrank K (V.comap (inclL m₁ m₂)) + (Fintype.card n₁ - finrank K (U.map (projL n₁ n₂))),
    finrank K (V.comap (inclR m₁ m₂)) + (Fintype.card n₂ - finrank K (U.map (projR n₁ n₂))),
    ⟨U.map (projL n₁ n₂), V.comap (inclL m₁ m₂), fun X hX u hu => ?_, le_rfl⟩,
    ⟨U.map (projR n₁ n₂), V.comap (inclR m₁ m₂), fun Y hY u hu => ?_, le_rfl⟩, ?_⟩
  · obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
    have := hUV _ (h₁ X hX) u' hu'
    rw [blk1_mulVec] at this
    exact this
  · obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
    have := hUV _ (h₂ Y hY) u' hu'
    rw [blk2_mulVec] at this
    exact this
  · have hV : finrank K (V.comap (inclL m₁ m₂)) + finrank K (V.comap (inclR m₁ m₂)) ≤ finrank K V := by
      rw [← finrank_prodSub]
      refine Submodule.finrank_mono fun z hz => ?_
      have h1 : Sum.elim (z ∘ Sum.inl) (0 : m₂ → K) ∈ V := (Submodule.mem_inf.mp hz).1
      have h2 : Sum.elim (0 : m₁ → K) (z ∘ Sum.inr) ∈ V := (Submodule.mem_inf.mp hz).2
      have e : z = Sum.elim (z ∘ Sum.inl) (0 : m₂ → K) + Sum.elim (0 : m₁ → K) (z ∘ Sum.inr) := by
        funext i
        rcases i with i | i <;> simp
      rw [e]
      exact V.add_mem h1 h2
    have hU : finrank K U ≤ finrank K (U.map (projL n₁ n₂)) + finrank K (U.map (projR n₁ n₂)) := by
      rw [← finrank_prodSub]
      exact Submodule.finrank_mono fun u hu =>
        Submodule.mem_inf.mpr ⟨Submodule.mem_map_of_mem hu, Submodule.mem_map_of_mem hu⟩
    have hU1 := finrank_le_card (U.map (projL n₁ n₂))
    have hU2 := finrank_le_card (U.map (projR n₁ n₂))
    rw [Fintype.card_sum] at hk
    omega

/-- The product of compressions of the two summands is a compression of the block family. -/
theorem hasComp_prod {S₁ : Set (Matrix m₁ n₁ K)} {S₂ : Set (Matrix m₂ n₂ K)}
    {S : Set (Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K)}
    (hS : ∀ Z ∈ S, (∃ X ∈ S₁, Z = fromBlocks X 0 0 0) ∨ (∃ Y ∈ S₂, Z = fromBlocks 0 0 0 Y)) {k₁ k₂ : ℕ}
    (h₁ : HasComp S₁ k₁) (h₂ : HasComp S₂ k₂) : HasComp S (k₁ + k₂) := by
  obtain ⟨U₁, V₁, hUV₁, hk₁⟩ := h₁
  obtain ⟨U₂, V₂, hUV₂, hk₂⟩ := h₂
  refine ⟨U₁.comap (projL n₁ n₂) ⊓ U₂.comap (projR n₁ n₂), V₁.comap (projL m₁ m₂) ⊓ V₂.comap (projR m₁ m₂),
    fun Z hZ u hu => ?_, ?_⟩
  · rcases hS Z hZ with ⟨X, hX, rfl⟩ | ⟨Y, hY, rfl⟩
    · rw [blk1_mulVec]
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · show Sum.elim (X *ᵥ (u ∘ Sum.inl)) (0 : m₂ → K) ∘ Sum.inl ∈ V₁
        exact hUV₁ X hX _ (Submodule.mem_inf.mp hu).1
      · show Sum.elim (X *ᵥ (u ∘ Sum.inl)) (0 : m₂ → K) ∘ Sum.inr ∈ V₂
        exact V₂.zero_mem
    · rw [blk2_mulVec]
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · show Sum.elim (0 : m₁ → K) (Y *ᵥ (u ∘ Sum.inr)) ∘ Sum.inl ∈ V₁
        exact V₁.zero_mem
      · show Sum.elim (0 : m₁ → K) (Y *ᵥ (u ∘ Sum.inr)) ∘ Sum.inr ∈ V₂
        exact hUV₂ Y hY _ (Submodule.mem_inf.mp hu).2
  · rw [finrank_prodSub, finrank_prodSub, Fintype.card_sum]
    have hU1 := finrank_le_card U₁
    have hU2 := finrank_le_card U₂
    omega

end Comp

/-! ### The block family of two linear matrices -/

section Fam

variable {K : Type} [Field K] {c₁ b₁ c₂ b₂ k₁ k₂ : ℕ}

/-- The coefficient matrices `diag(A_j, 0)` and `diag(0, B_k)`, in block coordinates. -/
def blkFam (A₁ : Fin k₁ → Matrix (Fin c₁) (Fin b₁) K) (A₂ : Fin k₂ → Matrix (Fin c₂) (Fin b₂) K) :
    Fin k₁ ⊕ Fin k₂ → Matrix (Fin c₁ ⊕ Fin c₂) (Fin b₁ ⊕ Fin b₂) K :=
  Sum.elim (fun v => fromBlocks (A₁ v) 0 0 0) (fun v => fromBlocks 0 0 0 (A₂ v))

/-- The coefficient matrices of the direct sum, indexed by `Fin (k₁ + k₂)`, `Fin (c₁ + c₂)`, `Fin (b₁ + b₂)`. -/
def dsumFam (A₁ : Fin k₁ → Matrix (Fin c₁) (Fin b₁) K) (A₂ : Fin k₂ → Matrix (Fin c₂) (Fin b₂) K) :
    Fin (k₁ + k₂) → Matrix (Fin (c₁ + c₂)) (Fin (b₁ + b₂)) K :=
  fun v => Matrix.reindex finSumFinEquiv finSumFinEquiv (blkFam A₁ A₂ (finSumFinEquiv.symm v))

variable (A₁ : Fin k₁ → Matrix (Fin c₁) (Fin b₁) K) (A₂ : Fin k₂ → Matrix (Fin c₂) (Fin b₂) K)

theorem image_reindex_dsumFam :
    (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) '' Set.range (dsumFam A₁ A₂) =
      Set.range (blkFam A₁ A₂) := by
  ext Z
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨finSumFinEquiv.symm v, ?_⟩
    ext i j
    simp [dsumFam, Matrix.reindex_apply]
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨finSumFinEquiv w, rfl⟩, ?_⟩
    ext i j
    simp [dsumFam, Matrix.reindex_apply]

theorem image_reindex_blkFam :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' Set.range (blkFam A₁ A₂) = Set.range (dsumFam A₁ A₂) := by
  ext Z
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨finSumFinEquiv w, by simp [dsumFam]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨finSumFinEquiv.symm v, rfl⟩, rfl⟩

/-- **`ncrk` is additive** on the block family. -/
theorem ncrk_dsumFam :
    ncrkOver K (Set.range (dsumFam A₁ A₂)) = ncrkOver K (Set.range A₁) + ncrkOver K (Set.range A₂) := by
  apply le_antisymm
  · apply ncrk_le_of_hasComp
    apply Residual.hasComp_of_reindex finSumFinEquiv.symm finSumFinEquiv.symm
    rw [image_reindex_dsumFam]
    refine hasComp_prod ?_ (hasComp_ncrk _) (hasComp_ncrk _)
    rintro _ ⟨w, rfl⟩
    rcases w with v | v
    · exact Or.inl ⟨A₁ v, ⟨v, rfl⟩, rfl⟩
    · exact Or.inr ⟨A₂ v, ⟨v, rfl⟩, rfl⟩
  · have h := Residual.hasComp_of_reindex finSumFinEquiv finSumFinEquiv (Set.range (blkFam A₁ A₂))
      (by rw [image_reindex_blkFam]; exact hasComp_ncrk _)
    obtain ⟨k₁, k₂, h₁, h₂, hk⟩ := hasComp_split (S₁ := Set.range A₁) (S₂ := Set.range A₂)
      (fun X hX => by obtain ⟨v, rfl⟩ := hX; exact ⟨Sum.inl v, rfl⟩)
      (fun Y hY => by obtain ⟨v, rfl⟩ := hY; exact ⟨Sum.inr v, rfl⟩) h
    have e₁ := ncrk_le_of_hasComp _ h₁
    have e₂ := ncrk_le_of_hasComp _ h₂
    omega

/-- **`rank diag(X, Y) = rank X + rank Y`**. -/
theorem rank_blk {m₁ n₁ m₂ n₂ : Type} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (X : Matrix m₁ n₁ K) (Y : Matrix m₂ n₂ K) : (fromBlocks X 0 0 Y).rank = X.rank + Y.rank := by
  have h : LinearMap.range (fromBlocks X 0 0 Y).mulVecLin =
      (LinearMap.range X.mulVecLin).comap (projL m₁ m₂) ⊓ (LinearMap.range Y.mulVecLin).comap (projR m₁ m₂) := by
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨⟨v ∘ Sum.inl, by simp [Matrix.fromBlocks_mulVec]⟩, ⟨v ∘ Sum.inr, by simp [Matrix.fromBlocks_mulVec]⟩⟩
    · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
      refine ⟨Sum.elim v₁ v₂, ?_⟩
      funext i
      rcases i with i | i
      · simpa [Matrix.fromBlocks_mulVec] using congrFun hv₁ i
      · simpa [Matrix.fromBlocks_mulVec] using congrFun hv₂ i
  unfold Matrix.rank
  rw [h, finrank_prodSub]

/-- The combinations of the block family. -/
theorem sum_dsumFam (c : Fin (k₁ + k₂) → K) :
    ∑ v, c v • dsumFam A₁ A₂ v = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (∑ v, c (finSumFinEquiv (Sum.inl v)) • A₁ v) 0 0
        (∑ v, c (finSumFinEquiv (Sum.inr v)) • A₂ v)) := by
  ext i j
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dsumFam, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Fin.sum_univ_add, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, blkFam,
    Sum.elim_inl, Sum.elim_inr]
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp [Matrix.sum_apply]

/-- The maximal rank on the span of a family of matrices. -/
noncomputable def spanMaxRank {c b k : ℕ} (A : Fin k → Matrix (Fin c) (Fin b) K) : ℕ :=
  sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (Submodule.span K (Set.range A) : Set _))

theorem spanMaxRank_spec {c b k : ℕ} (A : Fin k → Matrix (Fin c) (Fin b) K) :
    BddAbove ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (Submodule.span K (Set.range A) : Set _)) ∧
      ∃ X ∈ Submodule.span K (Set.range A), X.rank = spanMaxRank A := by
  have hbdd : BddAbove ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' (Submodule.span K (Set.range A) : Set _)) :=
    ⟨b, by rintro _ ⟨X, -, rfl⟩; simpa using X.rank_le_card_width⟩
  obtain ⟨X, hX, hr⟩ := Nat.sSup_mem (s := (fun B : Matrix (Fin c) (Fin b) K => B.rank) ''
    (Submodule.span K (Set.range A) : Set _)) ⟨0, 0, Submodule.zero_mem _, Matrix.rank_zero⟩ hbdd
  exact ⟨hbdd, X, hX, hr⟩

/-- **The maximal rank is additive** on the block family. -/
theorem spanMaxRank_dsumFam : spanMaxRank (dsumFam A₁ A₂) = spanMaxRank A₁ + spanMaxRank A₂ := by
  obtain ⟨hb₁, X₀, hX₀, hr₁⟩ := spanMaxRank_spec A₁
  obtain ⟨hb₂, Y₀, hY₀, hr₂⟩ := spanMaxRank_spec A₂
  obtain ⟨hb, -⟩ := spanMaxRank_spec (dsumFam A₁ A₂)
  apply le_antisymm
  · show sSup ((fun B : Matrix (Fin (c₁ + c₂)) (Fin (b₁ + b₂)) K => B.rank) ''
      (Submodule.span K (Set.range (dsumFam A₁ A₂)) : Set _)) ≤ _
    refine csSup_le ⟨0, 0, Submodule.zero_mem _, Matrix.rank_zero⟩ ?_
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hZ
    rw [sum_dsumFam]
    show (Matrix.reindex _ _ _).rank ≤ _
    rw [Matrix.rank_reindex, rank_blk]
    have h1 : (∑ v, c (finSumFinEquiv (Sum.inl v)) • A₁ v) ∈ Submodule.span K (Set.range A₁) :=
      Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    have h2 : (∑ v, c (finSumFinEquiv (Sum.inr v)) • A₂ v) ∈ Submodule.span K (Set.range A₂) :=
      Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    have e1 : (∑ v, c (finSumFinEquiv (Sum.inl v)) • A₁ v).rank ≤ spanMaxRank A₁ := le_csSup hb₁ ⟨_, h1, rfl⟩
    have e2 : (∑ v, c (finSumFinEquiv (Sum.inr v)) • A₂ v).rank ≤ spanMaxRank A₂ := le_csSup hb₂ ⟨_, h2, rfl⟩
    exact Nat.add_le_add e1 e2
  · obtain ⟨c₁, hc₁⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hX₀
    obtain ⟨c₂, hc₂⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hY₀
    have hmem : Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks X₀ 0 0 Y₀) ∈
        Submodule.span K (Set.range (dsumFam A₁ A₂)) := by
      have h := sum_dsumFam A₁ A₂ (fun v => Sum.elim c₁ c₂ (finSumFinEquiv.symm v))
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hc₁, hc₂] at h
      rw [← h]
      exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    have h : (Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks X₀ 0 0 Y₀)).rank ≤
        spanMaxRank (dsumFam A₁ A₂) := le_csSup hb ⟨_, hmem, rfl⟩
    rw [Matrix.rank_reindex, rank_blk, hr₁, hr₂] at h
    exact h

end Fam

/-! ### Direct sums of linear matrices -/

section MdSum

variable {F : Type} [Field F] {n₁ n₂ : Fin 1 → ℕ} {c₁ b₁ c₂ b₂ : ℕ}

/-- **The direct sum in independent variables** `M₁ ⊕ M₂` of two linear matrices. -/
def dsum (M₁ : MdMatrix F n₁ (Fin c₁) (Fin b₁)) (M₂ : MdMatrix F n₂ (Fin c₂) (Fin b₂)) :
    MdMatrix F (fun _ : Fin 1 => n₁ 0 + n₂ 0) (Fin (c₁ + c₂)) (Fin (b₁ + b₂)) :=
  Rec.mk (dsumFam (coeffMats M₁) (coeffMats M₂))

variable (M₁ : MdMatrix F n₁ (Fin c₁) (Fin b₁)) (M₂ : MdMatrix F n₂ (Fin c₂) (Fin b₂))

theorem coeffMats_dsum : coeffMats (dsum M₁ M₂) = dsumFam (coeffMats M₁) (coeffMats M₂) := rfl

/-- **`ncrk(M₁ ⊕ M₂) = ncrk(M₁) + ncrk(M₂)`**. -/
theorem ncrkL_dsum : ncrkL (dsum M₁ M₂) = ncrkL M₁ + ncrkL M₂ := by
  rw [Rec.ncrkL_eq, Rec.ncrkL_eq M₁, Rec.ncrkL_eq M₂, coeffMats_dsum, ncrk_dsumFam]

theorem coeffMats_bc {n : Fin 1 → ℕ} {c b : ℕ} (E : Type) [Field E] [Algebra F E] (M : MdMatrix F n (Fin c) (Fin b)) :
    coeffMats (Rec.bc E M) = fun j => (coeffMats M j).map (algebraMap F E) := rfl

theorem commRank_eq_spanMaxRank {n : Fin 1 → ℕ} {c b : ℕ} (M : MdMatrix F n (Fin c) (Fin b)) :
    commRank M = spanMaxRank (coeffMats (Rec.bc (AlgebraicClosure F) M)) := by
  rw [← Rec.commRank_bc (AlgebraicClosure F) M]
  exact (Syz.syz_crk_span (Rec.bc (AlgebraicClosure F) M)).symm

theorem dsumFam_map {E : Type} [Field E] (φ : F →+* E) {k₁ k₂ : ℕ} (A₁ : Fin k₁ → Matrix (Fin c₁) (Fin b₁) F)
    (A₂ : Fin k₂ → Matrix (Fin c₂) (Fin b₂) F) :
    dsumFam (fun j => (A₁ j).map φ) (fun j => (A₂ j).map φ) = fun v => (dsumFam A₁ A₂ v).map φ := by
  funext v
  ext i j
  obtain ⟨v', rfl⟩ := finSumFinEquiv.surjective v
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  simp only [dsumFam, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Equiv.symm_apply_apply]
  rcases v' with v' | v' <;> rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp [blkFam]

/-- **`crk(M₁ ⊕ M₂) = crk(M₁) + crk(M₂)`**. -/
theorem commRank_dsum : commRank (dsum M₁ M₂) = commRank M₁ + commRank M₂ := by
  rw [commRank_eq_spanMaxRank, commRank_eq_spanMaxRank M₁, commRank_eq_spanMaxRank M₂]
  simp only [coeffMats_bc]
  rw [coeffMats_dsum, ← dsumFam_map, spanMaxRank_dsumFam]

end MdSum

end DirSum
end KDV
