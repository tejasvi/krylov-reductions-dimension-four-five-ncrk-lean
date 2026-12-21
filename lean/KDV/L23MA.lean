import KDV.SpecL23M
import KDV.ResTilde

/-!
# Residual matrices in normal-form coordinates: generic tools

* Linear maps from block extraction, reindexing, multiplication by fixed matrices and block assembly (`sandL`,
  `mulRL`, `mulLL`, `reindexL`, `tb₁₁L`, …, `fb3L`, `fbUL`, `fcL`), so that the blocks of the normal forms are linear
  in `B`.
* Families `M(B)`, `B ∈ L`: the maximal rank is attained (`exists_crkL`), three linear families attain their maximal
  ranks at a common point (`exists_generic`), and `crk`, `d^col`, `d^row`, `ncrk`, `dim` only depend on the values on
  `L` (`crkL_congr`, …).
* `d^col` and `d^row` do not increase under `M ↦ X M Y`, nor under removing zero rows or columns, and do not decrease
  under reindexing; `d^col(M) ≤ |m₁| + d^col(M₂)` for the rows `M₂` below the first `m₁` rows, and
  `d^row(M) ≤ |n₂| + d^row(M₁)` for the first columns `M₁`.
* `rank_residual_le'`: for `𝓜 = (P₂₁ Q₂₁; R₁ 0)` with `R₁ Q₁₂ = 0`, `(R₁ P₁₁ + R₂ P₂₁) Q₁₂ = 0` and
  `R₁ Q₁₁ + R₂ Q₂₁ = 0`: `rank 𝓜 + rank (R₁ R₂) + rank Q₁₂ ≤ |ι₂| + |ι₁| + rank R₁` (`Residual.rank_residual_le` for
  arbitrary index types); `rank_fromBlocks_ge`: `rank X + rank Z ≤ rank (X Y; 0 Z)`.
* Compressions: covering the first rows (`hasComp_of_toRows₂`) or the first columns (`hasComp_of_toCols₂`), and
  adding zero rows or columns (`hasComp_fromRows_zero`, `hasComp_fromCols_zero`).
* `dimL_le_three`: a linear family vanishing at `A` on `L = span(A, B₀, B₁, B₂)` has dimension `≤ 3`.
-/

namespace KDV
namespace L23M

open Matrix Module MLNC

variable {K : Type} [Field K]

/-! ### Linear maps -/

section Lin

variable {m n m' n' m₁ m₂ n₁ n₂ : Type} [Fintype m] [Fintype n]

/-- `M ↦ X M Y`. -/
def sandL (X : Matrix m' m K) (Y : Matrix n n' K) : Matrix m n K →ₗ[K] Matrix m' n' K where
  toFun M := X * M * Y
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- `M ↦ M Y`. -/
def mulRL (Y : Matrix n n' K) : Matrix m n K →ₗ[K] Matrix m n' K where
  toFun M := M * Y
  map_add' A B := Matrix.add_mul A B Y
  map_smul' t A := by simp only [Matrix.smul_mul, RingHom.id_apply]

/-- `M ↦ X M`. -/
def mulLL (X : Matrix m' m K) : Matrix m n K →ₗ[K] Matrix m' n K where
  toFun M := X * M
  map_add' A B := Matrix.mul_add X A B
  map_smul' t A := by simp only [Matrix.mul_smul, RingHom.id_apply]

/-- Reindexing. -/
def reindexL (e₁ : m ≃ m') (e₂ : n ≃ n') : Matrix m n K →ₗ[K] Matrix m' n' K where
  toFun M := M.reindex e₁ e₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The block `M₁₁`. -/
def tb₁₁L : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K →ₗ[K] Matrix m₁ n₁ K where
  toFun M := M.toBlocks₁₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The block `M₁₂`. -/
def tb₁₂L : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K →ₗ[K] Matrix m₁ n₂ K where
  toFun M := M.toBlocks₁₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The block `M₂₁`. -/
def tb₂₁L : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K →ₗ[K] Matrix m₂ n₁ K where
  toFun M := M.toBlocks₂₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The block `M₂₂`. -/
def tb₂₂L : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K →ₗ[K] Matrix m₂ n₂ K where
  toFun M := M.toBlocks₂₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rows below the first `m₁` rows. -/
def toRows₂L : Matrix (m₁ ⊕ m₂) n K →ₗ[K] Matrix m₂ n K where
  toFun M := M.toRows₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first `n₁` columns. -/
def toCols₁L : Matrix m (n₁ ⊕ n₂) K →ₗ[K] Matrix m n₁ K where
  toFun M := M.toCols₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {X : Type} [AddCommGroup X] [Module K X]

/-- `B ↦ (f₁ B  f₂ B; f₃ B  0)`. -/
def fb3L (f₁ : X →ₗ[K] Matrix m₁ n₁ K) (f₂ : X →ₗ[K] Matrix m₁ n₂ K) (f₃ : X →ₗ[K] Matrix m₂ n₁ K) :
    X →ₗ[K] Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K where
  toFun B := Matrix.fromBlocks (f₁ B) (f₂ B) (f₃ B) 0
  map_add' A B := by simp only [map_add, Matrix.fromBlocks_add, add_zero]
  map_smul' t A := by simp only [map_smul, Matrix.fromBlocks_smul, smul_zero, RingHom.id_apply]

/-- `B ↦ (f₁ B  f₂ B; 0  f₄ B)`. -/
def fbUL (f₁ : X →ₗ[K] Matrix m₁ n₁ K) (f₂ : X →ₗ[K] Matrix m₁ n₂ K) (f₄ : X →ₗ[K] Matrix m₂ n₂ K) :
    X →ₗ[K] Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K where
  toFun B := Matrix.fromBlocks (f₁ B) (f₂ B) 0 (f₄ B)
  map_add' A B := by simp only [map_add, Matrix.fromBlocks_add, add_zero]
  map_smul' t A := by simp only [map_smul, Matrix.fromBlocks_smul, smul_zero, RingHom.id_apply]

/-- `B ↦ (f₁ B | f₂ B)`. -/
def fcL (f₁ : X →ₗ[K] Matrix m n₁ K) (f₂ : X →ₗ[K] Matrix m n₂ K) : X →ₗ[K] Matrix m (n₁ ⊕ n₂) K where
  toFun B := Matrix.fromCols (f₁ B) (f₂ B)
  map_add' A B := by
    simp only [map_add]
    ext i (j | j) <;> rfl
  map_smul' t A := by
    simp only [map_smul, RingHom.id_apply]
    ext i (j | j) <;> rfl

end Lin

/-! ### Families over `L` -/

section Fam

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)} {m n : Type}

theorem crkL_bdd [Fintype n] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    BddAbove ((fun B => (M B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) :=
  ⟨Fintype.card n, by rintro _ ⟨B, -, rfl⟩; exact Matrix.rank_le_card_width _⟩

theorem rank_le_crkL [Fintype n] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) : (M B).rank ≤ NF.crkL L M :=
  le_csSup (crkL_bdd M) ⟨B, hB, rfl⟩

theorem exists_crkL [Fintype n] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    ∃ B ∈ L, (M B).rank = NF.crkL L M := by
  obtain ⟨B, hB, e⟩ := Nat.sSup_mem (s := (fun B => (M B).rank) ''
    (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) ⟨_, 0, L.zero_mem, rfl⟩ (crkL_bdd M)
  exact ⟨B, hB, e⟩

theorem crkL_congr [Fintype n] {M M' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K}
    (h : ∀ B ∈ L, M B = M' B) : NF.crkL L M = NF.crkL L M' := by
  unfold NF.crkL
  rw [Set.image_congr fun B hB => congrArg Matrix.rank (h B hB)]

theorem dcolL_congr [Fintype n] {M M' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K}
    (h : ∀ B ∈ L, M B = M' B) : NF.dcolL L M = NF.dcolL L M' := by
  unfold NF.dcolL
  rw [Set.iUnion₂_congr fun B hB => by rw [h B hB]]

theorem drowL_congr [Fintype m] {M M' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K}
    (h : ∀ B ∈ L, M B = M' B) : NF.drowL L M = NF.drowL L M' := by
  unfold NF.drowL
  rw [Set.iUnion₂_congr fun B hB => by rw [h B hB]]

theorem ncrkL_congr [Fintype m] [Fintype n] {M M' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K}
    (h : ∀ B ∈ L, M B = M' B) : NF.ncrkL L M = NF.ncrkL L M' := by
  unfold NF.ncrkL
  rw [Set.image_congr fun B hB => by rw [h B hB]]

theorem dimL_congr {M M' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K}
    (h : ∀ B ∈ L, M B = M' B) : NF.dimL L M = NF.dimL L M' := by
  unfold NF.dimL
  rw [Set.image_congr fun B hB => h B hB]

/-- Three linear families attain their maximal ranks at a common point of `L`. -/
theorem exists_generic [Infinite K] {ι₁ κ₁ ι₂ κ₂ ι₃ κ₃ : Type} [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    [Fintype ι₃] [Fintype κ₃] [DecidableEq ι₁] [DecidableEq κ₁] [DecidableEq ι₂] [DecidableEq κ₂] [DecidableEq ι₃]
    [DecidableEq κ₃] (g₁ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix ι₁ κ₁ K)
    (g₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix ι₂ κ₂ K)
    (g₃ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix ι₃ κ₃ K) :
    ∃ B ∈ L, (g₁ B).rank = NF.crkL L g₁ ∧ (g₂ B).rank = NF.crkL L g₂ ∧ (g₃ B).rank = NF.crkL L g₃ := by
  obtain ⟨B₁, h₁, e₁⟩ := exists_crkL (L := L) g₁
  obtain ⟨B₂, h₂, e₂⟩ := exists_crkL (L := L) g₂
  obtain ⟨B₃, h₃, e₃⟩ := exists_crkL (L := L) g₃
  obtain ⟨B, hB, k₁, k₂, k₃⟩ := Residual.exists_generic3 L g₁ g₂ g₃ h₁ h₂ h₃ e₁.ge e₂.ge e₃.ge
  exact ⟨B, hB, le_antisymm (rank_le_crkL _ hB) k₁, le_antisymm (rank_le_crkL _ hB) k₂,
    le_antisymm (rank_le_crkL _ hB) k₃⟩

/-! ### Column and row spans -/

theorem dcolL_eq [Fintype m] [Fintype n] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.dcolL L M = ResBounds.colDim (M '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) := by
  unfold NF.dcolL ResBounds.colDim Residual.colSpan
  rw [Set.biUnion_image]

theorem drowL_eq [Fintype m] [Fintype n] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.drowL L M = ResBounds.rowDim (M '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) := by
  unfold NF.drowL ResBounds.rowDim Residual.rowSpan
  rw [Set.biUnion_image]

/-- `d^col(X M Y) ≤ d^col(M)`. -/
theorem dcolL_mul_le [Fintype m] [Fintype n] {m' n' : Type} [Fintype m'] [Fintype n'] (X : Matrix m' m K)
    (Y : Matrix n n' K) (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.dcolL L (fun B => X * M B * Y) ≤ NF.dcolL L M := by
  unfold NF.dcolL
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le X.mulVecLin _)
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_iUnion] at hv
  obtain ⟨B, hB, w, rfl⟩ := hv
  refine ⟨M B *ᵥ (Y *ᵥ w), Submodule.subset_span (Set.mem_iUnion₂.2 ⟨B, hB, Y *ᵥ w, rfl⟩), ?_⟩
  show X *ᵥ (M B *ᵥ (Y *ᵥ w)) = (X * M B * Y) *ᵥ w
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- `d^row(X M Y) ≤ d^row(M)`. -/
theorem drowL_mul_le [Fintype m] [Fintype n] {m' n' : Type} [Fintype m'] [Fintype n'] (X : Matrix m' m K)
    (Y : Matrix n n' K) (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.drowL L (fun B => X * M B * Y) ≤ NF.drowL L M := by
  unfold NF.drowL
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le Yᵀ.mulVecLin _)
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_iUnion] at hv
  obtain ⟨B, hB, w, rfl⟩ := hv
  refine ⟨(M B)ᵀ *ᵥ (Xᵀ *ᵥ w), Submodule.subset_span (Set.mem_iUnion₂.2 ⟨B, hB, Xᵀ *ᵥ w, rfl⟩), ?_⟩
  show Yᵀ *ᵥ ((M B)ᵀ *ᵥ (Xᵀ *ᵥ w)) = (X * M B * Y)ᵀ *ᵥ w
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem dcolL_le_reindex [Fintype m] [Fintype n] {m' n' : Type} [Fintype m'] [Fintype n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.dcolL L M ≤ NF.dcolL L (fun B => (M B).reindex e₁ e₂) := by
  rw [dcolL_eq, dcolL_eq]
  have h := Residual.finrank_colSpan_le_reindex e₁ e₂ (M '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
  rw [Set.image_image] at h
  exact h

theorem drowL_le_reindex [Fintype m] [Fintype n] {m' n' : Type} [Fintype m'] [Fintype n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.drowL L M ≤ NF.drowL L (fun B => (M B).reindex e₁ e₂) := by
  rw [drowL_eq, drowL_eq]
  have h := Residual.finrank_rowSpan_le_reindex e₁ e₂ (M '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
  rw [Set.image_image] at h
  exact h

/-- The functions on `m₁ ⊕ m₂` vanishing on `m₂` form a space of dimension `|m₁|`. -/
theorem finrank_ker_funLeft_inr {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂] :
    finrank K (LinearMap.ker (LinearMap.funLeft K K (Sum.inr : m₂ → m₁ ⊕ m₂))) = Fintype.card m₁ := by
  have hsurj : LinearMap.range (LinearMap.funLeft K K (Sum.inr : m₂ → m₁ ⊕ m₂)) = ⊤ :=
    LinearMap.range_eq_top.mpr fun g => ⟨Sum.elim (0 : m₁ → K) g, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft K K (Sum.inr : m₂ → m₁ ⊕ m₂))
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum] at hrn
  omega

/-- The functions on `m₁ ⊕ m₂` vanishing on `m₁` form a space of dimension `|m₂|`. -/
theorem finrank_ker_funLeft_inl {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂] :
    finrank K (LinearMap.ker (LinearMap.funLeft K K (Sum.inl : m₁ → m₁ ⊕ m₂))) = Fintype.card m₂ := by
  have hsurj : LinearMap.range (LinearMap.funLeft K K (Sum.inl : m₁ → m₁ ⊕ m₂)) = ⊤ :=
    LinearMap.range_eq_top.mpr fun g => ⟨Sum.elim g (0 : m₂ → K), rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft K K (Sum.inl : m₁ → m₁ ⊕ m₂))
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum] at hrn
  omega

/-- `d^col(M) ≤ |m₁| + d^col(M₂)` for the rows `M₂` of `M` below the first `m₁` rows. -/
theorem dcolL_le_toRows₂ [Fintype n] {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂]
    (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix (m₁ ⊕ m₂) n K) :
    NF.dcolL L M ≤ Fintype.card m₁ + NF.dcolL L (fun B => (M B).toRows₂) := by
  unfold NF.dcolL
  beta_reduce
  have h1 := Residual.finrank_le_map_add (LinearMap.funLeft K K (Sum.inr : m₂ → m₁ ⊕ m₂))
    (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)), Set.range (M B).mulVecLin))
  have h2 : (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (M B).mulVecLin)).map (LinearMap.funLeft K K (Sum.inr : m₂ → m₁ ⊕ m₂)) ≤
      Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
        Set.range (M B).toRows₂.mulVecLin) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    simp only [Set.mem_iUnion] at hv
    obtain ⟨B, hB, w, rfl⟩ := hv
    exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨B, hB, w, rfl⟩)
  have h3 := Submodule.finrank_mono h2
  rw [finrank_ker_funLeft_inr] at h1
  omega

/-- `d^row(M) ≤ |n₂| + d^row(M₁)` for the first `n₁` columns `M₁` of `M`. -/
theorem drowL_le_toCols₁ [Fintype m] {n₁ n₂ : Type} [Fintype n₁] [Fintype n₂]
    (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m (n₁ ⊕ n₂) K) :
    NF.drowL L M ≤ Fintype.card n₂ + NF.drowL L (fun B => (M B).toCols₁) := by
  unfold NF.drowL
  beta_reduce
  have h1 := Residual.finrank_le_map_add (LinearMap.funLeft K K (Sum.inl : n₁ → n₁ ⊕ n₂))
    (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)), Set.range (M B)ᵀ.mulVecLin))
  have h2 : (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (M B)ᵀ.mulVecLin)).map (LinearMap.funLeft K K (Sum.inl : n₁ → n₁ ⊕ n₂)) ≤
      Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
        Set.range (M B).toCols₁ᵀ.mulVecLin) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    simp only [Set.mem_iUnion] at hv
    obtain ⟨B, hB, w, rfl⟩ := hv
    exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨B, hB, w, rfl⟩)
  have h3 := Submodule.finrank_mono h2
  rw [finrank_ker_funLeft_inl] at h1
  omega

/-- Zero columns do not increase `d^col`. -/
theorem dcolL_fromCols_zero_le [Fintype m] [Fintype n] {n₂ : Type} [Fintype n₂]
    (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.dcolL L (fun B => Matrix.fromCols (M B) (0 : Matrix m n₂ K)) ≤ NF.dcolL L M := by
  unfold NF.dcolL
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_iUnion] at hv
  obtain ⟨B, hB, w, rfl⟩ := hv
  apply Submodule.subset_span
  refine Set.mem_iUnion₂.2 ⟨B, hB, w ∘ Sum.inl, ?_⟩
  show M B *ᵥ (w ∘ Sum.inl) = Matrix.fromCols (M B) 0 *ᵥ w
  rw [Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]

/-- Zero rows do not increase `d^col`. -/
theorem dcolL_fromRows_zero_le [Fintype m] [Fintype n] [DecidableEq m] {m₂ : Type} [Fintype m₂]
    (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.dcolL L (fun B => Matrix.fromRows (M B) (0 : Matrix m₂ n K)) ≤ NF.dcolL L M := by
  unfold NF.dcolL
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_map_le (Matrix.fromRows (1 : Matrix m m K) (0 : Matrix m₂ m K)).mulVecLin _)
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_iUnion] at hv
  obtain ⟨B, hB, w, rfl⟩ := hv
  refine ⟨M B *ᵥ w, Submodule.subset_span (Set.mem_iUnion₂.2 ⟨B, hB, w, rfl⟩), ?_⟩
  show Matrix.fromRows 1 0 *ᵥ (M B *ᵥ w) = Matrix.fromRows (M B) 0 *ᵥ w
  rw [Matrix.mulVec_mulVec, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]

/-- Zero columns do not increase `d^row`. -/
theorem drowL_fromCols_zero_le [Fintype m] [Fintype n] [DecidableEq n] {n₂ : Type} [Fintype n₂]
    (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.drowL L (fun B => Matrix.fromCols (M B) (0 : Matrix m n₂ K)) ≤ NF.drowL L M := by
  unfold NF.drowL
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_map_le (Matrix.fromRows (1 : Matrix n n K) (0 : Matrix n₂ n K)).mulVecLin _)
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_iUnion] at hv
  obtain ⟨B, hB, w, rfl⟩ := hv
  refine ⟨(M B)ᵀ *ᵥ w, Submodule.subset_span (Set.mem_iUnion₂.2 ⟨B, hB, w, rfl⟩), ?_⟩
  show Matrix.fromRows 1 0 *ᵥ ((M B)ᵀ *ᵥ w) = (Matrix.fromCols (M B) 0)ᵀ *ᵥ w
  rw [Matrix.mulVec_mulVec, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.transpose_fromCols,
    Matrix.transpose_zero]

end Fam

/-! ### Ranks -/

/-- **`rank 𝓜 + rank (R₁ R₂) + rank Q₁₂ ≤ |ι₂| + |ι₁| + rank R₁`** for `𝓜 = (P₂₁ Q₂₁; R₁ 0)`. -/
theorem rank_residual_le' {ι₁ ι₂ κ μ γ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ] [Fintype μ] [Fintype γ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ] [DecidableEq μ] [DecidableEq γ]
    (P11 : Matrix ι₁ ι₁ K) (P21 : Matrix ι₂ ι₁ K) (Q11 : Matrix ι₁ κ K) (Q21 : Matrix ι₂ κ K)
    (Q12 : Matrix ι₁ μ K) (R1 : Matrix γ ι₁ K) (R2 : Matrix γ ι₂ K)
    (h1 : R1 * Q12 = 0) (h2 : R1 * P11 * Q12 + R2 * P21 * Q12 = 0) (h3 : R1 * Q11 + R2 * Q21 = 0) :
    (Matrix.fromBlocks P21 Q21 R1 (0 : Matrix γ κ K)).rank + (Matrix.fromCols R1 R2).rank +
      Q12.rank ≤ Fintype.card ι₂ + Fintype.card ι₁ + R1.rank := by
  let X : Matrix (ι₁ ⊕ κ) (μ ⊕ κ) K := Matrix.fromBlocks Q12 0 0 1
  have hS := Matrix.rank_mul_ge (Matrix.fromBlocks P21 Q21 R1 (0 : Matrix γ κ K)) X
  rw [Fintype.card_sum] at hS
  have hX : Q12.rank + Fintype.card κ ≤ X.rank := by
    obtain ⟨X₀, Y₀, hXY⟩ := HigherId2.exists_mul_mul_eq_one Q12 (le_refl Q12.rank)
    have h : Matrix.fromBlocks X₀ 0 0 (1 : Matrix κ κ K) * X * Matrix.fromBlocks Y₀ 0 0 (1 : Matrix κ κ K) = 1 := by
      simp only [X, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_one, hXY, Matrix.fromBlocks_one]
    have h1' : (1 : Matrix (Fin Q12.rank ⊕ κ) (Fin Q12.rank ⊕ κ) K).rank = Q12.rank + Fintype.card κ := by
      rw [Matrix.rank_one, Fintype.card_sum, Fintype.card_fin]
    calc Q12.rank + Fintype.card κ = _ := h1'.symm
      _ = _ := by rw [h]
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hMX1 : Matrix.fromBlocks P21 Q21 R1 (0 : Matrix γ κ K) * X =
      Matrix.fromBlocks (P21 * Q12) Q21 (0 : Matrix γ μ K) 0 := by
    simp only [X, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, h1]
  have hMX : Matrix.fromBlocks P21 Q21 R1 (0 : Matrix γ κ K) * X =
      Matrix.fromRows (1 : Matrix ι₂ ι₂ K) 0 * Matrix.fromCols (P21 * Q12) Q21 := by
    rw [hMX1, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (i | i) (j | j) <;> rfl
  have hMXr : (Matrix.fromBlocks P21 Q21 R1 (0 : Matrix γ κ K) * X).rank ≤
      (Matrix.fromCols (P21 * Q12) Q21).rank := by
    rw [hMX]
    exact Matrix.rank_mul_le_right _ _
  have hZ : LinearMap.range (Matrix.fromCols (P21 * Q12) Q21).mulVecLin ≤
      (LinearMap.range R1.mulVecLin).comap R2.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    have e1 : R2 * (P21 * Q12) = R1 * (-(P11 * Q12)) := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact eq_neg_of_add_eq_zero_right h2
    have e2 : R2 * Q21 = R1 * (-Q11) := by
      rw [Matrix.mul_neg]
      exact eq_neg_of_add_eq_zero_right h3
    refine ⟨(-(P11 * Q12)) *ᵥ (w ∘ Sum.inl) + (-Q11) *ᵥ (w ∘ Sum.inr), ?_⟩
    show R1 *ᵥ ((-(P11 * Q12)) *ᵥ (w ∘ Sum.inl) + (-Q11) *ᵥ (w ∘ Sum.inr)) =
      R2 *ᵥ (Matrix.fromCols (P21 * Q12) Q21 *ᵥ w)
    rw [Matrix.fromCols_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e1, e2]
  have hK' : finrank K ((LinearMap.range R1.mulVecLin).comap R2.mulVecLin) + (Matrix.fromCols R1 R2).rank ≤
      Fintype.card ι₂ + R1.rank := by
    have k1 := Residual.finrank_comap_le R2.mulVecLin (LinearMap.range R1.mulVecLin)
    have k2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range R1.mulVecLin)
      (LinearMap.range R2.mulVecLin)
    have k3 := LinearMap.finrank_range_add_finrank_ker R2.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at k3
    have k4 : (Matrix.fromCols R1 R2).rank ≤
        finrank K (LinearMap.range R1.mulVecLin ⊔ LinearMap.range R2.mulVecLin : Submodule K _) := by
      apply Submodule.finrank_mono
      rintro _ ⟨w, rfl⟩
      show Matrix.fromCols R1 R2 *ᵥ w ∈ _
      rw [Matrix.fromCols_mulVec]
      exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
    have e1 : R1.rank = finrank K (LinearMap.range R1.mulVecLin) := rfl
    have e2 : R2.rank = finrank K (LinearMap.range R2.mulVecLin) := rfl
    omega
  have hZr : (Matrix.fromCols (P21 * Q12) Q21).rank ≤
      finrank K ((LinearMap.range R1.mulVecLin).comap R2.mulVecLin) := Submodule.finrank_mono hZ
  omega

/-- `rank X + rank Z ≤ rank (X Y; 0 Z)`. -/
theorem rank_fromBlocks_ge {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] (X : Matrix m₁ n₁ K) (Y : Matrix m₁ n₂ K) (Z : Matrix m₂ n₂ K) :
    X.rank + Z.rank ≤ (Matrix.fromBlocks X Y 0 Z).rank := by
  let π : (m₁ ⊕ m₂ → K) →ₗ[K] (m₂ → K) := LinearMap.funLeft K K Sum.inr
  let ι : (m₁ → K) →ₗ[K] (m₁ ⊕ m₂ → K) := (Matrix.fromRows (1 : Matrix m₁ m₁ K) (0 : Matrix m₂ m₁ K)).mulVecLin
  have hιe : ∀ u, ι u = Sum.elim u (0 : m₂ → K) := fun u => by
    show Matrix.fromRows 1 0 *ᵥ u = _
    rw [Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec]
  have hι : Function.Injective ι := fun u v h => by
    rw [hιe, hιe] at h
    exact funext fun i => congrFun h (Sum.inl i)
  have h1 := Residual.finrank_map_add_inf_ker_le π (LinearMap.range (Matrix.fromBlocks X Y 0 Z).mulVecLin)
  have h2 : LinearMap.range Z.mulVecLin ≤ (LinearMap.range (Matrix.fromBlocks X Y 0 Z).mulVecLin).map π := by
    rintro _ ⟨w, rfl⟩
    refine ⟨Matrix.fromBlocks X Y 0 Z *ᵥ Sum.elim (0 : n₁ → K) w, ⟨_, rfl⟩, ?_⟩
    funext i
    simp [π, Matrix.fromBlocks_mulVec]
  have h3 : (LinearMap.range X.mulVecLin).map ι ≤
      LinearMap.range (Matrix.fromBlocks X Y 0 Z).mulVecLin ⊓ LinearMap.ker π := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨⟨Sum.elim u (0 : n₂ → K), ?_⟩, ?_⟩
    · show Matrix.fromBlocks X Y 0 Z *ᵥ Sum.elim u (0 : n₂ → K) = ι (X *ᵥ u)
      rw [hιe]
      funext i
      cases i <;> simp [Matrix.fromBlocks_mulVec]
    · show π (ι (X *ᵥ u)) = 0
      rw [hιe]
      rfl
  have e1 := Submodule.finrank_mono h2
  have e2 := Submodule.finrank_mono h3
  rw [← (Submodule.equivMapOfInjective ι hι _).finrank_eq] at e2
  have r1 : X.rank = finrank K (LinearMap.range X.mulVecLin) := rfl
  have r2 : Z.rank = finrank K (LinearMap.range Z.mulVecLin) := rfl
  have r3 : (Matrix.fromBlocks X Y 0 Z).rank = finrank K (LinearMap.range (Matrix.fromBlocks X Y 0 Z).mulVecLin) :=
    rfl
  omega

/-! ### Compressions -/

section Comp

variable {m n : Type} [Fintype m] [Fintype n]

/-- Covering the first `m₁` rows: a compression of the lower rows gives one of `S`, `|m₁|` larger. -/
theorem hasComp_of_toRows₂ {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂] (S : Set (Matrix (m₁ ⊕ m₂) n K)) {k : ℕ}
    (h : Popcount.HasComp ((fun X => X.toRows₂) '' S) k) : Popcount.HasComp S (Fintype.card m₁ + k) := by
  obtain ⟨U, V, hUV, hk⟩ := h
  refine ⟨U, V.comap (LinearMap.funLeft K K (Sum.inr : m₂ → m₁ ⊕ m₂)), fun X hX u hu => ?_, ?_⟩
  · exact hUV _ ⟨X, hX, rfl⟩ u hu
  · have h1 := Residual.finrank_comap_le (LinearMap.funLeft K K (Sum.inr : m₂ → m₁ ⊕ m₂)) V
    have h2 := Submodule.finrank_mono
      (inf_le_left : V ⊓ LinearMap.range (LinearMap.funLeft K K (Sum.inr : m₂ → m₁ ⊕ m₂)) ≤ V)
    rw [finrank_ker_funLeft_inr] at h1
    omega

/-- Covering the first `n₁` columns: a compression of the remaining columns gives one of `S`, `|n₁|` larger. -/
theorem hasComp_of_toCols₂ {n₁ n₂ : Type} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (S : Set (Matrix m (n₁ ⊕ n₂) K)) {k : ℕ} (h : Popcount.HasComp ((fun X => X.toCols₂) '' S) k) :
    Popcount.HasComp S (Fintype.card n₁ + k) := by
  obtain ⟨U, V, hUV, hk⟩ := h
  let ι : (n₂ → K) →ₗ[K] (n₁ ⊕ n₂ → K) := (Matrix.fromRows (0 : Matrix n₁ n₂ K) (1 : Matrix n₂ n₂ K)).mulVecLin
  have hιe : ∀ v, ι v = Sum.elim (0 : n₁ → K) v := fun v => by
    show Matrix.fromRows 0 1 *ᵥ v = _
    rw [Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec]
  have hι : Function.Injective ι := fun u v h => by
    rw [hιe, hιe] at h
    exact funext fun i => congrFun h (Sum.inr i)
  refine ⟨U.map ι, V, fun X hX u hu => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hu
    have e : X *ᵥ ι v = X.toCols₂ *ᵥ v := by
      rw [hιe]
      funext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toCols₂]
    rw [e]
    exact hUV _ ⟨X, hX, rfl⟩ v hv
  · rw [← (Submodule.equivMapOfInjective ι hι U).finrank_eq, Fintype.card_sum]
    have := Submodule.finrank_le U
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega

/-- Zero rows do not increase compressions. -/
theorem hasComp_fromRows_zero [DecidableEq m] {m₂ : Type} [Fintype m₂] (S : Set (Matrix m n K)) {k : ℕ}
    (h : Popcount.HasComp S k) :
    Popcount.HasComp ((fun X => Matrix.fromRows X (0 : Matrix m₂ n K)) '' S) k := by
  obtain ⟨U, V, hUV, hk⟩ := h
  refine ⟨U, V.map (Matrix.fromRows (1 : Matrix m m K) (0 : Matrix m₂ m K)).mulVecLin, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩ u hu
    refine ⟨X *ᵥ u, hUV X hX u hu, ?_⟩
    show Matrix.fromRows 1 0 *ᵥ (X *ᵥ u) = Matrix.fromRows X 0 *ᵥ u
    rw [Matrix.mulVec_mulVec, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  · have := Submodule.finrank_map_le (Matrix.fromRows (1 : Matrix m m K) (0 : Matrix m₂ m K)).mulVecLin V
    omega

/-- Zero columns do not increase compressions. -/
theorem hasComp_fromCols_zero {n₂ : Type} [Fintype n₂] (S : Set (Matrix m n K)) {k : ℕ}
    (h : Popcount.HasComp S k) :
    Popcount.HasComp ((fun X => Matrix.fromCols X (0 : Matrix m n₂ K)) '' S) k := by
  obtain ⟨U, V, hUV, hk⟩ := h
  let π : (n ⊕ n₂ → K) →ₗ[K] (n → K) := LinearMap.funLeft K K Sum.inl
  refine ⟨U.comap π, V, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩ u hu
    have e : Matrix.fromCols X (0 : Matrix m n₂ K) *ᵥ u = X *ᵥ π u := by
      rw [Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]
      rfl
    rw [e]
    exact hUV X hX _ hu
  · have hsurj : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr fun g => ⟨Sum.elim g (0 : n₂ → K), rfl⟩
    have hmap : (U.comap π).map π = U := Submodule.map_comap_eq_of_surjective (LinearMap.range_eq_top.mp hsurj) U
    have h1 := Residual.finrank_map_add_inf_ker_le π (U.comap π)
    have hker : (U.comap π ⊓ LinearMap.ker π : Submodule K _) = LinearMap.ker π :=
      inf_eq_right.mpr fun x hx => by
        show π x ∈ U
        rw [LinearMap.mem_ker.mp hx]
        exact U.zero_mem
    rw [hmap, hker, finrank_ker_funLeft_inl] at h1
    rw [Fintype.card_sum]
    have := Submodule.finrank_le U
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega

end Comp

/-! ### Dimension -/

/-- A linear family vanishing at `A` on `L = span(A, B₀, B₁, B₂)` spans a space of dimension `≤ 3`. -/
theorem dimL_le_three {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)} {m n : Type}
    [Fintype m] [Fintype n] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix m n K)
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hA : M (Matrix.fromBlocks 1 0 0 0) = 0) : NF.dimL L M ≤ 3 := by
  classical
  unfold NF.dimL
  have hle : Submodule.span K ((fun B => M B) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) ≤
      Submodule.span K (({M B₀, M B₁, M B₂} : Finset (Matrix m n K)) : Set (Matrix m n K)) := by
    rw [Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    simp only [map_add, map_smul, hA, smul_zero, zero_add]
    refine add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))) (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) <;>
      simp
  exact (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card _).trans Finset.card_le_three)

end L23M
end KDV
