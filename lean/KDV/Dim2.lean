import KDV.CrkS
import KDV.Spec4
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# `H_dim2` from `H_KCF`: matrix spaces of dimension `≤ 2` have `ncrk = crk`

Let `L ⊆ Mat_{c × n}(K)`, `K` algebraically closed, `dim L ≤ 2`, so `L ⊆ span{M₁, M₂}` with `M₁, M₂ ∈ L`
(`exists_pair`). Always `crk(L) ≤ ncrk(L)` (`crk_le_ncrk`: a compression `(U, V)` bounds every rank by
`dim V + codim U`). For the converse apply the Kronecker canonical form `H_KCF` to `(M₁, M₂)`:
`U Mⱼ V`, reindexed, is `diag(Aⱼ, diag(⊕ᵢ L_{εᵢ}, 0))` with `A = (Aⱼ)` of width `w`.

* `ncrk(L) ≤ w + Σ εᵢ`: the normal forms map the vectors vanishing on the `w` columns of `A` into the span of the
  `Σ εᵢ` rows of the `L`-blocks (`hasComp_blocks`); compressions transport back along the reindexing and the
  invertible `U`, `V` (`Residual.hasComp_of_reindex`, `Popcount.HasComp.of_mul`), and extend from `{M₁, M₂}` to
  their span.
* `crk(L) ≥ w + Σ εᵢ`: at a point `(x, y₀)` with `x ≠ 0` and `rank(x A₁ + y₀ A₂) = w` (a generic perturbation of
  the point of `H_KCF`, `HigherId2.finite_rank_lt`), `X (x A₁ + y₀ A₂) Y = 1_w` (`HigherId2.exists_mul_mul_eq_one`)
  and every `x L_x + y₀ L_y` has a right inverse (`exists_rightInv_pt`: its first `ε` columns form an upper
  triangular matrix with diagonal `x`), so the normal form has rank `≥ w + Σ εᵢ` (`rank_blocks_ge`).
-/

namespace KDV.Dim2

open MLNC Matrix Module

variable {K : Type} [Field K]

/-! ### `crk ≤ ncrk` -/

/-- `crk(L) ≤ ncrk(L)`. -/
theorem crk_le_ncrk {c n : ℕ} (L : Submodule K (Matrix (Fin c) (Fin n) K)) :
    sSup ((fun B : Matrix (Fin c) (Fin n) K => B.rank) '' L) ≤ ncrkOver K (L : Set (Matrix (Fin c) (Fin n) K)) := by
  obtain ⟨U, V, hUV, hk⟩ := Popcount.hasComp_ncrk (L : Set (Matrix (Fin c) (Fin n) K))
  apply csSup_le
  · exact ⟨0, 0, L.zero_mem, Matrix.rank_zero⟩
  · rintro _ ⟨B, hB, rfl⟩
    have h := CrkS.rank_le_of_maps B U V (hUV B hB)
    rw [Fintype.card_fin] at h hk
    show B.rank ≤ _
    omega

/-! ### Two spanning members -/

/-- A space of dimension `≤ 2` lies in the span of two of its members. -/
theorem exists_pair {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] (L : Submodule K E)
    (hL : finrank K L ≤ 2) : ∃ M₁ M₂ : E, M₁ ∈ L ∧ M₂ ∈ L ∧ L ≤ Submodule.span K {M₁, M₂} := by
  classical
  let bs := Module.finBasis K L
  let f : ℕ → E := fun i => if h : i < finrank K L then (bs ⟨i, h⟩ : E) else 0
  have hf : ∀ i, f i ∈ L := fun i => by
    show (if h : i < finrank K L then (bs ⟨i, h⟩ : E) else 0) ∈ L
    split
    · exact (bs _).2
    · exact L.zero_mem
  refine ⟨f 0, f 1, hf 0, hf 1, ?_⟩
  intro B hB
  have hB' : B = ∑ i, bs.repr ⟨B, hB⟩ i • (bs i : E) := by
    have h := congrArg Subtype.val (bs.sum_repr ⟨B, hB⟩)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    exact h.symm
  rw [hB']
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hi : (bs i : E) = f i.val := by simp [f]
  rw [hi]
  have h2 : i.val < 2 := lt_of_lt_of_le i.isLt hL
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
  · rw [h]
    exact Set.mem_insert _ _
  · rw [h]
    exact Set.mem_insert_of_mem _ rfl

/-! ### The block normal form -/

/-- **Compression of the normal form**: matrices `diag(A, diag(D, 0))` map the vectors vanishing on the columns of
`A` into the span of the rows of `D`. -/
theorem hasComp_blocks {α₁ β₁ σ τ ζr ζ0 : Type} [Fintype α₁] [Fintype β₁] [Fintype σ] [Fintype τ] [Fintype ζr]
    [Fintype ζ0] [DecidableEq σ] (S : Set (Matrix (α₁ ⊕ (σ ⊕ ζr)) (β₁ ⊕ (τ ⊕ ζ0)) K))
    (hS : ∀ N ∈ S, ∃ (A : Matrix α₁ β₁ K) (D : Matrix σ τ K),
      N = Matrix.fromBlocks A 0 0 (Matrix.fromBlocks D 0 0 0)) :
    Popcount.HasComp S (Fintype.card β₁ + Fintype.card σ) := by
  let g : (β₁ ⊕ (τ ⊕ ζ0) → K) →ₗ[K] (β₁ → K) := LinearMap.funLeft K K Sum.inl
  let ιV : Matrix (α₁ ⊕ (σ ⊕ ζr)) σ K := Matrix.fromRows 0 (Matrix.fromRows 1 0)
  refine ⟨LinearMap.ker g, LinearMap.range ιV.mulVecLin, ?_, ?_⟩
  · intro N hN u hu
    obtain ⟨A, D, rfl⟩ := hS N hN
    have hu' : u ∘ Sum.inl = 0 := LinearMap.mem_ker.mp hu
    refine ⟨D *ᵥ ((u ∘ Sum.inr) ∘ Sum.inl), ?_⟩
    show ιV *ᵥ (D *ᵥ ((u ∘ Sum.inr) ∘ Sum.inl)) = Matrix.fromBlocks A 0 0 (Matrix.fromBlocks D 0 0 0) *ᵥ u
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec, hu']
    simp only [ιV, Matrix.fromRows_mulVec, Matrix.mulVec_zero, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero,
      zero_add]
  · have h1 := LinearMap.finrank_range_add_finrank_ker g
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 : finrank K (LinearMap.range g) ≤ Fintype.card β₁ := by
      have := Submodule.finrank_le (LinearMap.range g)
      rwa [Module.finrank_fintype_fun_eq_card] at this
    have h3 : finrank K (LinearMap.range ιV.mulVecLin) ≤ Fintype.card σ := ιV.rank_le_card_width
    omega

/-- **Rank of the normal form**: if `X A Y = 1_ι` and `D R = 1`, then `rank diag(A, diag(D, 0)) ≥ |ι| + |σ|`. -/
theorem rank_blocks_ge {α₁ β₁ σ τ ζr ζ0 ι : Type} [Fintype α₁] [Fintype β₁] [Fintype σ] [Fintype τ]
    [Fintype ζr] [Fintype ζ0] [Fintype ι] [DecidableEq σ] [DecidableEq ι] (A : Matrix α₁ β₁ K)
    (D : Matrix σ τ K) (X : Matrix ι α₁ K) (Y : Matrix β₁ ι K) (hXY : X * A * Y = 1) (R : Matrix τ σ K)
    (hR : D * R = 1) :
    Fintype.card ι + Fintype.card σ ≤
      (Matrix.fromBlocks A 0 0 (Matrix.fromBlocks D 0 0 0) : Matrix (α₁ ⊕ (σ ⊕ ζr)) (β₁ ⊕ (τ ⊕ ζ0)) K).rank := by
  let P' : Matrix (ι ⊕ σ) (α₁ ⊕ (σ ⊕ ζr)) K :=
    Matrix.fromBlocks X 0 0 (Matrix.fromCols (1 : Matrix σ σ K) (0 : Matrix σ ζr K))
  let Q' : Matrix (β₁ ⊕ (τ ⊕ ζ0)) (ι ⊕ σ) K :=
    Matrix.fromBlocks Y 0 0 (Matrix.fromRows R (0 : Matrix ζ0 σ K))
  have hPQ : P' * (Matrix.fromBlocks A 0 0 (Matrix.fromBlocks D 0 0 0) :
      Matrix (α₁ ⊕ (σ ⊕ ζr)) (β₁ ⊕ (τ ⊕ ζ0)) K) * Q' = 1 := by
    simp only [P', Q', Matrix.fromBlocks_multiply, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, hXY, hR, Matrix.fromBlocks_one]
  have h := Matrix.rank_mul_le_left (P' * (Matrix.fromBlocks A 0 0 (Matrix.fromBlocks D 0 0 0) :
    Matrix (α₁ ⊕ (σ ⊕ ζr)) (β₁ ⊕ (τ ⊕ ζ0)) K)) Q'
  have h' := Matrix.rank_mul_le_right P' (Matrix.fromBlocks A 0 0 (Matrix.fromBlocks D 0 0 0) :
    Matrix (α₁ ⊕ (σ ⊕ ζr)) (β₁ ⊕ (τ ⊕ ζ0)) K)
  rw [hPQ, Matrix.rank_one, Fintype.card_sum] at h
  omega

/-- **`x L_x + y L_y` has a right inverse for `x ≠ 0`**: its first `ε` columns form an upper triangular matrix
with diagonal `x`. -/
theorem exists_rightInv_pt (ε : ℕ) {x : K} (hx : x ≠ 0) (y : K) :
    ∃ H : Matrix (Fin (ε + 1)) (Fin ε) K, (x • LBx ε (K := K) + y • LBy ε (K := K)) * H = 1 := by
  let T : Matrix (Fin ε) (Fin ε) K := (x • LBx ε (K := K) + y • LBy ε (K := K)).submatrix id Fin.castSucc
  have hT : T.IsUpperTriangular := by
    intro i j hij
    simp only [T, LBx, LBy, Matrix.submatrix_apply, id, Matrix.add_apply, Matrix.smul_apply, Fin.val_castSucc]
    have h1 : ¬ (j.val = i.val) := by
      have : j.val < i.val := hij
      omega
    have h2 : ¬ (j.val = i.val + 1) := by
      have : j.val < i.val := hij
      omega
    simp [h1, h2]
  have hdet : T.det = x ^ ε := by
    rw [Matrix.det_of_isUpperTriangular hT]
    simp [T, LBx, LBy]
  have hu : IsUnit T.det := by
    rw [hdet]
    exact (isUnit_iff_ne_zero.mpr hx).pow ε
  refine ⟨Matrix.of fun j i => if h : j.val < ε then T⁻¹ ⟨j.val, h⟩ i else 0, ?_⟩
  have hTT := Matrix.mul_nonsing_inv T hu
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_irrefl, dite_false,
    mul_zero, add_zero]
  rw [← hTT, Matrix.mul_apply]
  rfl

/-- The block-diagonal pencil `x L_x + y L_y` has a right inverse for `x ≠ 0`. -/
theorem exists_rightInv_block {k : ℕ} (ε : Fin k → ℕ) {x : K} (hx : x ≠ 0) (y : K) :
    ∃ R : Matrix (Σ i, Fin (ε i + 1)) (Σ i, Fin (ε i)) K,
      (x • Matrix.blockDiagonal' (fun i => LBx (ε i) (K := K)) +
        y • Matrix.blockDiagonal' (fun i => LBy (ε i) (K := K))) * R = 1 := by
  choose H hH using fun i => exists_rightInv_pt (K := K) (ε i) hx y
  refine ⟨Matrix.blockDiagonal' H, ?_⟩
  rw [← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_add,
    ← Matrix.blockDiagonal'_mul]
  simp only [Pi.add_apply, Pi.smul_apply, hH]
  exact Matrix.blockDiagonal'_one

/-! ### `ncrk ≤ crk` for `dim L ≤ 2` -/

/-- **`ncrk(L) ≤ crk(L)` for `dim L ≤ 2`**, from the Kronecker canonical form. -/
theorem ncrk_le_crk (hK : H_KCF) [IsAlgClosed K] {c n : ℕ} (L : Submodule K (Matrix (Fin c) (Fin n) K))
    (hL : finrank K L ≤ 2) :
    ncrkOver K (L : Set (Matrix (Fin c) (Fin n) K)) ≤
      sSup ((fun B : Matrix (Fin c) (Fin n) K => B.rank) '' L) := by
  classical
  obtain ⟨M₁, M₂, hM₁, hM₂, hspan⟩ := exists_pair L hL
  obtain ⟨a, w, zr, z0, k, ε, eR, eC, U, V, A₁, A₂, -, hU, hV, h1, h2, x₀, y₀, hx⟩ := hK K c n M₁ M₂
  -- the compression: `ncrk(L) ≤ w + Σ εᵢ`
  have hcomp : Popcount.HasComp (L : Set (Matrix (Fin c) (Fin n) K)) (w + Fintype.card (Σ i, Fin (ε i))) := by
    have hS : ∀ N ∈ ({(U * M₁ * V).reindex eR eC, (U * M₂ * V).reindex eR eC} :
        Set (Matrix (Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)) (Fin w ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)) K)),
        ∃ (A : Matrix (Fin a) (Fin w) K) (D : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K),
          N = Matrix.fromBlocks A 0 0 (Matrix.fromBlocks D 0 0 0) := by
      rintro N (rfl | rfl)
      · exact ⟨A₁, _, h1⟩
      · exact ⟨A₂, _, h2⟩
    have hN := hasComp_blocks _ hS
    rw [Fintype.card_fin] at hN
    have hN' : Popcount.HasComp ((Matrix.reindex eR eC) ''
        ({U * M₁ * V, U * M₂ * V} : Set (Matrix (Fin c) (Fin n) K))) (w + Fintype.card (Σ i, Fin (ε i))) := by
      rw [Set.image_pair]
      exact hN
    have hUV := Residual.hasComp_of_reindex eR eC _ hN'
    have hM := Popcount.HasComp.of_mul (S := ({M₁, M₂} : Set (Matrix (Fin c) (Fin n) K))) U V U⁻¹ V⁻¹
      (Matrix.nonsing_inv_mul U hU) (Matrix.mul_nonsing_inv V hV) (by
        rintro M (rfl | rfl)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl) hUV
    obtain ⟨U', V', hUV', hk⟩ := hM
    refine ⟨U', V', fun B hB u hu => ?_, hk⟩
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp (hspan hB)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    exact add_mem (V'.smul_mem _ (hUV' _ (Set.mem_insert _ _) u hu))
      (V'.smul_mem _ (hUV' _ (Set.mem_insert_of_mem _ rfl) u hu))
  have hncrk := Popcount.ncrk_le_of_hasComp _ hcomp
  -- a point `(x, y₀)` with `x ≠ 0` and `rank(x A₁ + y₀ A₂) ≥ w`
  have hfin := HigherId2.finite_rank_lt (y₀ • A₂) A₁ x₀ (s := w) (by rw [add_comm]; exact hx.ge)
  obtain ⟨x, hxS⟩ := (hfin.union (Set.finite_singleton (0 : K))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_lt] at hxS
  obtain ⟨hxw, hx0⟩ := hxS
  obtain ⟨X, Y, hXY⟩ := HigherId2.exists_mul_mul_eq_one (x • A₁ + y₀ • A₂) (s := w) (by rw [add_comm]; exact hxw)
  obtain ⟨R, hR⟩ := exists_rightInv_block ε hx0 y₀
  have hrk := rank_blocks_ge (ζr := Fin zr) (ζ0 := Fin z0) (x • A₁ + y₀ • A₂)
    (x • Matrix.blockDiagonal' (fun i => LBx (ε i) (K := K)) + y₀ • Matrix.blockDiagonal' (fun i => LBy (ε i) (K := K)))
    X Y hXY R hR
  rw [Fintype.card_fin] at hrk
  -- the normal form at `(x, y₀)`
  have hNxy : (U * (x • M₁ + y₀ • M₂) * V).reindex eR eC = Matrix.fromBlocks (x • A₁ + y₀ • A₂) 0 0
      (Matrix.fromBlocks (x • Matrix.blockDiagonal' (fun i => LBx (ε i) (K := K)) +
        y₀ • Matrix.blockDiagonal' (fun i => LBy (ε i) (K := K))) 0 0 0) := by
    have e : U * (x • M₁ + y₀ • M₂) * V = x • (U * M₁ * V) + y₀ • (U * M₂ * V) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    have e2 : (x • (U * M₁ * V) + y₀ • (U * M₂ * V)).reindex eR eC =
        x • (U * M₁ * V).reindex eR eC + y₀ • (U * M₂ * V).reindex eR eC := rfl
    rw [e, e2, h1, h2]
    simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, smul_zero, add_zero]
  have hle : ((U * (x • M₁ + y₀ • M₂) * V).reindex eR eC).rank ≤
      sSup ((fun B : Matrix (Fin c) (Fin n) K => B.rank) '' L) := by
    rw [Matrix.rank_reindex]
    calc (U * (x • M₁ + y₀ • M₂) * V).rank ≤ (U * (x • M₁ + y₀ • M₂)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (x • M₁ + y₀ • M₂).rank := Matrix.rank_mul_le_right _ _
      _ ≤ sSup ((fun B : Matrix (Fin c) (Fin n) K => B.rank) '' L) :=
          le_csSup ⟨_, by rintro _ ⟨Z, -, rfl⟩; exact Z.rank_le_card_width⟩
          ⟨x • M₁ + y₀ • M₂, L.add_mem (L.smul_mem x hM₁) (L.smul_mem y₀ hM₂), rfl⟩
  rw [hNxy] at hle
  omega

/-- **`H_dim2` from `H_KCF`**: over an algebraically closed field, a matrix space of dimension `≤ 2` has
`ncrk(L) = crk(L)`. -/
theorem h_dim2_of_kcf (hK : H_KCF) : H_dim2 := by
  intro K _ _ c n L hL
  exact le_antisymm (ncrk_le_crk hK L hL) (crk_le_ncrk L)

end KDV.Dim2
