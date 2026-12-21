import KDV.SpecKryNF
import KDV.KryKA
import KDV.L23C6A

/-!
# Lemma 2.2(2) for the pencil of every normal form (`stmt_lem22_krylov_nf`)

Let `F` be a normal form, with `Q₁₂(t, x, y) = (t I + P* | Q*_Q; (L̃ | 0) | 0)` and `M* = (L̃ | 0) = x LpadX + y LpadY`.

* `rank_gen_Lpad`, `kerdim`: the generic `⊕ L_{ε_i}` has rank `r₁* = Σ ε_i` (`KryK.rank_gen_blockL`), so
  `dim ker M* = s* − r₁*`.
* `higher`: the space `{Q₁₂(t, x, y)}` (reindexed to `Fin s* ⊕ Fin r₁*` by `Fin s* ⊕ Fin n`) contains
  `Q₁₂(1, 0, 0) = diag(I, 0)` and has all ranks `≤ s*` (`crk(Q₁₂) = s*`), so Lemma 3.1(1) (`MLNC.lem_higher_id`) gives
  `(L̃ | 0)(t I + P*)^j Q*_Q ≡ 0`; at `t = 0`, `M*(x, y) P*(x, y)^j Q*_Q(x, y) = 0` for all `x, y` and `j`.
* `gen_higher`: the same identity over `K(x, y)` (`Krylov.eq_zero_of_eval`), hence `𝒦_F ⊆ ker M*` (`krylov_le_ker`).
* `rQQ_le`: `r_{Q_Q} = crk(Q*_Q) ≤ rank Q*_Q(x, y) ≤ dim 𝒦_F` (`Krylov.rank_eval_le`; `im Q*_Q(x, y) ⊆ 𝒦_F`).
-/

namespace KDV
namespace KryNF

open Matrix Module MLNC Krylov SyzGen NF

variable {K : Type} [Field K]

/-- The generic `(⊕ L_{ε_i} | 0)` has rank `r₁* = Σ ε_i`. -/
theorem rank_gen_Lpad {k : ℕ} (ε : Fin k → ℕ) (z0 : ℕ) :
    (gen (LpadX (K := K) ε z0) (LpadY (K := K) ε z0)).rank = Fintype.card (Σ i, Fin (ε i)) := by
  rw [LpadX, LpadY, KryK.gen_fromCols, gen_zero, KryK.rank_fromCols_zero', gen_blockDiagonal',
    KryK.rank_gen_blockL]

/-- **`dim ker M* = s* − r₁*`**. -/
theorem kerdim {k : ℕ} (ε : Fin k → ℕ) (z0 : ℕ) :
    finrank (GF K) (LinearMap.ker (gen (LpadX (K := K) ε z0) (LpadY (K := K) ε z0)).mulVecLin) +
      Fintype.card (YI ε) = Fintype.card (XI ε z0) := by
  have hk := LinearMap.finrank_range_add_finrank_ker (gen (LpadX (K := K) ε z0) (LpadY (K := K) ε z0)).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hk
  have e : (gen (LpadX (K := K) ε z0) (LpadY (K := K) ε z0)).rank =
      finrank (GF K) (LinearMap.range (gen (LpadX (K := K) ε z0) (LpadY (K := K) ε z0)).mulVecLin) := rfl
  rw [rank_gen_Lpad] at e
  have e1 : Fintype.card (XI ε z0) = Fintype.card ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) := rfl
  have e2 : Fintype.card (YI ε) = Fintype.card (Σ i, Fin (ε i)) := rfl
  omega

theorem reindex_pow {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (e : m ≃ n)
    (M : Matrix m m K) (j : ℕ) : Matrix.reindex e e M ^ j = Matrix.reindex e e (M ^ j) := by
  induction j with
  | zero => simp [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  | succ j ih => rw [pow_succ, ih, KryK.rmr, ← pow_succ]

section Higher

variable [Infinite K] {k : ℕ} {ε : Fin k → ℕ} {z0 n : ℕ} {P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K}
  {QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K}

/-- **The higher identity** `M*(x, y) P*(x, y)^j Q*_Q(x, y) = 0`, from Lemma 3.1(1) on the space `{Q₁₂(t, x, y)}`. -/
theorem higher (hrk : ∀ t x y : K, (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y).rank ≤ Fintype.card (XI ε z0)) (x y : K)
    (j : ℕ) :
    (x • LpadX (K := K) ε z0 + y • LpadY (K := K) ε z0) * (x • P₁ + y • P₂) ^ j * (x • QQ₁ + y • QQ₂) = 0 := by
  let eX := Fintype.equivFin (XI ε z0)
  let eY := Fintype.equivFin (YI ε)
  let e₁ : XI ε z0 ⊕ YI ε ≃ Fin (Fintype.card (XI ε z0)) ⊕ Fin (Fintype.card (YI ε)) := Equiv.sumCongr eX eY
  let e₂ : XI ε z0 ⊕ Fin n ≃ Fin (Fintype.card (XI ε z0)) ⊕ Fin n := Equiv.sumCongr eX (Equiv.refl _)
  let J : (Fin 3 → K) →ₗ[K] Matrix (Fin (Fintype.card (XI ε z0)) ⊕ Fin (Fintype.card (YI ε)))
      (Fin (Fintype.card (XI ε z0)) ⊕ Fin n) K :=
    (LinearMap.proj 0).smulRight (Matrix.reindex e₁ e₂ (Matrix.fromBlocks 1 0 0 0)) +
      (LinearMap.proj 1).smulRight (Matrix.reindex e₁ e₂ (Matrix.fromBlocks P₁ QQ₁ (LpadX ε z0) 0)) +
      (LinearMap.proj 2).smulRight (Matrix.reindex e₁ e₂ (Matrix.fromBlocks P₂ QQ₂ (LpadY ε z0) 0))
  have hJ : ∀ v : Fin 3 → K, J v = Matrix.reindex e₁ e₂ (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ (v 0) (v 1) (v 2)) := by
    intro v
    rw [L23C6.Q12NF_eq]
    ext i j
    simp [J]
  have hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin (Fintype.card (XI ε z0)) ⊕ Fin (Fintype.card (YI ε)))
      (Fin (Fintype.card (XI ε z0)) ⊕ Fin n) K) ∈ LinearMap.range J := by
    refine ⟨![1, 0, 0], ?_⟩
    rw [hJ]
    ext (i | i) (j | j) <;> simp [e₁, e₂, Q12NF, Matrix.one_apply, Krylov.LpadX, Krylov.LpadY]
  have hbdd : BddAbove (Set.range fun v : Fin 3 → K => (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ (v 0) (v 1) (v 2)).rank) :=
    ⟨_, by rintro _ ⟨v, rfl⟩; exact hrk _ _ _⟩
  have hR : ∀ M ∈ LinearMap.range J, M.rank ≤ Fintype.card (XI ε z0) := by
    rintro _ ⟨v, rfl⟩
    rw [hJ, Matrix.rank_reindex]
    exact hrk _ _ _
  have h := (lem_higher_id K _ _ _ (LinearMap.range J) hA hR (J ![0, x, y]) ⟨_, rfl⟩).2 j
  rw [hJ] at h
  have b21 : (Matrix.reindex e₁ e₂ (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ (![0, x, y] 0) (![0, x, y] 1)
      (![0, x, y] 2))).toBlocks₂₁ =
      Matrix.reindex eY eX (x • LpadX (K := K) ε z0 + y • LpadY (K := K) ε z0) := by
    ext i j
    simp [e₁, e₂, Q12NF, Matrix.toBlocks₂₁]
  have b11 : (Matrix.reindex e₁ e₂ (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ (![0, x, y] 0) (![0, x, y] 1)
      (![0, x, y] 2))).toBlocks₁₁ =
      Matrix.reindex eX eX (x • P₁ + y • P₂) := by
    ext i j
    simp [e₁, e₂, Q12NF, Matrix.toBlocks₁₁]
  have b12 : (Matrix.reindex e₁ e₂ (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ (![0, x, y] 0) (![0, x, y] 1)
      (![0, x, y] 2))).toBlocks₁₂ =
      Matrix.reindex eX (Equiv.refl _) (x • QQ₁ + y • QQ₂) := by
    ext i j
    simp [e₁, e₂, Q12NF, Matrix.toBlocks₁₂]
  rw [b21, b11, b12, reindex_pow, KryK.rmr, KryK.rmr] at h
  refine (Matrix.reindex eY (Equiv.refl (Fin n))).injective ?_
  rw [h]
  ext i j
  simp

/-- **The higher identity over `K(x, y)`**: `M* (P*)^j Q*_Q = 0`. -/
theorem gen_higher (hrk : ∀ t x y : K, (Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y).rank ≤ Fintype.card (XI ε z0)) (j : ℕ) :
    gen (LpadX (K := K) ε z0) (LpadY (K := K) ε z0) * gen P₁ P₂ ^ j * gen QQ₁ QQ₂ = 0 := by
  have hP : genP (LpadX (K := K) ε z0) (LpadY (K := K) ε z0) * genP P₁ P₂ ^ j * genP QQ₁ QQ₂ = 0 := by
    apply eq_zero_of_eval
    intro pt
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_pow, eval_genP, eval_genP, eval_genP]
    exact higher hrk (pt 0) (pt 1) j
  rw [gen_eq_map, gen_eq_map, gen_eq_map, ← Matrix.map_pow, ← Matrix.map_mul, ← Matrix.map_mul, hP,
    Matrix.map_zero _ (map_zero _)]

end Higher

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- **`𝒦_F ⊆ ker M*`**. -/
theorem krylov_le_ker [Infinite K] (F : NF22 L B₀ B₁ B₂) :
    krylovSpNF F ≤ LinearMap.ker (gen (LpadX (K := K) F.ε F.z0) (LpadY (K := K) F.ε F.z0)).mulVecLin := by
  have hrk : ∀ t x y : K, (Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y).rank ≤ Fintype.card (XI F.ε F.z0) := by
    intro t x y
    rw [← F.crk12]
    refine le_csSup ⟨Fintype.card (XI F.ε F.z0 ⊕ Fin F.n), ?_⟩ ⟨![t, x, y], rfl⟩
    rintro _ ⟨v, rfl⟩
    exact Matrix.rank_le_card_width _
  refine Submodule.span_le.mpr fun v hv => ?_
  obtain ⟨j, w, rfl⟩ := Set.mem_iUnion.1 hv
  show gen (LpadX (K := K) F.ε F.z0) (LpadY (K := K) F.ε F.z0) *ᵥ
    ((gen F.P₁ F.P₂ ^ j * gen F.QQ₁ F.QQ₂) *ᵥ w) = 0
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, gen_higher hrk j, Matrix.zero_mulVec]

/-- **`r_{Q_Q} ≤ dim 𝒦_F`**. -/
theorem rQQ_le (F : NF22 L B₀ B₁ B₂) : rQQ L B₀ ≤ finrank (GF K) (krylovSpNF F) := by
  have hrange : LinearMap.range (gen F.QQ₁ F.QQ₂).mulVecLin ≤ krylovSpNF F := by
    rintro _ ⟨w, rfl⟩
    refine Submodule.subset_span (Set.mem_iUnion.2 ⟨0, w, ?_⟩)
    show (gen F.P₁ F.P₂ ^ 0 * gen F.QQ₁ F.QQ₂) *ᵥ w = gen F.QQ₁ F.QQ₂ *ᵥ w
    rw [pow_zero, Matrix.one_mul]
  rw [← F.crkQQ]
  refine csSup_le ⟨_, ⟨![0, 0], rfl⟩⟩ fun _ ⟨v, hv⟩ => ?_
  rw [← hv]
  exact (rank_eval_le v F.QQ₁ F.QQ₂).trans (Submodule.finrank_mono hrange)

end KryNF

open KryNF in
/-- **Lemma 2.2(2)** for the terminal pencil of every normal form. -/
theorem lem22_krylov_nf : NF.stmt_lem22_krylov_nf := by
  intro K _ _ r c b L B₀ B₁ B₂ F
  exact ⟨kerdim F.ε F.z0, Submodule.finrank_mono (krylov_le_ker F), rQQ_le F⟩

end KDV
