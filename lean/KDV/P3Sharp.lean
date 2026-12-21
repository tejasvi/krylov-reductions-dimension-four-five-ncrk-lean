import KDV.SpecP3S
import KDV.P3Thm14
import KDV.P3Wit

/-!
# [Tom26c] Theorem 1.4: exactness in (2) and sharpness in (3)

* `p3_dim3_full`: `stmt_p3_dim3` (`p3_dim3`) with `MLNC.thm_dim3_exact`.
* `p3_span3_sharp`, `p3_span3_sharp_row`: the bound of Theorem 1.4(3) is attained, with `ncrk(Q) > r_Q` for
  `r_Q ≥ 2`, by the paper's witnesses:
  * `r_Q = 1`: `X_1 = (x, y, z)ᵀ` (more generally `X_r = (x, y, z)ᵀ ⊗ I_r`, the span of the three `3r × r` block
    columns `sharpE r k`): every nonzero element is injective, so `crk = r`; `crk ≤ ncrk` (`Dim2.crk_le_ncrk`) and
    the trivial compression give `ncrk = r`; the columns of the three blocks are all the unit vectors, so
    `d_Q = 3r = 3(2r − r)`. The row version uses the transposes.
  * `r_Q = 2`: `Alt₃` (`P3W.altQ`), `crk = 2`, `ncrk = 3`, `d_col = d_row = 3 = 3(4 − 3)`; `Alt₃ᵀ = −Alt₃`, so the
    same space serves the row version.
  * `r_Q = 3`: `W = Alt₃(u, s, t) ⊕ (u, s, t)ᵀ` (`P3W.wQ`), `crk = 3`, `ncrk = 4`, `d_col = 6 = 3(6 − 4)`; the row
    version uses `Wᵀ` (`P3W.wTQ`, `d_row = 6`).
* `p3_span3_full`: Theorem 1.4(3) in full, relative to `H_KCF` (only the inequality `p3_span3` uses it).
-/

namespace KDV.P3

open MLNC Matrix Module

variable {K : Type} [Field K]

theorem sharpIdx_lt (r : ℕ) (k : Fin 3) (j : Fin r) : (k : ℕ) * r + j < 3 * r := by
  have hk := k.isLt
  have hj := j.isLt
  have h1 : (k : ℕ) * r ≤ 2 * r := Nat.mul_le_mul_right r (by omega)
  omega

/-- The row index `k r + j` of block `k`. -/
def sharpIdx (r : ℕ) (k : Fin 3) (j : Fin r) : Fin (3 * r) := ⟨(k : ℕ) * r + j, sharpIdx_lt r k j⟩

/-- Block column `k` of `X_r`: the `3r × r` matrix with entries `1` at `(k r + j, j)` and `0` elsewhere. -/
def sharpE (r : ℕ) (k : Fin 3) : Matrix (Fin (3 * r)) (Fin r) K :=
  fun i j => if (i : ℕ) = (k : ℕ) * r + j then 1 else 0

theorem sharpE_mulVec_single (r : ℕ) (k : Fin 3) (j : Fin r) (a : K) :
    sharpE r k *ᵥ Pi.single j a = Pi.single (sharpIdx r k j) a := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simp only [sharpE, sharpIdx, Fin.ext_iff, ite_mul, one_mul, zero_mul]

theorem sharpE_mulVec_idx (r : ℕ) (k : Fin 3) (j : Fin r) (v : Fin r → K) :
    (sharpE r k *ᵥ v) (sharpIdx r k j) = v j := by
  have h : ∀ x : Fin r, ((k : ℕ) * r + j = (k : ℕ) * r + x) ↔ j = x := by
    intro x
    rw [Fin.ext_iff]
    omega
  simp only [Matrix.mulVec, dotProduct, sharpE, sharpIdx, Fin.val_mk, h, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem sharpE_inj (r : ℕ) (k : Fin 3) : Function.Injective (sharpE (K := K) r k).mulVecLin := by
  intro v w hvw
  funext j
  have h := congrFun hvw (sharpIdx r k j)
  rwa [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, sharpE_mulVec_idx, sharpE_mulVec_idx] at h

theorem rank_sharpE (r : ℕ) (k : Fin 3) : (sharpE (K := K) r k).rank = r := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (sharpE_inj r k), Module.finrank_fin_fun]

/-- A set of vectors containing every column combination of every block spans `K^{3r}`. -/
theorem span_eq_top (r : ℕ) (T : Set (Fin (3 * r) → K)) (hT : ∀ (k : Fin 3) (v : Fin r → K), sharpE r k *ᵥ v ∈ T) :
    Submodule.span K T = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ => Submodule.subset_span ?_
  have hi := i.isLt
  have hr : 0 < r := by omega
  have hk : (i : ℕ) / r < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hj : (i : ℕ) % r < r := Nat.mod_lt _ hr
  have he : sharpIdx r ⟨(i : ℕ) / r, hk⟩ ⟨(i : ℕ) % r, hj⟩ = i :=
    Fin.ext (show (i : ℕ) / r * r + (i : ℕ) % r = i from Nat.div_add_mod' _ _)
  have h := hT ⟨(i : ℕ) / r, hk⟩ (Pi.single ⟨(i : ℕ) % r, hj⟩ (x i))
  rwa [sharpE_mulVec_single, he] at h

/-- `sSup` of the ranks on `Q` is `r` once some element has rank `r` and none has more. -/
theorem sSup_rank_eq {c b r : ℕ} (Q : Submodule K (Matrix (Fin c) (Fin b) K)) (B₀ : Matrix (Fin c) (Fin b) K)
    (h₀ : B₀ ∈ Q) (hr : B₀.rank = r) (hle : ∀ B ∈ Q, B.rank ≤ r) :
    sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' Q) = r := by
  have hmem : r ∈ (fun B : Matrix (Fin c) (Fin b) K => B.rank) '' Q := ⟨B₀, h₀, hr⟩
  have hub : r ∈ upperBounds ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' Q) := by
    rintro _ ⟨B, hB, rfl⟩
    exact hle B hB
  exact le_antisymm (csSup_le ⟨r, hmem⟩ hub) (le_csSup ⟨r, hub⟩ hmem)

/-! ### The column witness `X_r` -/

/-- `X_r = (x₁ I_r; x₂ I_r; x₃ I_r)`: the span of the three block columns. -/
def sharpCol (r : ℕ) : Submodule K (Matrix (Fin (3 * r)) (Fin r) K) := Submodule.span K (Set.range (sharpE r))

theorem finrank_sharpCol (r : ℕ) : finrank K (sharpCol (K := K) r) ≤ 3 :=
  (finrank_range_le_card (R := K) (sharpE (K := K) r)).trans (by rw [Fintype.card_fin])

theorem crk_sharpCol (r : ℕ) :
    sSup ((fun B : Matrix (Fin (3 * r)) (Fin r) K => B.rank) '' (sharpCol (K := K) r)) = r :=
  sSup_rank_eq (sharpCol r) (sharpE r 0) (Submodule.subset_span ⟨0, rfl⟩) (rank_sharpE r 0)
    fun B _ => Matrix.rank_le_width B

theorem ncrk_sharpCol (r : ℕ) :
    ncrkOver K (sharpCol (K := K) r : Set (Matrix (Fin (3 * r)) (Fin r) K)) = r := by
  refine le_antisymm ?_ ((crk_sharpCol r).symm.le.trans (Dim2.crk_le_ncrk _))
  apply Nat.sInf_le
  refine ⟨⊥, ⊥, ?_, by simp⟩
  intro A _ u hu
  rw [Submodule.mem_bot] at hu ⊢
  rw [hu, Matrix.mulVec_zero]

theorem dcol_sharpCol (r : ℕ) :
    finrank K (Submodule.span K (⋃ B ∈ (sharpCol (K := K) r : Set (Matrix (Fin (3 * r)) (Fin r) K)),
      Set.range B.mulVecLin)) = 3 * r := by
  have hT : ∀ (k : Fin 3) (v : Fin r → K), sharpE r k *ᵥ v ∈
      ⋃ B ∈ (sharpCol (K := K) r : Set (Matrix (Fin (3 * r)) (Fin r) K)), Set.range B.mulVecLin := by
    intro k v
    exact Set.mem_biUnion (Submodule.subset_span ⟨k, rfl⟩ : sharpE r k ∈ sharpCol (K := K) r)
      ⟨v, Matrix.mulVecLin_apply _ _⟩
  rw [span_eq_top r _ hT, finrank_top, Module.finrank_fin_fun]

/-! ### The row witness `X_rᵀ` -/

/-- `X_rᵀ`: the span of the transposed blocks. -/
def sharpRow (r : ℕ) : Submodule K (Matrix (Fin r) (Fin (3 * r)) K) :=
  Submodule.span K (Set.range fun k => (sharpE r k)ᵀ)

theorem finrank_sharpRow (r : ℕ) : finrank K (sharpRow (K := K) r) ≤ 3 :=
  (finrank_range_le_card (R := K) fun k => (sharpE (K := K) r k)ᵀ).trans (by rw [Fintype.card_fin])

theorem crk_sharpRow (r : ℕ) :
    sSup ((fun B : Matrix (Fin r) (Fin (3 * r)) K => B.rank) '' (sharpRow (K := K) r)) = r :=
  sSup_rank_eq (sharpRow r) (sharpE r 0)ᵀ (Submodule.subset_span ⟨0, rfl⟩)
    ((Matrix.rank_transpose _).trans (rank_sharpE r 0)) fun B _ => Matrix.rank_le_height B

theorem ncrk_sharpRow (r : ℕ) :
    ncrkOver K (sharpRow (K := K) r : Set (Matrix (Fin r) (Fin (3 * r)) K)) = r := by
  refine le_antisymm ?_ ((crk_sharpRow r).symm.le.trans (Dim2.crk_le_ncrk _))
  apply Nat.sInf_le
  exact ⟨⊤, ⊤, fun _ _ _ _ => Submodule.mem_top, by simp⟩

theorem drow_sharpRow (r : ℕ) :
    finrank K (Submodule.span K (⋃ B ∈ (sharpRow (K := K) r : Set (Matrix (Fin r) (Fin (3 * r)) K)),
      Set.range Bᵀ.mulVecLin)) = 3 * r := by
  have hT : ∀ (k : Fin 3) (v : Fin r → K), sharpE r k *ᵥ v ∈
      ⋃ B ∈ (sharpRow (K := K) r : Set (Matrix (Fin r) (Fin (3 * r)) K)), Set.range Bᵀ.mulVecLin := by
    intro k v
    refine Set.mem_biUnion (Submodule.subset_span ⟨k, rfl⟩ : (sharpE r k)ᵀ ∈ sharpRow (K := K) r) ⟨v, ?_⟩
    rw [Matrix.transpose_transpose, Matrix.mulVecLin_apply]
  rw [span_eq_top r _ hT, finrank_top, Module.finrank_fin_fun]

/-! ### Theorem 1.4(2) and (3) in full -/

/-- **[Tom26c, Theorem 1.4(3)]**, sharpness of the column bound. -/
theorem p3_span3_sharp : stmt_p3_span3_sharp := by
  intro K _ _ rq h1 h3
  interval_cases rq
  · refine ⟨3 * 1, 1, sharpCol 1, finrank_sharpCol 1, crk_sharpCol 1, ?_, by omega⟩
    rw [dcol_sharpCol 1, ncrk_sharpCol 1]
    norm_num
  · refine ⟨3, 3, P3W.altQ, P3W.finrank_altQ, P3W.crk_altQ, ?_, fun _ => ?_⟩
    · rw [P3W.dcol_altQ, P3W.ncrk_altQ]
      norm_num
    · rw [P3W.ncrk_altQ]
      norm_num
  · refine ⟨6, 4, P3W.wQ, P3W.finrank_wQ, P3W.crk_wQ, ?_, fun _ => ?_⟩
    · rw [P3W.dcol_wQ, P3W.ncrk_wQ]
      norm_num
    · rw [P3W.ncrk_wQ]
      norm_num

/-- **[Tom26c, Theorem 1.4(3)]**, sharpness of the row bound. -/
theorem p3_span3_sharp_row : stmt_p3_span3_sharp_row := by
  intro K _ _ rq h1 h3
  interval_cases rq
  · refine ⟨1, 3 * 1, sharpRow 1, finrank_sharpRow 1, crk_sharpRow 1, ?_, by omega⟩
    rw [drow_sharpRow 1, ncrk_sharpRow 1]
    norm_num
  · refine ⟨3, 3, P3W.altQ, P3W.finrank_altQ, P3W.crk_altQ, ?_, fun _ => ?_⟩
    · rw [P3W.drow_altQ, P3W.ncrk_altQ]
      norm_num
    · rw [P3W.ncrk_altQ]
      norm_num
  · refine ⟨4, 6, P3W.wTQ, P3W.finrank_wTQ, P3W.crk_wTQ, ?_, fun _ => ?_⟩
    · rw [P3W.drow_wTQ, P3W.ncrk_wTQ]
      norm_num
    · rw [P3W.ncrk_wTQ]
      norm_num

/-- **[Tom26c, Theorem 1.4(2)]** in full, relative to `H_KCF`. -/
theorem p3_dim3_full (hK : H_KCF) : stmt_p3_dim3_full := ⟨p3_dim3 hK, MLNC.thm_dim3_exact⟩

/-- **[Tom26c, Theorem 1.4(3)]** in full, relative to `H_KCF`. -/
theorem p3_span3_full (hK : H_KCF) : stmt_p3_span3_full := ⟨p3_span3 hK, p3_span3_sharp, p3_span3_sharp_row⟩

end KDV.P3
