import KDV.Span1
import KDV.Dim2

/-!
# The sharpness witnesses `Alt₃` and `Alt₃ ⊕ (u, s, t)ᵀ` of [Tom26c, Theorem 1.4(3)]

Let `Alt₃(p) = [[0, p₀, p₁], [−p₀, 0, p₂], [−p₁, −p₂, 0]]` and `W(p) = Alt₃(p) ⊕ p` (`6 × 4`, shared variables).

* `Alt₃` (`altQ`): `crk = 2` (`Alt₃(p) (p₂, −p₁, p₀)ᵀ = 0`), `ncrk = 3`, `d_col = d_row = 3`. For `ncrk ≥ 3` it
  suffices that `dim Alt₃·U ≥ dim U` for every `U ⊆ K³` (`ncrk_ge`). For `a ≠ 0` two of `Alt₃(e_v) a` are
  independent (`alt_two`), and `Alt₃·K³ = K³`.
* `W` (`wQ`): `crk = 3`, `ncrk = 4`, `d_col = 6`. Let `U ⊆ K⁴`. If some `u ∈ U` has `u₃ ≠ 0`, then
  `p ↦ W(p) u = (Alt₃(p) ũ, u₃ p)` is injective, so `dim W·U ≥ 3`, and `W·K⁴ = K⁶`. Otherwise `U ⊆ K³ ⊕ 0`, and the
  `Alt₃` argument applies to the first three coordinates.
* `Wᵀ` (`wTQ`): `crk = 3`, `ncrk = 4` (`ncrk(S) ≤ ncrk(Sᵀ)`), `d_row = d_col(W) = 6`.
-/

namespace KDV.P3W

open MLNC Matrix Module

variable {K : Type} [Field K]

/-! ### Tools -/

theorem le_finrank_of_li {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (S : Submodule K V) (v : Fin n → V) (hv : LinearIndependent K v) (hS : ∀ i, v i ∈ S) : n ≤ finrank K S := by
  have h1 := finrank_span_eq_card hv
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hS))

theorem rank_add_one_le {c n : ℕ} (A : Matrix (Fin c) (Fin n) K) {v : Fin n → K} (hv : v ≠ 0)
    (hAv : A *ᵥ v = 0) : A.rank + 1 ≤ n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h
  have h1 : finrank K (K ∙ v) = 1 := finrank_span_singleton hv
  have h2 : (K ∙ v) ≤ LinearMap.ker A.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hAv
  have h3 := Submodule.finrank_mono h2
  rw [Matrix.rank]
  omega

theorem eq_top_of_single {n : ℕ} (S : Submodule K (Fin n → K)) (h : ∀ i, Pi.single i (1 : K) ∈ S) : S = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ => ?_
  have e : Pi.single i (x i) = x i • Pi.single i (1 : K) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [e]
  exact S.smul_mem _ (h i)

/-- The image `Q·U = span {M(p) u : p, u ∈ U}`. -/
def img {c b : ℕ} (M : (Fin 3 → K) → Matrix (Fin c) (Fin b) K) (U : Submodule K (Fin b → K)) :
    Submodule K (Fin c → K) :=
  Submodule.span K {x | ∃ p, ∃ u ∈ U, x = M p *ᵥ u}

theorem mem_img {c b : ℕ} (M : (Fin 3 → K) → Matrix (Fin c) (Fin b) K) {U : Submodule K (Fin b → K)} (p : Fin 3 → K)
    {u : Fin b → K} (hu : u ∈ U) : M p *ᵥ u ∈ img M U :=
  Submodule.subset_span ⟨p, u, hu, rfl⟩

/-- A lower bound for `ncrk` of the range of a linear family: `dim Q·U + codim U ≥ N` for every `U`. -/
theorem ncrk_ge {c b : ℕ} (L : (Fin 3 → K) →ₗ[K] Matrix (Fin c) (Fin b) K) (N : ℕ)
    (h : ∀ U : Submodule K (Fin b → K), N ≤ finrank K (img L U) + (b - finrank K U)) :
    N ≤ ncrkOver K (LinearMap.range L : Set (Matrix (Fin c) (Fin b) K)) := by
  unfold MLNC.ncrkOver
  refine le_csInf ⟨_, ⊥, ⊥, fun A _ u hu => ?_, rfl⟩ ?_
  · rw [(Submodule.mem_bot K).mp hu, Matrix.mulVec_zero]
    exact zero_mem _
  · rintro s ⟨U, V, hUV, rfl⟩
    have hle : img L U ≤ V := by
      rw [img, Submodule.span_le]
      rintro x ⟨p, u, hu, rfl⟩
      have := hUV (L p) ⟨p, rfl⟩ u hu
      rwa [HigherId2.map_algebraMap_self] at this
    have h1 := Submodule.finrank_mono hle
    have h2 := h U
    omega

theorem ncrk_le_width {c b : ℕ} (S : Set (Matrix (Fin c) (Fin b) K)) : ncrkOver K S ≤ b := by
  have := Popcount.ncrk_le_of_hasComp S (Popcount.hasComp_cols S)
  rwa [Fintype.card_fin] at this

theorem ncrk_le_height {c b : ℕ} (S : Set (Matrix (Fin c) (Fin b) K)) : ncrkOver K S ≤ c := by
  have := Popcount.ncrk_le_of_hasComp S (Popcount.hasComp_rows S)
  rwa [Fintype.card_fin] at this

/-- `sSup` of the ranks on `Q` is `r` once some element has rank `r` and none has more. -/
theorem sSup_rank_eq {c b r : ℕ} (Q : Submodule K (Matrix (Fin c) (Fin b) K)) (B₀ : Matrix (Fin c) (Fin b) K)
    (h₀ : B₀ ∈ Q) (hr : B₀.rank = r) (hle : ∀ B ∈ Q, B.rank ≤ r) :
    sSup ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' Q) = r := by
  have hmem : r ∈ (fun B : Matrix (Fin c) (Fin b) K => B.rank) '' Q := ⟨B₀, h₀, hr⟩
  have hub : r ∈ upperBounds ((fun B : Matrix (Fin c) (Fin b) K => B.rank) '' Q) := by
    rintro _ ⟨B, hB, rfl⟩
    exact hle B hB
  exact le_antisymm (csSup_le ⟨r, hmem⟩ hub) (le_csSup ⟨r, hub⟩ hmem)

/-! ### `Alt₃` -/

/-- `Alt₃(p) = [[0, p₀, p₁], [−p₀, 0, p₂], [−p₁, −p₂, 0]]`. -/
def altM (p : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K := !![0, p 0, p 1; -p 0, 0, p 2; -p 1, -p 2, 0]

/-- `p ↦ Alt₃(p)`. -/
def altL : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun := altM
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [altM] <;> ring
  map_smul' a p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [altM]

/-- The space `Alt₃`. -/
def altQ : Submodule K (Matrix (Fin 3) (Fin 3) K) := LinearMap.range (altL (K := K))

theorem altM_mulVec (p a : Fin 3 → K) :
    altM p *ᵥ a = ![p 0 * a 1 + p 1 * a 2, -(p 0 * a 0) + p 2 * a 2, -(p 1 * a 0) + -(p 2 * a 1)] := by
  funext i
  fin_cases i <;> simp [altM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem altM_transpose (p : Fin 3 → K) : (altM p)ᵀ = altM (-p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [altM]

theorem rank_altM_le (p : Fin 3 → K) : (altM p).rank ≤ 2 := by
  by_cases hp : p = 0
  · have : altM p = 0 := by
      subst hp
      ext i j
      fin_cases i <;> fin_cases j <;> simp [altM]
    rw [this, Matrix.rank_zero]
    omega
  · have hv : (![p 2, -p 1, p 0] : Fin 3 → K) ≠ 0 := by
      intro h
      apply hp
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      simp at e0 e1 e2
      funext i
      fin_cases i <;> simp [e0, e1, e2]
    have hk : altM p *ᵥ ![p 2, -p 1, p 0] = 0 := by
      rw [altM_mulVec]
      funext i
      fin_cases i <;> simp <;> ring
    have := rank_add_one_le (altM p) hv hk
    omega

/-- For `a ≠ 0`, two of the vectors `Alt₃(e_v) a` are linearly independent. -/
theorem alt_two (a : Fin 3 → K) (ha : a ≠ 0) :
    ∃ p q : Fin 3 → K, LinearIndependent K ![altM p *ᵥ a, altM q *ᵥ a] := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  fin_cases i
  · refine ⟨![1, 0, 0], ![0, 1, 0], LinearIndependent.pair_iff.mpr fun s t h => ?_⟩
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [altM_mulVec] at h1 h2
    simp at h1 h2 hi
    exact ⟨h1.resolve_right hi, h2.resolve_right hi⟩
  · refine ⟨![1, 0, 0], ![0, 0, 1], LinearIndependent.pair_iff.mpr fun s t h => ?_⟩
    have h1 := congrFun h 0
    have h2 := congrFun h 2
    simp only [altM_mulVec] at h1 h2
    simp at h1 h2 hi
    exact ⟨h1.resolve_right hi, h2.resolve_right hi⟩
  · refine ⟨![0, 1, 0], ![0, 0, 1], LinearIndependent.pair_iff.mpr fun s t h => ?_⟩
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    simp only [altM_mulVec] at h1 h2
    simp at h1 h2 hi
    exact ⟨h1.resolve_right hi, h2.resolve_right hi⟩

/-- Every unit vector is a column of some `Alt₃(p)`. -/
theorem alt_single (i : Fin 3) : ∃ p a : Fin 3 → K, Pi.single i 1 = altM p *ᵥ a := by
  fin_cases i
  · exact ⟨![1, 0, 0], ![0, 1, 0], by rw [altM_mulVec]; funext j; fin_cases j <;> simp⟩
  · exact ⟨![0, 0, 1], ![0, 0, 1], by rw [altM_mulVec]; funext j; fin_cases j <;> simp⟩
  · exact ⟨![0, -1, 0], ![1, 0, 0], by rw [altM_mulVec]; funext j; fin_cases j <;> simp⟩

theorem alt_img_top : img (altM (K := K)) ⊤ = ⊤ :=
  eq_top_of_single _ fun i => by
    obtain ⟨p, a, e⟩ := alt_single (K := K) i
    rw [e]
    exact mem_img _ p Submodule.mem_top

/-- `dim Alt₃·U ≥ dim U`. -/
theorem alt_img_ge (U : Submodule K (Fin 3 → K)) : finrank K U ≤ finrank K (img altM U) := by
  by_cases hU : U = ⊥
  · rw [hU, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨a, haU, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨p, q, hli⟩ := alt_two a ha
  have h2 : 2 ≤ finrank K (img altM U) := le_finrank_of_li _ _ hli fun i => by
    fin_cases i
    · exact mem_img _ p haU
    · exact mem_img _ q haU
  have hle := Submodule.finrank_le U
  rw [Module.finrank_fin_fun] at hle
  by_cases h3 : finrank K U = 3
  · have hUt : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h3, Module.finrank_fin_fun])
    rw [hUt, alt_img_top]
  · omega

theorem finrank_altQ : finrank K (altQ (K := K)) ≤ 3 :=
  (LinearMap.finrank_range_le _).trans (by rw [Module.finrank_fin_fun])

theorem crk_altQ : sSup ((fun B : Matrix (Fin 3) (Fin 3) K => B.rank) '' (altQ (K := K))) = 2 := by
  refine sSup_rank_eq altQ (altM ![1, 0, 0]) ⟨_, rfl⟩ (le_antisymm (rank_altM_le _) ?_) ?_
  · have hli : LinearIndependent K ![altM ![1, 0, 0] *ᵥ ![0, 1, 0], altM (K := K) ![1, 0, 0] *ᵥ ![1, 0, 0]] := by
      refine LinearIndependent.pair_iff.mpr fun s t h => ?_
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [altM_mulVec] at h0 h1
      simp at h0 h1
      exact ⟨h0, h1⟩
    rw [Matrix.rank]
    exact le_finrank_of_li _ _ hli fun i => by fin_cases i <;> exact ⟨_, rfl⟩
  · rintro B ⟨p, rfl⟩
    exact rank_altM_le p

theorem ncrk_altQ : ncrkOver K (altQ (K := K) : Set (Matrix (Fin 3) (Fin 3) K)) = 3 := by
  refine le_antisymm (ncrk_le_width _) (ncrk_ge altL 3 fun U => ?_)
  have h1 := alt_img_ge U
  have h2 := Submodule.finrank_le U
  rw [Module.finrank_fin_fun] at h2
  exact le_trans (by omega) (Nat.add_le_add_right h1 _)

theorem span_alt_top :
    Submodule.span K (⋃ B ∈ (altQ (K := K) : Set (Matrix (Fin 3) (Fin 3) K)), Set.range B.mulVecLin) = ⊤ :=
  eq_top_of_single _ fun i => by
    obtain ⟨p, a, e⟩ := alt_single (K := K) i
    rw [e]
    exact Submodule.subset_span (Set.mem_biUnion (⟨p, rfl⟩ : altM p ∈ altQ (K := K)) ⟨a, rfl⟩)

theorem dcol_altQ :
    finrank K (Submodule.span K (⋃ B ∈ (altQ (K := K) : Set (Matrix (Fin 3) (Fin 3) K)),
      Set.range B.mulVecLin)) = 3 := by
  rw [span_alt_top, finrank_top, Module.finrank_fin_fun]

theorem drow_altQ :
    finrank K (Submodule.span K (⋃ B ∈ (altQ (K := K) : Set (Matrix (Fin 3) (Fin 3) K)),
      Set.range Bᵀ.mulVecLin)) = 3 := by
  have htop : Submodule.span K (⋃ B ∈ (altQ (K := K) : Set (Matrix (Fin 3) (Fin 3) K)),
      Set.range Bᵀ.mulVecLin) = ⊤ :=
    eq_top_of_single _ fun i => by
      obtain ⟨p, a, e⟩ := alt_single (K := K) i
      rw [e]
      refine Submodule.subset_span (Set.mem_biUnion (⟨-p, rfl⟩ : altM (-p) ∈ altQ (K := K)) ⟨a, ?_⟩)
      rw [altM_transpose, neg_neg]
      rfl
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-! ### `W = Alt₃ ⊕ (u, s, t)ᵀ` -/

/-- `W(p) = Alt₃(p) ⊕ p`, a `6 × 4` matrix in shared variables. -/
def wM (p : Fin 3 → K) : Matrix (Fin 6) (Fin 4) K :=
  !![0, p 0, p 1, 0; -p 0, 0, p 2, 0; -p 1, -p 2, 0, 0; 0, 0, 0, p 0; 0, 0, 0, p 1; 0, 0, 0, p 2]

/-- `p ↦ W(p)`. -/
def wL : (Fin 3 → K) →ₗ[K] Matrix (Fin 6) (Fin 4) K where
  toFun := wM
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wM] <;> ring
  map_smul' a p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wM]

/-- The space `W`. -/
def wQ : Submodule K (Matrix (Fin 6) (Fin 4) K) := LinearMap.range (wL (K := K))

theorem wM_mulVec (p : Fin 3 → K) (u : Fin 4 → K) :
    wM p *ᵥ u = ![p 0 * u 1 + p 1 * u 2, -(p 0 * u 0) + p 2 * u 2, -(p 1 * u 0) + -(p 2 * u 1), p 0 * u 3,
      p 1 * u 3, p 2 * u 3] := by
  funext i
  fin_cases i <;> simp [wM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem rank_wM_le (p : Fin 3 → K) : (wM p).rank ≤ 3 := by
  by_cases hp : p = 0
  · have : wM p = 0 := by
      subst hp
      ext i j
      fin_cases i <;> fin_cases j <;> simp [wM]
    rw [this, Matrix.rank_zero]
    omega
  · have hv : (![p 2, -p 1, p 0, 0] : Fin 4 → K) ≠ 0 := by
      intro h
      apply hp
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      simp at e0 e1 e2
      funext i
      fin_cases i <;> simp [e0, e1, e2]
    have hk : wM p *ᵥ ![p 2, -p 1, p 0, 0] = 0 := by
      rw [wM_mulVec]
      funext i
      fin_cases i <;> simp <;> ring
    have := rank_add_one_le (wM p) hv hk
    omega

theorem rank_wM_e0 : (wM (K := K) ![1, 0, 0]).rank = 3 := by
  refine le_antisymm (rank_wM_le _) ?_
  have hli : LinearIndependent K ![wM (K := K) ![1, 0, 0] *ᵥ ![0, 1, 0, 0], wM ![1, 0, 0] *ᵥ ![1, 0, 0, 0],
      wM ![1, 0, 0] *ᵥ ![0, 0, 0, 1]] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    rw [Fin.sum_univ_three] at hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h3 := congrFun hg 3
    simp only [wM_mulVec] at h0 h1 h3
    simp at h0 h1 h3
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h3
  rw [Matrix.rank]
  exact le_finrank_of_li _ _ hli fun i => by fin_cases i <;> exact ⟨_, rfl⟩

/-- Every unit vector of `K⁶` is a column of some `W(p)`, through a vector with `u₃ = 0` for the first three. -/
theorem w_single (i : Fin 6) :
    ∃ (p : Fin 3 → K) (a : Fin 4 → K), Pi.single i 1 = wM p *ᵥ a ∧ ((i : ℕ) < 3 → a 3 = 0) := by
  fin_cases i
  · exact ⟨![1, 0, 0], ![0, 1, 0, 0], by rw [wM_mulVec]; funext j; fin_cases j <;> simp, by simp⟩
  · exact ⟨![0, 0, 1], ![0, 0, 1, 0], by rw [wM_mulVec]; funext j; fin_cases j <;> simp, by simp⟩
  · exact ⟨![0, -1, 0], ![1, 0, 0, 0], by rw [wM_mulVec]; funext j; fin_cases j <;> simp, by simp⟩
  · exact ⟨![1, 0, 0], ![0, 0, 0, 1], by rw [wM_mulVec]; funext j; fin_cases j <;> simp, by simp⟩
  · exact ⟨![0, 1, 0], ![0, 0, 0, 1], by rw [wM_mulVec]; funext j; fin_cases j <;> simp, by simp⟩
  · exact ⟨![0, 0, 1], ![0, 0, 0, 1], by rw [wM_mulVec]; funext j; fin_cases j <;> simp, by simp⟩

theorem w_img_top : img (wM (K := K)) ⊤ = ⊤ :=
  eq_top_of_single _ fun i => by
    obtain ⟨p, a, e, -⟩ := w_single (K := K) i
    rw [e]
    exact mem_img _ p Submodule.mem_top

/-- The hyperplane `u₃ = 0`. -/
theorem finrank_hyp : finrank K (LinearMap.ker (LinearMap.proj (3 : Fin 4) : (Fin 4 → K) →ₗ[K] K)) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (3 : Fin 4) : (Fin 4 → K) →ₗ[K] K)
  have hr : LinearMap.range (LinearMap.proj (3 : Fin 4) : (Fin 4 → K) →ₗ[K] K) = ⊤ :=
    LinearMap.range_eq_top.mpr fun x => ⟨Pi.single 3 x, by simp⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- `dim W·U ≥ dim U` when some `u ∈ U` has `u₃ ≠ 0`. -/
theorem w_img_ge_A (U : Submodule K (Fin 4 → K)) {u : Fin 4 → K} (huU : u ∈ U) (hu : u 3 ≠ 0) :
    finrank K U ≤ finrank K (img wM U) := by
  have hle := Submodule.finrank_le U
  rw [Module.finrank_fin_fun] at hle
  have hli : LinearIndependent K ![wM ![1, 0, 0] *ᵥ u, wM ![0, 1, 0] *ᵥ u, wM ![0, 0, 1] *ᵥ u] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    rw [Fin.sum_univ_three] at hg
    have h3 := congrFun hg 3
    have h4 := congrFun hg 4
    have h5 := congrFun hg 5
    simp only [wM_mulVec] at h3 h4 h5
    simp at h3 h4 h5
    intro i
    fin_cases i
    · exact h3.resolve_right hu
    · exact h4.resolve_right hu
    · exact h5.resolve_right hu
  have h3 : 3 ≤ finrank K (img wM U) := le_finrank_of_li _ _ hli fun i => by
    fin_cases i
    · exact mem_img _ _ huU
    · exact mem_img _ _ huU
    · exact mem_img _ _ huU
  by_cases h4 : finrank K U = 4
  · have hUt : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h4, Module.finrank_fin_fun])
    rw [hUt, w_img_top, finrank_top, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega
  · omega

/-- The unit vectors `e₀, e₁, e₂` of `K⁶` are linearly independent. -/
theorem li_e012 : LinearIndependent K ![(Pi.single 0 1 : Fin 6 → K), Pi.single 1 1, Pi.single 2 1] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  rw [Fin.sum_univ_three] at hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp at h0 h1 h2
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- `dim W·U ≥ dim U` when `U ⊆ K³ ⊕ 0`. -/
theorem w_img_ge_B (U : Submodule K (Fin 4 → K)) (hA : ∀ u ∈ U, u 3 = 0) :
    finrank K U ≤ finrank K (img wM U) := by
  have hUH : U ≤ LinearMap.ker (LinearMap.proj (3 : Fin 4) : (Fin 4 → K) →ₗ[K] K) := fun u hu => by
    rw [LinearMap.mem_ker, LinearMap.proj_apply]
    exact hA u hu
  have hU3 : finrank K U ≤ 3 := (Submodule.finrank_mono hUH).trans finrank_hyp.le
  by_cases hU : U = ⊥
  · rw [hU, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨a, haU, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have ha' : (![a 0, a 1, a 2] : Fin 3 → K) ≠ 0 := by
    intro h
    apply ha
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp at e0 e1 e2
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact hA a haU
  obtain ⟨p, q, hli⟩ := alt_two _ ha'
  have hli' : LinearIndependent K ![wM p *ᵥ a, wM q *ᵥ a] := by
    refine LinearIndependent.pair_iff.mpr fun s t h => LinearIndependent.pair_iff.mp hli s t ?_
    funext j
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [wM_mulVec] at h0 h1 h2
    fin_cases j
    · simpa [altM_mulVec] using h0
    · simpa [altM_mulVec] using h1
    · simpa [altM_mulVec] using h2
  have h2 : 2 ≤ finrank K (img wM U) := le_finrank_of_li _ _ hli' fun i => by
    fin_cases i
    · exact mem_img _ p haU
    · exact mem_img _ q haU
  by_cases h3 : finrank K U = 3
  · have hUe : U = LinearMap.ker (LinearMap.proj (3 : Fin 4) : (Fin 4 → K) →ₗ[K] K) :=
      Submodule.eq_of_le_of_finrank_eq hUH (by rw [h3, finrank_hyp])
    have hmem : ∀ i : Fin 6, (i : ℕ) < 3 → (Pi.single i 1 : Fin 6 → K) ∈ img wM U := by
      intro i hi
      obtain ⟨p, a, e, ha3⟩ := w_single (K := K) i
      rw [e]
      refine mem_img _ p ?_
      rw [hUe, LinearMap.mem_ker, LinearMap.proj_apply]
      exact ha3 hi
    have h3' : 3 ≤ finrank K (img wM U) := le_finrank_of_li _ _ li_e012 fun i => by
      fin_cases i
      · exact hmem 0 (by norm_num)
      · exact hmem 1 (by norm_num)
      · exact hmem 2 (by norm_num)
    omega
  · omega

/-- `dim W·U ≥ dim U`. -/
theorem w_img_ge (U : Submodule K (Fin 4 → K)) : finrank K U ≤ finrank K (img wM U) := by
  by_cases hA : ∃ u ∈ U, u 3 ≠ 0
  · obtain ⟨u, huU, hu⟩ := hA
    exact w_img_ge_A U huU hu
  · exact w_img_ge_B U fun u hu => by_contra fun h => hA ⟨u, hu, h⟩

theorem finrank_wQ : finrank K (wQ (K := K)) ≤ 3 :=
  (LinearMap.finrank_range_le _).trans (by rw [Module.finrank_fin_fun])

theorem crk_wQ : sSup ((fun B : Matrix (Fin 6) (Fin 4) K => B.rank) '' (wQ (K := K))) = 3 :=
  sSup_rank_eq wQ (wM ![1, 0, 0]) ⟨_, rfl⟩ rank_wM_e0 fun _ ⟨p, hp⟩ => hp ▸ rank_wM_le p

theorem ncrk_wQ : ncrkOver K (wQ (K := K) : Set (Matrix (Fin 6) (Fin 4) K)) = 4 := by
  refine le_antisymm (ncrk_le_width _) (ncrk_ge wL 4 fun U => ?_)
  have h1 := w_img_ge U
  have h2 := Submodule.finrank_le U
  rw [Module.finrank_fin_fun] at h2
  exact le_trans (by omega) (Nat.add_le_add_right h1 _)

theorem span_w_top :
    Submodule.span K (⋃ B ∈ (wQ (K := K) : Set (Matrix (Fin 6) (Fin 4) K)), Set.range B.mulVecLin) = ⊤ :=
  eq_top_of_single _ fun i => by
    obtain ⟨p, a, e, -⟩ := w_single (K := K) i
    rw [e]
    exact Submodule.subset_span (Set.mem_biUnion (⟨p, rfl⟩ : wM p ∈ wQ (K := K)) ⟨a, rfl⟩)

theorem dcol_wQ :
    finrank K (Submodule.span K (⋃ B ∈ (wQ (K := K) : Set (Matrix (Fin 6) (Fin 4) K)),
      Set.range B.mulVecLin)) = 6 := by
  rw [span_w_top, finrank_top, Module.finrank_fin_fun]

/-! ### `Wᵀ` -/

/-- The space `Wᵀ`. -/
noncomputable def wTQ : Submodule K (Matrix (Fin 4) (Fin 6) K) := (wQ (K := K)).map (Span1.TT K (Fin 6) (Fin 4))

theorem wTQ_coe : (wTQ (K := K) : Set (Matrix (Fin 4) (Fin 6) K)) = Matrix.transpose '' (wQ (K := K) : Set _) := by
  rw [wTQ, Submodule.map_coe]
  rfl

theorem finrank_wTQ : finrank K (wTQ (K := K)) ≤ 3 :=
  (Submodule.finrank_map_le _ _).trans finrank_wQ

theorem crk_wTQ : sSup ((fun B : Matrix (Fin 4) (Fin 6) K => B.rank) '' (wTQ (K := K))) = 3 := by
  refine sSup_rank_eq wTQ (wM ![1, 0, 0])ᵀ ⟨wM ![1, 0, 0], ⟨_, rfl⟩, rfl⟩
    ((Matrix.rank_transpose _).trans rank_wM_e0) ?_
  rintro B ⟨A, ⟨p, rfl⟩, rfl⟩
  exact (Matrix.rank_transpose _).le.trans (rank_wM_le p)

theorem ncrk_wTQ : ncrkOver K (wTQ (K := K) : Set (Matrix (Fin 4) (Fin 6) K)) = 4 := by
  refine le_antisymm (ncrk_le_height _) ?_
  rw [wTQ_coe]
  calc 4 = ncrkOver K (wQ (K := K) : Set (Matrix (Fin 6) (Fin 4) K)) := ncrk_wQ.symm
    _ ≤ _ := Span1.ncrk_le_transpose _

theorem drow_wTQ :
    finrank K (Submodule.span K (⋃ B ∈ (wTQ (K := K) : Set (Matrix (Fin 4) (Fin 6) K)),
      Set.range Bᵀ.mulVecLin)) = 6 := by
  have htop : Submodule.span K (⋃ B ∈ (wTQ (K := K) : Set (Matrix (Fin 4) (Fin 6) K)),
      Set.range Bᵀ.mulVecLin) = ⊤ :=
    eq_top_of_single _ fun i => by
      obtain ⟨p, a, e, -⟩ := w_single (K := K) i
      rw [e]
      refine Submodule.subset_span (Set.mem_biUnion
        (⟨wM p, ⟨p, rfl⟩, rfl⟩ : (wM p)ᵀ ∈ wTQ (K := K)) ⟨a, ?_⟩)
      rw [Matrix.transpose_transpose]
      rfl
  rw [htop, finrank_top, Module.finrank_fin_fun]

end KDV.P3W
