import KDV.R9AlgC

/-!
# The case analysis of the `r = 9` branch algebra (`stmt_r9_branch`)

Let `R`, `V` be the coefficient matrices of `r_top` and `v₅` (row `j` = coefficients of the `j`-th entry), so
`r_top v₅ = 0` reads `(R p) · (V p) = 0` (`quad_rel`). Write `d_r = rank R`, `d_v = rank V` (both `≥ 1`).

* `d_v = 2` (branch IIa): a left kernel vector `c` of `V` is the row `0` of a change of basis `G`, so
  `G v₅ = (0, −y', x')` with `x', y'` independent; `r_top v₅ = 0` and the degree-one step give
  `r_top G⁻¹ = (r₄, λx', λy')`; `λ = 0` is `build67`, `λ ≠ 0` is `build85`.
* `d_r = 2` (branch IIb): a left kernel vector of `R` is the column `0` of `G⁻¹`, so `r_top G⁻¹ = (0, x', y')`, and
  `G v₅ = (v₄, μy', −μx')`; `μ = 0` is `build76`, `μ ≠ 0` is `build58`.
* otherwise `d_r, d_v ∈ {1, 3}`: `d_r = 3` forces a constant relation among the entries of `v₅` (`left_ker_of_quad`),
  so `d_v = 1`, `v₅ = (ℓ · p) u`, and then `uᵀ R = 0` (`rank_one_case`), so `d_r ≤ 2`; symmetrically `d_v ≠ 3`.
  Hence `d_r = d_v = 1` (branch IIc), `r_top = (ℓ_r · p) u_rᵀ`, `v₅ = (ℓ_v · p) u_v` with `u_r · u_v = 0`, and `G`
  with row `0` equal to `u_r` gives `build67`.
-/

namespace KDV.R9Alg

open Matrix

variable {K : Type} [Field K]

/-! ### Rank facts for `3 × 3` matrices -/

section Rank

theorem rank_ne_zero {M : Matrix (Fin 3) (Fin 3) K} (hM : M ≠ 0) : M.rank ≠ 0 := by
  intro h
  rw [Matrix.rank_eq_finrank_span_row, Submodule.finrank_eq_zero] at h
  apply hM
  funext i
  exact (Submodule.mem_bot K).mp (h ▸ Submodule.subset_span ⟨i, rfl⟩)

theorem rank_le3 (M : Matrix (Fin 3) (Fin 3) K) : M.rank ≤ 3 := Matrix.rank_le_height M

theorem rank_add_one_le' {M : Matrix (Fin 3) (Fin 3) K} {v : Fin 3 → K} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) :
    M.rank + 1 ≤ 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h
  have h1 : Module.finrank K (K ∙ v) = 1 := finrank_span_singleton hv
  have h2 : (K ∙ v) ≤ LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hMv
  have h3 := Submodule.finrank_mono h2
  rw [Matrix.rank]
  omega

theorem rank_le2_of_left_ker {M : Matrix (Fin 3) (Fin 3) K} {c : Fin 3 → K} (hc : c ≠ 0) (hcM : c ᵥ* M = 0) :
    M.rank ≤ 2 := by
  have := rank_add_one_le' (M := Mᵀ) hc (by rw [Matrix.mulVec_transpose]; exact hcM)
  rw [Matrix.rank_transpose] at this
  omega

theorem isUnit_of_rank3 {M : Matrix (Fin 3) (Fin 3) K} (h : M.rank = 3) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have := rank_add_one_le' hv hMv
  omega

theorem left_ker_of_rank_ne3 {M : Matrix (Fin 3) (Fin 3) K} (h : M.rank ≠ 3) : ∃ c : Fin 3 → K, c ≠ 0 ∧ c ᵥ* M = 0 := by
  have h0 : M.det = 0 := by
    by_contra hne
    exact h (by rw [Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)),
      Fintype.card_fin])
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  exact ⟨c, hc, hcM⟩

/-- A rank-one matrix is `u ℓᵀ`. -/
theorem rank1_decomp {M : Matrix (Fin 3) (Fin 3) K} (h : M.rank = 1) :
    ∃ (u ℓ : Fin 3 → K), u ≠ 0 ∧ ℓ ≠ 0 ∧ ∀ j, M j = u j • ℓ := by
  have hM : M ≠ 0 := by
    rintro rfl
    rw [Matrix.rank_zero] at h
    omega
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, M j₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hM (funext hc)
  have hle : (K ∙ M j₀) ≤ Submodule.span K (Set.range M.row) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨j₀, rfl⟩)
  have hsp : Submodule.span K (Set.range M.row) = K ∙ M j₀ := by
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [finrank_span_singleton hj₀, ← Matrix.rank_eq_finrank_span_row, h]
  have hu : ∀ j, ∃ a : K, a • M j₀ = M j := fun j =>
    Submodule.mem_span_singleton.mp (hsp ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose u hu using hu
  refine ⟨u, M j₀, fun hu0 => hj₀ ?_, hj₀, fun j => (hu j).symm⟩
  rw [← hu j₀, hu0, Pi.zero_apply, zero_smul]

/-- Rank two with row `0` zero: rows `1, 2` are independent. -/
theorem rows_li_of_rank2 {M : Matrix (Fin 3) (Fin 3) K} (h : M.rank = 2) (h0 : M 0 = 0) :
    LinearIndependent K ![M 1, M 2] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  by_contra hne
  have hu : ∀ c : Fin 3 → K, c 0 = 0 → c 1 = s → c 2 = t → c ᵥ* M = 0 := by
    intro c hc0 hc1 hc2
    funext j
    have := congrFun hst j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hc0, hc1, hc2, zero_mul, zero_add,
      Pi.zero_apply]
    simpa using this
  have hMt : ∀ c ∈ Submodule.span K {(Pi.single 0 1 : Fin 3 → K), ![0, s, t]},
      c ∈ LinearMap.ker Mᵀ.mulVecLin := by
    intro c hc
    refine Submodule.span_le.mpr ?_ hc
    rintro w (rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      funext j
      have := congrFun h0 j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.single_apply]
      simpa using this
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      exact hu _ rfl rfl rfl
  have hli : LinearIndependent K ![(Pi.single 0 1 : Fin 3 → K), ![0, s, t]] := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    have e0 := congrFun hab 0
    have e1 := congrFun hab 1
    have e2 := congrFun hab 2
    simp at e0 e1 e2
    refine ⟨e0, ?_⟩
    by_contra hb
    exact hne ⟨e1.resolve_left hb, e2.resolve_left hb⟩
  have h2 : Module.finrank K (Submodule.span K {(Pi.single 0 1 : Fin 3 → K), ![0, s, t]}) = 2 := by
    have := finrank_span_eq_card hli
    rw [Fintype.card_fin, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union] at this
    exact this
  have hle : Submodule.span K {(Pi.single 0 1 : Fin 3 → K), ![0, s, t]} ≤ LinearMap.ker Mᵀ.mulVecLin := hMt
  have h3 := Submodule.finrank_mono hle
  have h4 : Mᵀ.rank + Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = 3 := by
    have := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at this
    exact this
  have h5 : Mᵀ.rank = 2 := by rw [Matrix.rank_transpose, h]
  have hk : Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = 1 := by
    rw [h5] at h4
    omega
  rw [hk, h2] at h3
  omega

/-- A change of basis with prescribed row `0`. -/
theorem exists_G_row0 {c : Fin 3 → K} (hc : c ≠ 0) :
    ∃ G Gi : Matrix (Fin 3) (Fin 3) K, G * Gi = 1 ∧ Gi * G = 1 ∧ G 0 = c := by
  have key : ∃ G : Matrix (Fin 3) (Fin 3) K, IsUnit G.det ∧ G 0 = c := by
    by_cases h0 : c 0 ≠ 0
    · refine ⟨!![c 0, c 1, c 2; 0, 1, 0; 0, 0, 1], ?_, ?_⟩
      · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
        simpa using h0
      · funext j
        fin_cases j <;> rfl
    · push Not at h0
      by_cases h1 : c 1 ≠ 0
      · refine ⟨!![c 0, c 1, c 2; 1, 0, 0; 0, 0, 1], ?_, ?_⟩
        · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
          simpa using h1
        · funext j
          fin_cases j <;> rfl
      · push Not at h1
        have h2 : c 2 ≠ 0 := by
          intro h2
          apply hc
          funext j
          fin_cases j
          · exact h0
          · exact h1
          · exact h2
        refine ⟨!![c 0, c 1, c 2; 1, 0, 0; 0, 1, 0], ?_, ?_⟩
        · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
          simpa using h2
        · funext j
          fin_cases j <;> rfl
  obtain ⟨G, hG, hG0⟩ := key
  exact ⟨G, G⁻¹, Matrix.mul_nonsing_inv _ hG, Matrix.nonsing_inv_mul _ hG, hG0⟩

/-- A change of basis whose inverse has prescribed column `0`. -/
theorem exists_Gi_col0 {c : Fin 3 → K} (hc : c ≠ 0) :
    ∃ G Gi : Matrix (Fin 3) (Fin 3) K, G * Gi = 1 ∧ Gi * G = 1 ∧ ∀ j, Gi j 0 = c j := by
  obtain ⟨H, Hi, hH, hHi, hH0⟩ := exists_G_row0 hc
  refine ⟨Hiᵀ, Hᵀ, ?_, ?_, fun j => by rw [Matrix.transpose_apply, hH0]⟩
  · rw [← Matrix.transpose_mul, hH, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, hHi, Matrix.transpose_one]

end Rank

/-! ### The coefficient matrices of `r_top` and `v₅` -/

section Coeff

variable (d : R9.R9Data K)

/-- Row `j`: the coefficients of the entry `j` of `r_top`. -/
def Rm : Matrix (Fin 3) (Fin 3) K := Matrix.of fun j v => d.rt v 0 j

/-- Row `j`: the coefficients of the entry `j` of `v₅`. -/
def Vm : Matrix (Fin 3) (Fin 3) K := Matrix.of fun j v => d.v5 v j 0

theorem cf_rtc (Gi : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) : cf (fun v => d.rt v * Gi) 0 j = (Giᵀ * Rm d) j := by
  funext v
  simp only [cf, Matrix.mul_apply, Matrix.transpose_apply, Rm, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cf_v5c (G : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) : cf (fun v => G * d.v5 v) j 0 = (G * Vm d) j := by
  funext v
  simp only [cf, Matrix.mul_apply, Vm, Matrix.of_apply]

theorem Rm_ne (hrel : d.Rel) : Rm d ≠ 0 := by
  intro h
  apply hrel.rt_ne
  funext v
  ext i j
  fin_cases i
  have := congrFun (congrFun h j) v
  simpa [Rm] using this

theorem Vm_ne (hrel : d.Rel) : Vm d ≠ 0 := by
  intro h
  apply hrel.v5_ne
  funext v
  ext i j
  fin_cases j
  have := congrFun (congrFun h i) v
  simpa [Vm] using this

/-- `r_top v₅ = 0` after any change of basis, in coefficients. -/
theorem rel_conj (hrel : d.Rel) (G Gi : Matrix (Fin 3) (Fin 3) K) (hGi : Gi * G = 1) (t x y : K) :
    L3 ((Giᵀ * Rm d) 0) t x y * L3 ((G * Vm d) 0) t x y + L3 ((Giᵀ * Rm d) 1) t x y * L3 ((G * Vm d) 1) t x y +
      L3 ((Giᵀ * Rm d) 2) t x y * L3 ((G * Vm d) 2) t x y = 0 := by
  have h : Syz.SEP.lin3 (fun v => d.rt v * Gi) t x y * Syz.SEP.lin3 (fun v => G * d.v5 v) t x y = 0 := by
    rw [← lin3_mul_right, ← lin3_mul_left, Matrix.mul_assoc, ← Matrix.mul_assoc Gi, hGi, Matrix.one_mul]
    exact hrel.rel_rv t x y
  have h00 := congrFun (congrFun h 0) 0
  rw [mul_apply3, lin3_apply, lin3_apply, lin3_apply, lin3_apply, lin3_apply, lin3_apply, cf_rtc, cf_rtc, cf_rtc,
    cf_v5c, cf_v5c, cf_v5c] at h00
  exact h00

/-- `r_top v₅ = 0` as `(R p) · (V p) = 0`. -/
theorem quad_rel (hrel : d.Rel) (p : Fin 3 → K) : (Rm d *ᵥ p) ⬝ᵥ (Vm d *ᵥ p) = 0 := by
  have h := rel_conj d hrel 1 1 (Matrix.one_mul 1) (p 0) (p 1) (p 2)
  simp only [Matrix.transpose_one, Matrix.one_mul, L3_at] at h
  simp only [dotProduct, Fin.sum_univ_three]
  have e : ∀ (M : Matrix (Fin 3) (Fin 3) K) (j : Fin 3), (M *ᵥ p) j = M j ⬝ᵥ p := fun M j => rfl
  rw [e, e, e, e, e, e]
  exact h

end Coeff

/-! ### The branches -/

theorem cover67_of [Infinite K] (d : R9.R9Data K) (hrel : d.Rel) (G Gi : Matrix (Fin 3) (Fin 3) K)
    (hG : G * Gi = 1) (hGi : Gi * G = 1) (hr1 : (Giᵀ * Rm d) 1 = 0) (hr2 : (Giᵀ * Rm d) 2 = 0)
    (hv0 : (G * Vm d) 0 = 0) : R9.BranchCert d := by
  obtain ⟨a, ha⟩ := build67 d hrel G Gi hGi (by rw [cf_rtc, hr1]) (by rw [cf_rtc, hr2])
  exact R9.BranchCert.cover67Lin G Gi a hG hGi
    (fun t x y => by rw [lin3_mul_left, lin3_apply, cf_v5c, hv0, L3_zero]) ha

/-- **Branch IIa** (`d_v = 2`). -/
theorem branchA [Infinite K] (d : R9.R9Data K) (hrel : d.Rel) (hv : (Vm d).rank = 2) : R9.BranchCert d := by
  obtain ⟨c, hc, hcV⟩ := left_ker_of_rank_ne3 (M := Vm d) (by omega)
  obtain ⟨G, Gi, hG, hGi, hG0⟩ := exists_G_row0 hc
  have hN0 : (G * Vm d) 0 = 0 := by
    funext v
    rw [← congrFun hcV v, ← hG0]
    rfl
  have hNr : (G * Vm d).rank = 2 := by
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse hG), hv]
  have hli := rows_li_of_rank2 hNr hN0
  set x' := (G * Vm d) 2 with hx'
  set y' := -(G * Vm d) 1 with hy'
  have hli' : LinearIndependent K ![x', y'] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have := LinearIndependent.pair_iff.mp hli (-t) s (by rw [hy'] at hst; rw [← hst]; module)
    exact ⟨this.2, neg_eq_zero.mp this.1⟩
  have hrel' := rel_conj d hrel G Gi hGi
  obtain ⟨lam, h1, h2⟩ := ufd3 x' y' ((Giᵀ * Rm d) 1) ((Giᵀ * Rm d) 2) hli' fun t x y => by
    have := hrel' t x y
    rw [hN0, L3_zero, mul_zero, zero_add, show (G * Vm d) 1 = -y' by rw [hy', neg_neg], L3_neg] at this
    linear_combination this
  by_cases hlam : lam = 0
  · subst hlam
    exact cover67_of d hrel G Gi hG hGi (by rw [h1, zero_smul]) (by rw [h2, zero_smul]) hN0
  · obtain ⟨b, c', hb⟩ := build85 d hrel G Gi hGi x' y' hli' (by rw [cf_v5c, hN0])
      (by rw [cf_v5c, hy', neg_neg]) (by rw [cf_v5c]) lam hlam (by rw [cf_rtc, h1]) (by rw [cf_rtc, h2])
    exact R9.BranchCert.cover85 G Gi b c' hG hGi hb

/-- **Branch IIb** (`d_r = 2`). -/
theorem branchB [Infinite K] (d : R9.R9Data K) (hrel : d.Rel) (hr : (Rm d).rank = 2) : R9.BranchCert d := by
  obtain ⟨c, hc, hcR⟩ := left_ker_of_rank_ne3 (M := Rm d) (by omega)
  obtain ⟨G, Gi, hG, hGi, hGi0⟩ := exists_Gi_col0 hc
  have hN0 : (Giᵀ * Rm d) 0 = 0 := by
    funext v
    rw [← congrFun hcR v]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hGi0, Matrix.vecMul, dotProduct]
  have hdet : IsUnit Giᵀ.det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_det_of_right_inverse hGi
  have hNr : (Giᵀ * Rm d).rank = 2 := by
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet, hr]
  have hli := rows_li_of_rank2 hNr hN0
  have hrel' := rel_conj d hrel G Gi hGi
  obtain ⟨mu, h1, h2⟩ := ufd3 ((Giᵀ * Rm d) 1) ((Giᵀ * Rm d) 2) (-(G * Vm d) 2) ((G * Vm d) 1) hli
    fun t x y => by
      have := hrel' t x y
      rw [hN0, L3_zero, zero_mul, zero_add] at this
      rw [L3_neg]
      linear_combination this
  by_cases hmu : mu = 0
  · subst hmu
    have hv1 : (G * Vm d) 1 = 0 := by rw [h2, zero_smul]
    have hv2 : (G * Vm d) 2 = 0 := by rw [← neg_neg ((G * Vm d) 2), h1, zero_smul, neg_zero]
    obtain ⟨b₀, hb⟩ := build76 d hrel G Gi hGi (by rw [cf_v5c, hv1]) (by rw [cf_v5c, hv2])
    exact R9.BranchCert.cover76 G Gi b₀ hG hGi
      (fun t x y => by rw [lin3_mul_right, lin3_apply, cf_rtc, hN0, L3_zero]) hb
  · obtain ⟨a, c', ha⟩ := build58 d hrel G Gi hGi _ _ hli (by rw [cf_rtc, hN0]) (by rw [cf_rtc]) (by rw [cf_rtc])
      mu hmu (by rw [cf_v5c, h2]) (by rw [cf_v5c, ← h1, neg_neg])
    exact R9.BranchCert.cover58 G Gi a c' hG hGi ha

/-- `V p = (ℓ · p) u` for `V = u ℓᵀ`. -/
theorem mulVec_rank1 (M : Matrix (Fin 3) (Fin 3) K) (u ℓ : Fin 3 → K) (h : ∀ j, M j = u j • ℓ) (p : Fin 3 → K) :
    M *ᵥ p = (ℓ ⬝ᵥ p) • u := by
  funext j
  show M j ⬝ᵥ p = _
  rw [h j, smul_dotProduct, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- `d_r = 3` is impossible when `d_v ≠ 2`. -/
theorem not_rank3 (R V : Matrix (Fin 3) (Fin 3) K) (hV : V ≠ 0) (hv2 : V.rank ≠ 2)
    (hq : ∀ p, (R *ᵥ p) ⬝ᵥ (V *ᵥ p) = 0) : R.rank ≠ 3 := by
  intro h3
  obtain ⟨c, hc, hcV⟩ := left_ker_of_quad R V (isUnit_of_rank3 h3) hq
  have hV1 : V.rank = 1 := by
    have := rank_le2_of_left_ker hc hcV
    have := rank_ne_zero hV
    omega
  obtain ⟨u, ℓ, hu, hℓ, hV⟩ := rank1_decomp hV1
  have huR := rank_one_case ℓ u R hℓ fun p => by rw [← mulVec_rank1 V u ℓ hV]; exact hq p
  have := rank_le2_of_left_ker hu huR
  omega

/-- **Branch IIc** (`d_r = d_v = 1`). -/
theorem branchC [Infinite K] (d : R9.R9Data K) (hrel : d.Rel) (hv2 : (Vm d).rank ≠ 2)
    (hr2 : (Rm d).rank ≠ 2) : R9.BranchCert d := by
  have hq := quad_rel d hrel
  have hR3 := not_rank3 (Rm d) (Vm d) (Vm_ne d hrel) hv2 hq
  have hV3 := not_rank3 (Vm d) (Rm d) (Rm_ne d hrel) hr2 fun p => by rw [dotProduct_comm]; exact hq p
  have hR1 : (Rm d).rank = 1 := by
    have := rank_le3 (Rm d)
    have := rank_ne_zero (Rm_ne d hrel)
    omega
  have hV1 : (Vm d).rank = 1 := by
    have := rank_le3 (Vm d)
    have := rank_ne_zero (Vm_ne d hrel)
    omega
  obtain ⟨ur, ℓr, hur, hℓr, hRm⟩ := rank1_decomp hR1
  obtain ⟨uv, ℓv, -, hℓv, hVm⟩ := rank1_decomp hV1
  have huu : ur ⬝ᵥ uv = 0 := by
    have h := lin_mul_eq_zero ℓr ((ur ⬝ᵥ uv) • ℓv) fun p => by
      have := hq p
      rw [mulVec_rank1 _ _ _ hRm, mulVec_rank1 _ _ _ hVm, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul] at this
      rw [smul_dotProduct, smul_eq_mul]
      linear_combination this
    rcases h with h | h
    · exact absurd h hℓr
    · rcases smul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hℓv
  obtain ⟨G, Gi, hG, hGi, hG0⟩ := exists_G_row0 hur
  have hrow : ∀ j, (Giᵀ * Rm d) j = (ur ᵥ* Gi) j • ℓr := by
    intro j
    funext v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hRm, Pi.smul_apply, smul_eq_mul, Matrix.vecMul,
      dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hu0 : ur ᵥ* Gi = Pi.single 0 1 := by
    rw [← hG0]
    funext j
    have := congrFun (congrFun hG 0) j
    rw [Matrix.one_apply] at this
    simp only [Matrix.vecMul, dotProduct]
    rw [← Matrix.mul_apply, this, Pi.single_apply]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hv0 : (G * Vm d) 0 = 0 := by
    funext v
    simp only [Matrix.mul_apply, hVm, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [hG0]
    have : ∑ i, ur i * (uv i * ℓv v) = (ur ⬝ᵥ uv) * ℓv v := by
      simp only [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, huu, zero_mul]
  obtain ⟨a, ha⟩ := build67 d hrel G Gi hGi (by rw [cf_rtc, hrow, hu0]; simp) (by rw [cf_rtc, hrow, hu0]; simp)
  exact R9.BranchCert.cover67Rank1 G Gi a hG hGi
    (fun t x y => by rw [lin3_mul_left, lin3_apply, cf_v5c, hv0, L3_zero]) ha

/-- **The case analysis** (`stmt_r9_branch`). -/
theorem r9_branch : R9.stmt_r9_branch := by
  intro K _ _ d hrel
  by_cases hv : (Vm d).rank = 2
  · exact branchA d hrel hv
  · by_cases hr : (Rm d).rank = 2
    · exact branchB d hrel hr
    · exact branchC d hrel hv hr

end KDV.R9Alg
