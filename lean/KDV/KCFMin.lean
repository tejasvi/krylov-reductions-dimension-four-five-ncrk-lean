import KDV.KCFToep

/-!
# Kernel vectors of minimal degree

Let `v = (v₀, …, v_ε)` be a nonzero kernel vector of `toep ε M₁ M₂` of minimal degree `ε`:
`M₁ v₀ = 0`, `M₂ v_j + M₁ v_{j+1} = 0`, `M₂ v_ε = 0`, and `toep d M₁ M₂` has zero kernel for `d < ε`. Then
`v_ε ≠ 0` (`KCFToep.cf_deg_ne_zero`) and:

* `indep_M₂`: `M₂ v₀, …, M₂ v_{ε−1}` are linearly independent. If `∑_k α_k M₂ v_k = 0`, the sequence
  `z_j = ∑_k α_k v_{k+j+1}` (`j < ε`) is a kernel vector of degree `ε − 1`: `M₁ z₀ = −∑_k α_k M₂ v_k = 0` and
  `M₂ z_j + M₁ z_{j+1} = ∑_k α_k (M₂ v_{k+j+1} + M₁ v_{k+j+2}) = 0`. By minimality `z = 0`, and
  `z_{ε−1−i} = α_i v_ε + ∑_{k<i} α_k v_{k+ε−i}` gives `α_i = 0` by induction on `i`;
* `indep_coef`: `v₀, …, v_ε` are linearly independent: applying `M₂` to `∑_j β_j v_j = 0` and using
  `M₂ v_ε = 0` gives `β_j = 0` for `j < ε`, and then `β_ε v_ε = 0`.
-/

namespace KDV.KCFMin

open Matrix Module KDV.KCFToep

variable {K : Type} [Field K] {m s : ℕ}

/-- The images `M₂ v₀, …, M₂ v_{ε−1}` of the coefficients of a kernel vector of minimal degree are linearly
independent. -/
theorem indep_M₂ {ε : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (ε + 1) × Fin s → K)
    (hv : toep ε M₁ M₂ *ᵥ v = 0) (hne : v ≠ 0)
    (hmin : ∀ d < ε, ∀ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 → w = 0) :
    LinearIndependent K (fun j : Fin ε => M₂ *ᵥ fun b => v (j.castSucc, b)) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hlast := cf_deg_ne_zero M₁ M₂ v hv hne hmin
  obtain ⟨-, hs⟩ := (toep_mulVec_eq_zero_iff_cf M₁ M₂ v).mp hv
  rcases ε with _ | e
  · exact fun i => i.elim0
  have hα' : ∑ k : Fin (e + 1), α k • (M₂ *ᵥ cf v k) = 0 :=
    (Finset.sum_congr rfl fun k _ => by rw [cf_castSucc]).trans hα
  -- the sequence `z_j = ∑_k α_k v_{k+j+1}`
  let f : ℕ → Fin s → K := fun j => ∑ k : Fin (e + 1), α k • cf v ((k : ℕ) + j + 1)
  have hf : ∀ j, e + 1 ≤ j → f j = 0 := fun j hj =>
    Finset.sum_eq_zero fun k _ => by rw [cf_ge v (j := (k : ℕ) + j + 1) (by omega), smul_zero]
  have hcz : ∀ j, cf (fun p : Fin (e + 1) × Fin s => f p.1 p.2) j = f j := cf_ofSeq f hf
  have hz : toep e M₁ M₂ *ᵥ (fun p : Fin (e + 1) × Fin s => f p.1 p.2) = 0 := by
    rw [toep_mulVec_eq_zero_iff_cf]
    simp only [hcz]
    refine ⟨?_, fun j => ?_⟩
    · have e1 : ∀ k : Fin (e + 1), α k • (M₁ *ᵥ cf v ((k : ℕ) + 0 + 1)) = -(α k • (M₂ *ᵥ cf v k)) :=
        fun k => by rw [add_zero, eq_neg_of_add_eq_zero_right (hs k), smul_neg]
      show M₁ *ᵥ (∑ k : Fin (e + 1), α k • cf v ((k : ℕ) + 0 + 1)) = 0
      rw [Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, e1, Finset.sum_neg_distrib, hα', neg_zero]
    · show M₂ *ᵥ (∑ k : Fin (e + 1), α k • cf v ((k : ℕ) + j + 1)) +
          M₁ *ᵥ (∑ k : Fin (e + 1), α k • cf v ((k : ℕ) + (j + 1) + 1)) = 0
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add,
        show (k : ℕ) + (j + 1) + 1 = (k : ℕ) + j + 1 + 1 by omega, hs, smul_zero]
  have hz0 := hmin e (Nat.lt_succ_self e) _ hz
  have hf0 : ∀ j, f j = 0 := fun j => by
    have h := congrArg (fun z : Fin (e + 1) × Fin s → K => cf z j) hz0
    simp only [hcz, cf_zero] at h
    exact h
  -- downward induction: `z_{e−i} = α_i v_{e+1}`
  have key : ∀ i : ℕ, ∀ hi : i < e + 1, α ⟨i, hi⟩ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have h1 := hf0 (e - i)
      have h2 : f (e - i) = α ⟨i, hi⟩ • cf v (e + 1) := by
        show ∑ k : Fin (e + 1), α k • cf v ((k : ℕ) + (e - i) + 1) = _
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · show α ⟨i, hi⟩ • cf v (i + (e - i) + 1) = α ⟨i, hi⟩ • cf v (e + 1)
          rw [show i + (e - i) + 1 = e + 1 by omega]
        · intro k _ hk
          show α k • cf v ((k : ℕ) + (e - i) + 1) = 0
          have hk' : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hk' with hlt | hgt
          · have h3 := ih k hlt k.isLt
            simp only [Fin.eta] at h3
            rw [h3, zero_smul]
          · rw [cf_ge v (j := (k : ℕ) + (e - i) + 1) (by omega), smul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h2] at h1
      exact (smul_eq_zero.mp h1).resolve_right hlast
  intro i
  exact key i i.isLt

/-- The coefficients `v₀, …, v_ε` of a kernel vector of minimal degree are linearly independent. -/
theorem indep_coef {ε : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (v : Fin (ε + 1) × Fin s → K)
    (hv : toep ε M₁ M₂ *ᵥ v = 0) (hne : v ≠ 0)
    (hmin : ∀ d < ε, ∀ w : Fin (d + 1) × Fin s → K, toep d M₁ M₂ *ᵥ w = 0 → w = 0) :
    LinearIndependent K (fun j : Fin (ε + 1) => fun b => v (j, b)) := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ
  have hA := Fintype.linearIndependent_iff.mp (indep_M₂ M₁ M₂ v hv hne hmin)
  obtain ⟨-, hs⟩ := (toep_mulVec_eq_zero_iff_cf M₁ M₂ v).mp hv
  have el : cf v ε = fun b => v (Fin.last ε, b) := by
    have e := cf_fin v (Fin.last ε)
    rw [Fin.val_last] at e
    exact e
  have hl : (M₂ *ᵥ fun b => v (Fin.last ε, b)) = 0 := by
    have h := hs ε
    rw [cf_ge v (j := ε + 1) le_rfl, Matrix.mulVec_zero, add_zero, el] at h
    exact h
  have h2 : ∑ j : Fin (ε + 1), β j • (M₂ *ᵥ fun b => v (j, b)) = 0 := by
    have h := congrArg (fun x => M₂ *ᵥ x) hβ
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] at h
    exact h
  rw [Fin.sum_univ_castSucc, hl, smul_zero, add_zero] at h2
  have hcs : ∀ j : Fin ε, β j.castSucc = 0 := hA (fun j => β j.castSucc) h2
  rw [Fin.sum_univ_castSucc] at hβ
  simp only [hcs, zero_smul, Finset.sum_const_zero, zero_add] at hβ
  have hvl : (fun b => v (Fin.last ε, b)) ≠ 0 := by
    intro h
    apply cf_deg_ne_zero M₁ M₂ v hv hne hmin
    rw [el]
    exact h
  have hβl : β (Fin.last ε) = 0 := (smul_eq_zero.mp hβ).resolve_right hvl
  intro j
  exact Fin.lastCases hβl hcs j

/-- **Minimal degree** (`stmt_kcf_min`). -/
theorem kcf_min : stmt_kcf_min := by
  intro K _ m s M₁ M₂ ε v hv hne hmin
  exact ⟨indep_coef M₁ M₂ v hv hne hmin, indep_M₂ M₁ M₂ v hv hne hmin⟩

end KDV.KCFMin
