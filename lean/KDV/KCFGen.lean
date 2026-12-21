import KDV.SpecK
import MLNC.PrReduce
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Polynomial.Roots

/-!
# The generic step of the Kronecker reduction (`stmt_kcf_gen`)

Over an infinite field `K`, a pencil `x M₁ + y M₂` (`m × s`) without nonzero polynomial kernel vectors (`toep d M₁ M₂`
injective for every `d`) has full column rank `s` at some point `(1, t)`.

Put `M(X) = M₁ + X M₂` over `K[X]` (`pencil`).
* If `rank M(X) = s` over `K(X)`, an `s × s` minor of `M(X)` is a nonzero polynomial (`MLNC.PrUb.exists_unit_minor'`),
  nonzero at some `t ∈ K` (`Polynomial.zero_of_eval_zero`), so `rank(M₁ + t M₂) = s`.
* Otherwise `M(X)` has a nonzero kernel vector over `K(X)`; clearing denominators (`exists_poly_kernel`) gives a
  nonzero `p ∈ K[X]^s` with `M(X) p = 0`, and the coefficient vectors of `p` form a nonzero kernel vector of
  `toep d M₁ M₂`, `d = max deg pᵢ`: the coefficient of `X^i` in `(M₁ + X M₂) p` is the `i`-th block row of
  `toep d M₁ M₂` applied to the coefficients (`coeff_pencil_mulVec`, `toep_mulVec_apply`, `inner_sum`).
-/

namespace KDV.KCFGen

open MLNC Matrix Module Polynomial

variable {K : Type} [Field K]

/-- The pencil `M₁ + X M₂` over `K[X]`. -/
noncomputable def pencil {m s : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) : Matrix (Fin m) (Fin s) K[X] :=
  Matrix.of fun a b => C (M₁ a b) + X * C (M₂ a b)

theorem eval_pencil {m s : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (t : K) :
    (pencil M₁ M₂).map (Polynomial.evalRingHom t) = (1 : K) • M₁ + t • M₂ := by
  ext a b
  simp [pencil]
  ring

/-- The coefficients of `(M₁ + X M₂) p`. -/
theorem coeff_pencil_mulVec {m s : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (p : Fin s → K[X]) (a : Fin m)
    (i : ℕ) : ((pencil M₁ M₂ *ᵥ p) a).coeff i =
      ∑ b, (M₁ a b * (p b).coeff i + (if i = 0 then 0 else M₂ a b * (p b).coeff (i - 1))) := by
  simp only [Matrix.mulVec, dotProduct, pencil, Matrix.of_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc]
  rcases i with _ | i
  · simp
  · rw [coeff_X_mul, coeff_C_mul]
    simp

/-- The entries of `toep d M₁ M₂ *ᵥ w`. -/
theorem toep_mulVec_apply {m s d : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin s) K) (w : Fin (d + 1) × Fin s → K)
    (i : Fin (d + 2)) (a : Fin m) :
    (toep d M₁ M₂ *ᵥ w) (i, a) = ∑ b, ∑ j : Fin (d + 1),
      (if i.val = j.val then M₁ a b else if i.val = j.val + 1 then M₂ a b else 0) * w (j, b) := by
  simp only [Matrix.mulVec, dotProduct, toep, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- One block row of `toep` against coefficients. -/
theorem inner_sum (d i : ℕ) (hi : i ≤ d + 1) (A B : K) (c : ℕ → K) (hc : c (d + 1) = 0) :
    ∑ j : Fin (d + 1), (if i = j.val then A else if i = j.val + 1 then B else 0) * c j.val =
      A * c i + (if i = 0 then 0 else B * c (i - 1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (if i = j then A else if i = j + 1 then B else 0) * c j) (d + 1)]
  have hsplit : ∀ j, (if i = j then A else if i = j + 1 then B else 0) * c j =
      (if i = j then A * c j else 0) + (if i = j + 1 then B * c j else 0) := by
    intro j
    split_ifs <;> first | (exfalso; omega) | ring1
  rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  congr 1
  · split_ifs with h
    · rfl
    · have h' : i = d + 1 := by
        rw [Finset.mem_range] at h
        omega
      rw [h', hc, mul_zero]
  · rcases i with _ | i
    · simp
    · have e : ∀ j, (if i + 1 = j + 1 then B * c j else 0) = (if i = j then B * c j else 0) := fun j => by
        simp
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_ite_eq]
      have hmem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      simp [hmem]

/-- **Clearing denominators**: if `M(X)` has rank `< s` over `K(X)`, it has a nonzero polynomial kernel vector. -/
theorem exists_poly_kernel {m s : ℕ} (MP : Matrix (Fin m) (Fin s) K[X])
    (h : (MP.map (algebraMap K[X] (FractionRing K[X]))).rank < s) :
    ∃ p : Fin s → K[X], p ≠ 0 ∧ MP *ᵥ p = 0 := by
  classical
  have hker : LinearMap.ker (MP.map (algebraMap K[X] (FractionRing K[X]))).mulVecLin ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (MP.map (algebraMap K[X] (FractionRing K[X]))).mulVecLin
    rw [hbot, finrank_bot, Module.finrank_fin_fun] at h1
    have e : (MP.map (algebraMap K[X] (FractionRing K[X]))).rank = finrank (FractionRing K[X])
        (LinearMap.range (MP.map (algebraMap K[X] (FractionRing K[X]))).mulVecLin) := rfl
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hMv : MP.map (algebraMap K[X] (FractionRing K[X])) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  obtain ⟨⟨b, hb⟩, ba_eq⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K[X]) (Finset.univ.image v)
  choose f hf using ba_eq
  refine ⟨fun i => f (v i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩),
    mt (fun h0 => funext fun i => ?_) hv0, ?_⟩
  · have := congrArg (algebraMap K[X] (FractionRing K[X])) (congrFun h0 i)
    rw [hf, Subtype.coe_mk, Pi.zero_apply, map_zero, Algebra.smul_def, mul_eq_zero,
      IsFractionRing.to_map_eq_zero_iff] at this
    exact this.resolve_left (nonZeroDivisors.ne_zero hb)
  · funext i
    apply IsFractionRing.injective K[X] (FractionRing K[X])
    calc algebraMap K[X] (FractionRing K[X]) ((MP *ᵥ (fun i => f (v i) _)) i) =
          (MP.map (algebraMap K[X] (FractionRing K[X])) *ᵥ algebraMap K[X] (FractionRing K[X]) b • v) i := by
          simp_rw [RingHom.map_mulVec, Matrix.mulVec, dotProduct, Function.comp_apply, hf,
            Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
      _ = 0 := by rw [Matrix.mulVec_smul, hMv, Pi.smul_apply, Pi.zero_apply, smul_zero]
      _ = algebraMap K[X] (FractionRing K[X]) 0 := (map_zero _).symm

/-- **The generic step**: over an infinite field, a pencil without nonzero polynomial kernel vectors has full
column rank at some point. -/
theorem kcf_gen : stmt_kcf_gen := by
  intro K _ _ m s M₁ M₂ hker
  classical
  by_cases hr : s ≤ ((pencil M₁ M₂).map (algebraMap K[X] (FractionRing K[X]))).rank
  · -- `M(X)` has rank `s` over `K(X)`
    have hrs : ((pencil M₁ M₂).map (algebraMap K[X] (FractionRing K[X]))).rank = s := by
      refine le_antisymm ?_ hr
      have := ((pencil M₁ M₂).map (algebraMap K[X] (FractionRing K[X]))).rank_le_card_width
      simpa using this
    obtain ⟨f, g, -, hg, hu⟩ := PrUb.exists_unit_minor' _ hrs
    have hD : ((pencil M₁ M₂).submatrix f g).det ≠ 0 := by
      intro h0
      have h1 : (((pencil M₁ M₂).map (algebraMap K[X] (FractionRing K[X]))).submatrix f g).det =
          algebraMap K[X] (FractionRing K[X]) ((pencil M₁ M₂).submatrix f g).det :=
        (RingHom.map_det (algebraMap K[X] (FractionRing K[X])) ((pencil M₁ M₂).submatrix f g)).symm
      rw [h0, map_zero] at h1
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero h1
    obtain ⟨t, ht⟩ : ∃ t : K, ((pencil M₁ M₂).submatrix f g).det.eval t ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hD (Polynomial.zero_of_eval_zero _ hcon)
    refine ⟨1, t, le_antisymm ?_ ?_⟩
    · have := ((1 : K) • M₁ + t • M₂).rank_le_card_width
      simpa using this
    · have hsub : ((1 : K) • M₁ + t • M₂).submatrix f g =
          (Polynomial.evalRingHom t).mapMatrix ((pencil M₁ M₂).submatrix f g) :=
        calc ((1 : K) • M₁ + t • M₂).submatrix f g =
            ((pencil M₁ M₂).map (Polynomial.evalRingHom t)).submatrix f g := by rw [eval_pencil]
          _ = (Polynomial.evalRingHom t).mapMatrix ((pencil M₁ M₂).submatrix f g) := rfl
      have hdet : (((1 : K) • M₁ + t • M₂).submatrix f g).det ≠ 0 := by
        rw [hsub, ← RingHom.map_det]
        exact ht
      have hunit : IsUnit (((1 : K) • M₁ + t • M₂).submatrix f g) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
      have h1 := Matrix.rank_of_isUnit _ hunit
      have h2 := Matrix.rank_submatrix_le ((1 : K) • M₁ + t • M₂) f g
      rw [Fintype.card_fin] at h1
      omega
  · -- a polynomial kernel vector contradicts the hypothesis
    exfalso
    push Not at hr
    obtain ⟨p, hp0, hp⟩ := exists_poly_kernel (pencil M₁ M₂) hr
    let d := Finset.univ.sup fun b => (p b).natDegree
    let w : Fin (d + 1) × Fin s → K := fun q => (p q.2).coeff q.1.val
    have hc : ∀ b, (p b).coeff (d + 1) = 0 := fun b =>
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Finset.le_sup (f := fun b => (p b).natDegree) (Finset.mem_univ b)) (Nat.lt_succ_self d))
    have hw : toep d M₁ M₂ *ᵥ w = 0 := by
      funext ⟨i, a⟩
      rw [toep_mulVec_apply, Pi.zero_apply]
      have hcoef := coeff_pencil_mulVec M₁ M₂ p a i.val
      rw [hp, Pi.zero_apply, coeff_zero] at hcoef
      calc ∑ b, ∑ j : Fin (d + 1),
            (if i.val = j.val then M₁ a b else if i.val = j.val + 1 then M₂ a b else 0) * w (j, b) =
          ∑ b, (M₁ a b * (p b).coeff i.val + (if i.val = 0 then 0 else M₂ a b * (p b).coeff (i.val - 1))) :=
            Finset.sum_congr rfl fun b _ =>
              inner_sum d i.val (by have := i.isLt; omega) (M₁ a b) (M₂ a b) (fun j => (p b).coeff j) (hc b)
        _ = 0 := hcoef.symm
    obtain ⟨b, hb⟩ : ∃ b, p b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hp0 (funext hcon)
    have hw0 : w ≠ 0 := by
      intro h
      have := congrFun h (⟨(p b).natDegree, Nat.lt_succ_of_le
        (Finset.le_sup (f := fun b => (p b).natDegree) (Finset.mem_univ b))⟩, b)
      exact (Polynomial.leadingCoeff_ne_zero.mpr hb) this
    exact hw0 (hker d w hw)

end KDV.KCFGen
