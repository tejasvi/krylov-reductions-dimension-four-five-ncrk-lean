import KDV.SpecSyz

/-!
# Row vectors killing `ker (x I  y I)` and the kernel step of the proof of Proposition 3.1

* `rowvec : stmt_rowvec`: if `W(x, y) = x W₁ + y W₂` kills every `(y u; −x u)`, then (testing `(x, y) = (1, 0), (0, 1),
  (1, 1)` on unit vectors `u`) `W₁ = (C₂ | 0)` and `W₂ = (0 | C₂)`, i.e. `W = C₂ (x I  y I)`.
* `kernel_of (hA : stmt_claimA) (hB : stmt_claimB) : stmt_kernel`: let `P̂ = x Z₁ + y Z₂`, `W̃ = x W₁ + y W₂` with
  `P̂ Q°(t, x, y) = D(g(t, x, y)) W̃` for all `t, x, y`. Fix `u` and put `v = (y u; −x u)`, so `J v = 0` for
  `J = (x I  y I)`, and `f(x, y) := P̂ (v; 0)`.
  - The `t`-coefficient gives `P̂ (w; 0) = D₀ W̃ w` with `D₀ = D(g e₀)` (`hT`), injective by Claim B.
  - `R° Q° = 0` gives `J (t + P*) = (t + B) J`. For all but finitely many `t` (the roots of two characteristic
    polynomials) both are invertible, `u_t := (t + P*)⁻¹ v` has `J u_t = 0` and `Q° u_t = (v; 0)`, so
    `C(g(t, x, y)) f = C D W̃ u_t = 0`. Being affine in `t`, `C(g(t, x, y)) f(x, y) = 0` for all `t` (`hCf`).
  - Lifting `f` to a homogeneous quadratic vector over `K[t, x, y]` (`kstep_Zpoly`, `kstep_vpoly`), Claim A writes it as
    `D h` with `h` linear, `h(t, x, y) = H (t, x, y)` (`hpoly`).
  - Comparing the `t²` and `t` coefficients of `f = (t D₀ + D₁)(t a + b)` (`kstep_quad_zero`) and using Claim B gives
    `a = b = 0`, so `f = 0` (`hfz`); then `D₀ W̃ v = 0`, so `W̃ v = 0`, and the row-vector lemma concludes.
-/

namespace KDV
namespace Syz

open Matrix Module MLNC

/-! ### Row vectors -/

theorem rowvec : stmt_rowvec := by
  intro K _ k k' W₁ W₂ h
  have h10 : ∀ i j, W₁ i (Sum.inr j) = 0 := by
    intro i j
    have := congrFun (h 1 0 (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] using this
  have h01 : ∀ i j, W₂ i (Sum.inl j) = 0 := by
    intro i j
    have := congrFun (h 0 1 (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] using this
  have h11 : ∀ i j, W₂ i (Sum.inr j) = W₁ i (Sum.inl j) := by
    intro i j
    have := congrFun (h 1 1 (Pi.single j 1)) i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply, h10, h01] at this
    first | linear_combination this | linear_combination -this
  refine ⟨Matrix.of fun i j => W₁ i (Sum.inl j), ?_, ?_⟩
  · ext i (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply, h10]
  · ext i (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply, h01, h11]

/-! ### Helpers -/

section

variable {K : Type} [Field K]

theorem kstep_Qcirc_lin {k : ℕ} (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (t x y : K) :
    Qcirc P₁ P₂ t x y = t • Qcirc P₁ P₂ 1 0 0 + Qcirc P₁ P₂ 0 x y := by
  ext (i | i) (j | j) <;> simp [Qcirc] <;> ring

theorem kstep_Ccirc_aff {k : ℕ} (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (t a b c a' b' c' : K) :
    Ccirc P₁ P₂ (t * a + a') (t * b + b') (t * c + c') = t • Ccirc P₁ P₂ a b c + Ccirc P₁ P₂ a' b' c' := by
  ext (i | i) (j | j) <;> simp [Ccirc] <;> ring

theorem kstep_Dcirc_aff {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t a b c a' b' c' : K) :
    Dcirc B₁ B₂ (t * a + a') (t * b + b') (t * c + c') = t • Dcirc B₁ B₂ a b c + Dcirc B₁ B₂ a' b' c' := by
  ext ((i | i) | i) j <;> simp [Dcirc] <;> ring

theorem kstep_pc_lin (g : Matrix (Fin 3) (Fin 3) K) (t x y : K) (i : Fin 3) :
    pc g t x y i = t * pc g 1 0 0 i + pc g 0 x y i := by
  simp [pc, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem kstep_pc_eta (g : Matrix (Fin 3) (Fin 3) K) (p : Fin 3 → K) : pc g (p 0) (p 1) (p 2) = g *ᵥ p := by
  unfold pc
  congr 1
  ext i
  fin_cases i <;> rfl

theorem kstep_mulVec3 {m : Type} (H : Matrix m (Fin 3) K) (t x y : K) :
    H *ᵥ ![t, x, y] = t • (H *ᵥ ![1, 0, 0]) + H *ᵥ ![0, x, y] := by
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  congr 1
  ext i
  fin_cases i <;> simp

/-- If `J M = B J` with `M`, `B` invertible, then `M` maps `ker J` onto `ker J`. -/
theorem kstep_key_inv {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (J : Matrix m n K)
    (M : Matrix n n K) (Bt : Matrix m m K) (hJM : J * M = Bt * J) (hM : IsUnit M.det) (hB : IsUnit Bt.det)
    (v : n → K) (hv : J *ᵥ v = 0) : ∃ u, M *ᵥ u = v ∧ J *ᵥ u = 0 := by
  refine ⟨M⁻¹ *ᵥ v, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  · have h : J * M⁻¹ = Bt⁻¹ * J := by
      calc J * M⁻¹ = Bt⁻¹ * Bt * J * M⁻¹ := by rw [Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
        _ = Bt⁻¹ * (J * M) * M⁻¹ := by rw [hJM, Matrix.mul_assoc Bt⁻¹ Bt J]
        _ = Bt⁻¹ * J := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- `det(t + A) = 0` for only finitely many `t`. -/
theorem kstep_finite_bad {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    {t : K | (t • (1 : Matrix n n K) + A).det = 0}.Finite := by
  refine (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero).subset ?_
  intro t ht
  show (Matrix.charpoly (-A)).eval t = 0
  rw [Matrix.eval_charpoly, sub_neg_eq_add, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  exact ht

theorem kstep_affine_zero {ι : Type} (α β : ι → K) {t₁ t₂ : K} (h : t₁ ≠ t₂) (h₁ : t₁ • α + β = 0)
    (h₂ : t₂ • α + β = 0) : α = 0 ∧ β = 0 := by
  have h3 : (t₁ - t₂) • α = 0 := by
    rw [sub_smul, ← add_sub_add_right_eq_sub (t₁ • α) (t₂ • α) β, h₁, h₂, sub_zero]
  have hα : α = 0 := (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h)
  refine ⟨hα, ?_⟩
  rw [hα, smul_zero, zero_add] at h₁
  exact h₁

theorem kstep_quad_zero [Infinite K] {ι : Type} (f α β γ δ : ι → K)
    (h : ∀ t : K, f = t • (t • α + β) + (t • γ + δ)) : α = 0 := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have hs0 : s ≠ 0 := fun h' => hs (by simp [h'])
  have hs1 : s ≠ 1 := fun h' => hs (by simp [h'])
  funext i
  have E0 := congrFun (h 0) i
  have E1 := congrFun (h 1) i
  have Es := congrFun (h s) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at E0 E1 Es
  have h2 : (s ^ 2 - s) * α i = 0 := by linear_combination -Es + s * E1 + (1 - s) * E0
  have hss : s ^ 2 - s ≠ 0 := by
    rw [show s ^ 2 - s = s * (s - 1) by ring]
    exact mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
  exact (mul_eq_zero.mp h2).resolve_left hss

/-! ### Polynomial lifts -/

/-- `(y u; −x u; 0)` over `K[t, x, y]`. -/
noncomputable def kstep_vpoly {k : ℕ} (u : Fin k → K) : (Fin k ⊕ Fin k) ⊕ Fin k → MvPolynomial (Fin 3) K :=
  Sum.elim (Sum.elim (fun l => MvPolynomial.C (u l) * MvPolynomial.X 2)
    (fun l => -(MvPolynomial.C (u l) * MvPolynomial.X 1))) 0

/-- `x Z₁ + y Z₂` over `K[t, x, y]`. -/
noncomputable def kstep_Zpoly {m n : Type} (Z₁ Z₂ : Matrix m n K) : Matrix m n (MvPolynomial (Fin 3) K) :=
  fun i j => MvPolynomial.C (Z₁ i j) * MvPolynomial.X 1 + MvPolynomial.C (Z₂ i j) * MvPolynomial.X 2

theorem kstep_hom_z {m : Type} {k : ℕ} (Z₁ Z₂ : Matrix m ((Fin k ⊕ Fin k) ⊕ Fin k) K) (u : Fin k → K) (i : m) :
    ((kstep_Zpoly Z₁ Z₂ *ᵥ kstep_vpoly u) i).IsHomogeneous 2 := by
  show (∑ j, kstep_Zpoly Z₁ Z₂ i j * kstep_vpoly u j).IsHomogeneous (1 + 1)
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.IsHomogeneous.mul ?_ ?_
  · exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  · rcases j with (j | j) | j
    · exact MvPolynomial.isHomogeneous_C_mul_X _ _
    · exact (MvPolynomial.isHomogeneous_C_mul_X _ _).neg
    · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem kstep_eval_z {m : Type} {k : ℕ} (Z₁ Z₂ : Matrix m ((Fin k ⊕ Fin k) ⊕ Fin k) K) (u : Fin k → K)
    (p : Fin 3 → K) :
    (MvPolynomial.eval p) ∘ (kstep_Zpoly Z₁ Z₂ *ᵥ kstep_vpoly u) =
      (p 1 • Z₁ + p 2 • Z₂) *ᵥ Sum.elim (Sum.elim (p 2 • u) (-(p 1 • u))) 0 := by
  have hM : (kstep_Zpoly Z₁ Z₂).map (MvPolynomial.eval p) = p 1 • Z₁ + p 2 • Z₂ := by
    ext i j
    simp [kstep_Zpoly]
    ring
  have hv : (MvPolynomial.eval p) ∘ kstep_vpoly u = Sum.elim (Sum.elim (p 2 • u) (-(p 1 • u))) 0 := by
    funext j
    rcases j with (j | j) | j <;> simp [kstep_vpoly] <;> ring
  funext i
  rw [Function.comp_apply, RingHom.map_mulVec, hM, hv]

theorem kstep_eval_lf (g : Matrix (Fin 3) (Fin 3) K) (p : Fin 3 → K) (i : Fin 3) :
    MvPolynomial.eval p (lf g i) = (g *ᵥ p) i := by
  simp [lf, Matrix.mulVec, dotProduct]

theorem kstep_eval_CP {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (P₁ P₂ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K)
    (p : Fin 3 → K) :
    (CP g P₁ P₂).map (MvPolynomial.eval p) = Ccirc P₁ P₂ ((g *ᵥ p) 0) ((g *ᵥ p) 1) ((g *ᵥ p) 2) := by
  ext (i | i) (j | j) <;>
    simp [CP, Ccirc, kstep_eval_lf, Matrix.one_apply, apply_ite (MvPolynomial.eval p)]

theorem kstep_eval_DP {k : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (B₁ B₂ : Matrix (Fin k) (Fin k) K) (p : Fin 3 → K) :
    (DP g B₁ B₂).map (MvPolynomial.eval p) = Dcirc B₁ B₂ ((g *ᵥ p) 0) ((g *ᵥ p) 1) ((g *ᵥ p) 2) := by
  ext ((i | i) | i) j <;>
    simp [DP, Dcirc, kstep_eval_lf, Matrix.one_apply, apply_ite (MvPolynomial.eval p)]

theorem kstep_lin_of_hom {φ : MvPolynomial (Fin 3) K} (h : φ.IsHomogeneous 1) :
    ∃ c : Fin 3 → K, ∑ j, c j • MvPolynomial.X j = φ := by
  have h1 : φ ∈ MvPolynomial.homogeneousSubmodule (Fin 3) K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 φ).mpr h
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at h1
  exact (Submodule.mem_span_range_iff_exists_fun K).mp h1

theorem kstep_eval_w {k' : ℕ} (H : Matrix (Fin k') (Fin 3) K) (w : Fin k' → MvPolynomial (Fin 3) K)
    (hH : ∀ i, ∑ j, H i j • MvPolynomial.X j = w i) (p : Fin 3 → K) :
    (MvPolynomial.eval p) ∘ w = H *ᵥ p := by
  funext i
  rw [Function.comp_apply, ← hH i]
  simp [Matrix.mulVec, dotProduct, MvPolynomial.smul_eval]

end

/-! ### The kernel step -/

theorem kernel_of (hA : stmt_claimA) (hB : stmt_claimB) : stmt_kernel := by
  classical
  intro K _ _ k k' P₁ P₂ B₁ B₂ hRQ g hg Pc₁ Pc₂ Bd₁ Bd₂ hCD Z₁ Z₂ W₁ W₂ hPQ
  -- `C` and `D` are affine in `t`
  have hDpc : ∀ t x y : K, Dcirc Bd₁ Bd₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) =
      t • Dcirc Bd₁ Bd₂ (pc g 1 0 0 0) (pc g 1 0 0 1) (pc g 1 0 0 2) +
        Dcirc Bd₁ Bd₂ (pc g 0 x y 0) (pc g 0 x y 1) (pc g 0 x y 2) := by
    intro t x y
    rw [kstep_pc_lin g t x y 0, kstep_pc_lin g t x y 1, kstep_pc_lin g t x y 2, kstep_Dcirc_aff]
  have hCpc : ∀ t x y : K, Ccirc Pc₁ Pc₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) =
      t • Ccirc Pc₁ Pc₂ (pc g 1 0 0 0) (pc g 1 0 0 1) (pc g 1 0 0 2) +
        Ccirc Pc₁ Pc₂ (pc g 0 x y 0) (pc g 0 x y 1) (pc g 0 x y 2) := by
    intro t x y
    rw [kstep_pc_lin g t x y 0, kstep_pc_lin g t x y 1, kstep_pc_lin g t x y 2, kstep_Ccirc_aff]
  -- `D₀ = D(g e₀)` is injective (Claim B)
  have hD₀ : Function.Injective (Dcirc Bd₁ Bd₂ (pc g 1 0 0 0) (pc g 1 0 0 1) (pc g 1 0 0 2)).mulVec := by
    apply hB
    by_contra hcon
    simp only [not_or, not_not] at hcon
    have h0 : pc g 1 0 0 = 0 := by
      ext i
      fin_cases i
      exacts [hcon.1, hcon.2.1, hcon.2.2]
    have h1 : (![1, 0, 0] : Fin 3 → K) = 0 := by
      have := congrArg (fun v => g⁻¹ *ᵥ v) h0
      simp only [pc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    have := congrFun h1 0
    simp at this
  -- the `t`-coefficient: `P̂ (w; 0) = D₀ W̃ w`
  have hT : ∀ (x y : K) (w : Fin k ⊕ Fin k → K), (x • Z₁ + y • Z₂) *ᵥ Sum.elim w 0 =
      Dcirc Bd₁ Bd₂ (pc g 1 0 0 0) (pc g 1 0 0 1) (pc g 1 0 0 2) *ᵥ ((x • W₁ + y • W₂) *ᵥ w) := by
    intro x y w
    have h1 := hPQ 1 x y
    have h0 := hPQ 0 x y
    rw [kstep_Qcirc_lin P₁ P₂ 1 x y, hDpc 1 x y, one_smul, one_smul, Matrix.mul_add,
      Matrix.add_mul (Dcirc Bd₁ Bd₂ (pc g 1 0 0 0) (pc g 1 0 0 1) (pc g 1 0 0 2)), h0] at h1
    have h2 := add_right_cancel h1
    have h3 := congrArg (fun M => M *ᵥ w) h2
    simp only [← Matrix.mulVec_mulVec] at h3
    rw [← h3]
    congr 1
    ext (i | i) <;> simp [Qcirc, Matrix.fromRows_mulVec]
  -- `C(g(t, x, y)) P̂ (v; 0) = 0` for all `t`
  have hCf : ∀ (u : Fin k → K) (x y t : K),
      Ccirc Pc₁ Pc₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) *ᵥ
        ((x • Z₁ + y • Z₂) *ᵥ Sum.elim (Sum.elim (y • u) (-(x • u))) 0) = 0 := by
    intro u x y
    have hJv : Matrix.fromCols (x • (1 : Matrix (Fin k) (Fin k) K)) (y • 1) *ᵥ
        Sum.elim (y • u) (-(x • u)) = 0 := by
      ext i
      simp [Matrix.fromCols_mulVec, Matrix.smul_mulVec]
      ring
    have hJM : ∀ t : K, Matrix.fromCols (x • (1 : Matrix (Fin k) (Fin k) K)) (y • 1) *
        (t • 1 + x • P₁ + y • P₂) =
          (t • 1 + x • B₁ + y • B₂) * Matrix.fromCols (x • (1 : Matrix (Fin k) (Fin k) K)) (y • 1) := by
      intro t
      have h := hRQ t x y
      simp only [Rcirc, Qcirc, Matrix.fromCols_mul_fromRows, Matrix.neg_mul] at h
      exact neg_add_eq_zero.mp h
    have hgood : ∀ t : K, (t • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) + (x • P₁ + y • P₂)).det ≠ 0 →
        (t • (1 : Matrix (Fin k) (Fin k) K) + (x • B₁ + y • B₂)).det ≠ 0 →
        Ccirc Pc₁ Pc₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) *ᵥ
          ((x • Z₁ + y • Z₂) *ᵥ Sum.elim (Sum.elim (y • u) (-(x • u))) 0) = 0 := by
      intro t hM hBt
      rw [← add_assoc] at hM hBt
      obtain ⟨ut, hMu, hJu⟩ := kstep_key_inv _ _ _ (hJM t) (isUnit_iff_ne_zero.mpr hM)
        (isUnit_iff_ne_zero.mpr hBt) _ hJv
      have hQu : Qcirc P₁ P₂ t x y *ᵥ ut = Sum.elim (Sum.elim (y • u) (-(x • u))) 0 := by
        rw [Qcirc, Matrix.fromRows_mulVec, hMu, hJu]
      have h := congrArg (fun M => M *ᵥ ut) (hPQ t x y)
      simp only [← Matrix.mulVec_mulVec, hQu] at h
      rw [h, Matrix.mulVec_mulVec, hCD, Matrix.zero_mulVec]
    obtain ⟨S, hS⟩ : ∃ S : Finset K, ∀ t, t ∉ S →
        (t • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) + (x • P₁ + y • P₂)).det ≠ 0 ∧
          (t • (1 : Matrix (Fin k) (Fin k) K) + (x • B₁ + y • B₂)).det ≠ 0 := by
      refine ⟨((kstep_finite_bad (x • P₁ + y • P₂)).union (kstep_finite_bad (x • B₁ + y • B₂))).toFinset,
        fun t ht => ?_⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_union, not_or] at ht
      exact ht
    obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset S
    obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ S)
    have ht₂' : t₂ ∉ S := fun h => ht₂ (Finset.mem_insert_of_mem h)
    have hne : t₁ ≠ t₂ := fun h => ht₂ (h ▸ Finset.mem_insert_self t₁ S)
    have e₁ := hgood t₁ (hS t₁ ht₁).1 (hS t₁ ht₁).2
    have e₂ := hgood t₂ (hS t₂ ht₂').1 (hS t₂ ht₂').2
    rw [hCpc, Matrix.add_mulVec, Matrix.smul_mulVec] at e₁ e₂
    obtain ⟨hα, hβ⟩ := kstep_affine_zero _ _ hne e₁ e₂
    intro t
    rw [hCpc, Matrix.add_mulVec, Matrix.smul_mulVec, hα, hβ, smul_zero, add_zero]
  -- `C D = 0` over `K[t, x, y]`
  have hCDp : CP g Pc₁ Pc₂ * DP g Bd₁ Bd₂ = 0 := by
    refine Matrix.ext fun i j => ?_
    apply MvPolynomial.funext
    intro p
    have h := congrFun (congrFun (hCD ((g *ᵥ p) 0) ((g *ᵥ p) 1) ((g *ᵥ p) 2)) i) j
    rw [← kstep_eval_CP g Pc₁ Pc₂ p, ← kstep_eval_DP g Bd₁ Bd₂ p, ← Matrix.map_mul] at h
    simpa using h
  -- Claim A: `P̂ (v; 0) = D(g(t, x, y)) H (t, x, y)`
  have hpoly : ∀ u : Fin k → K, ∃ H : Matrix (Fin k') (Fin 3) K, ∀ t x y : K,
      (x • Z₁ + y • Z₂) *ᵥ Sum.elim (Sum.elim (y • u) (-(x • u))) 0 =
        Dcirc Bd₁ Bd₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) *ᵥ (H *ᵥ ![t, x, y]) := by
    intro u
    have hCz : CP g Pc₁ Pc₂ *ᵥ (kstep_Zpoly Z₁ Z₂ *ᵥ kstep_vpoly u) = 0 := by
      funext i
      apply MvPolynomial.funext
      intro p
      have h := congrFun (hCf u (p 1) (p 2) (p 0)) i
      rw [kstep_pc_eta g p, ← kstep_eval_CP g Pc₁ Pc₂ p, ← kstep_eval_z Z₁ Z₂ u p, ← RingHom.map_mulVec] at h
      rw [h]
      simp
    obtain ⟨w, hw, hzw⟩ := hA K k' g hg Pc₁ Pc₂ Bd₁ Bd₂ hCDp 1 (kstep_Zpoly Z₁ Z₂ *ᵥ kstep_vpoly u)
      (fun i => kstep_hom_z Z₁ Z₂ u i) hCz
    choose H hH using fun i => kstep_lin_of_hom (hw i)
    refine ⟨H, fun t x y => ?_⟩
    funext i
    have e1 : MvPolynomial.eval ![t, x, y] ((kstep_Zpoly Z₁ Z₂ *ᵥ kstep_vpoly u) i) =
        ((x • Z₁ + y • Z₂) *ᵥ Sum.elim (Sum.elim (y • u) (-(x • u))) 0) i :=
      congrFun (kstep_eval_z Z₁ Z₂ u ![t, x, y]) i
    have e2 : MvPolynomial.eval ![t, x, y] ((DP g Bd₁ Bd₂ *ᵥ w) i) =
        (Dcirc Bd₁ Bd₂ (pc g t x y 0) (pc g t x y 1) (pc g t x y 2) *ᵥ (H *ᵥ ![t, x, y])) i := by
      simp only [RingHom.map_mulVec, kstep_eval_DP, kstep_eval_w H w hH, pc]
    rw [← e1, ← e2, hzw]
  -- the `t²` and `t` coefficients: `P̂ (v; 0) = 0`
  have hfz : ∀ (u : Fin k → K) (x y : K),
      (x • Z₁ + y • Z₂) *ᵥ Sum.elim (Sum.elim (y • u) (-(x • u))) 0 = 0 := by
    intro u x y
    obtain ⟨H, hH⟩ := hpoly u
    have hq : ∀ t : K, (x • Z₁ + y • Z₂) *ᵥ Sum.elim (Sum.elim (y • u) (-(x • u))) 0 =
        t • (t • (Dcirc Bd₁ Bd₂ (pc g 1 0 0 0) (pc g 1 0 0 1) (pc g 1 0 0 2) *ᵥ (H *ᵥ ![1, 0, 0])) +
            Dcirc Bd₁ Bd₂ (pc g 1 0 0 0) (pc g 1 0 0 1) (pc g 1 0 0 2) *ᵥ (H *ᵥ ![0, x, y])) +
          (t • (Dcirc Bd₁ Bd₂ (pc g 0 x y 0) (pc g 0 x y 1) (pc g 0 x y 2) *ᵥ (H *ᵥ ![1, 0, 0])) +
            Dcirc Bd₁ Bd₂ (pc g 0 x y 0) (pc g 0 x y 1) (pc g 0 x y 2) *ᵥ (H *ᵥ ![0, x, y])) := by
      intro t
      rw [hH t x y, hDpc t x y, kstep_mulVec3 H t x y, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have ha : H *ᵥ ![1, 0, 0] = 0 := hD₀ (by rw [kstep_quad_zero _ _ _ _ _ hq, Matrix.mulVec_zero])
    rw [ha] at hq
    simp only [Matrix.mulVec_zero, smul_zero, zero_add] at hq
    have h0 := hq 0
    have h1 := hq 1
    rw [zero_smul, zero_add] at h0
    rw [one_smul] at h1
    have hβ : Dcirc Bd₁ Bd₂ (pc g 1 0 0 0) (pc g 1 0 0 1) (pc g 1 0 0 2) *ᵥ (H *ᵥ ![0, x, y]) = 0 := by
      simpa using h1.symm.trans h0
    have hb : H *ᵥ ![0, x, y] = 0 := hD₀ (by rw [hβ, Matrix.mulVec_zero])
    rw [h0, hb, Matrix.mulVec_zero]
  -- row vectors
  exact rowvec K k k' W₁ W₂ fun x y u => hD₀ (by rw [Matrix.mulVec_zero, ← hT x y, hfz u x y])

end Syz
end KDV
