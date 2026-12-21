import KDV.SpecSyzGen
import KDV.SyzKernel
import KDV.LBlock

/-!
# The kernel step of Proposition 3.1 for general blocks `L_{ε_i}` and zero columns

`kernel_gen_of (hA : stmt_claimA_gen) (hB : stmt_claimB_gen) (hrow : stmt_rowvec_gen) : stmt_kernel_gen`.
Write `L(x, y) = x Lx + y Ly`, `P̂ = x Z₁ + y Z₂`, `W̃ = x W₁ + y W₂`, with `P̂ Q°(t, x, y) = D(g(t, x, y)) W̃` for
all `t, x, y`. By `hrow` it suffices that `W̃(x₀, y₀) v = 0` whenever `L(x₀, y₀) v = 0`.

* **Test vectors** (`kg_test`). Let `τ(x, y)` be a `t`-free polynomial vector, homogeneous of degree `d`, with
  `L(x, y) τ(x, y) = 0`, and `f(x, y) = P̂ (τ; 0)`.
  - The `t`-coefficient of the hypothesis gives `P̂ (w; 0) = D₀ W̃ w` with `D₀ = D(g e₀)`, injective by Claim B.
  - `R° Q° = 0` gives `L (t + P*) = (t + B) L`. For all but finitely many `t` both are invertible,
    `u_t = (t + P*)⁻¹ τ` has `L u_t = 0` and `Q° u_t = (τ; 0)`, so `C(g(t, x, y)) f = C D W̃ u_t = 0`; being
    affine in `t`, this holds for all `t`.
  - Over `K[t, x, y]`, `f` is homogeneous of degree `d + 1` and killed by `C`, so Claim A gives `f = D h`.
  - At fixed `(x, y)`, `h` is a polynomial `H(t)` and `f = (t D₀ + D₁) H(t)` with `f` independent of `t`: the
    coefficients of `t^{n+1}` give `D₀ H_n + D₁ H_{n+1} = 0`, and downward induction from `n > deg H` with the
    injectivity of `D₀` gives `H = 0` (`kg_tdeg`). So `f = 0`, `D₀ W̃ τ = 0` and `W̃ τ = 0`.
* The test vectors are `kv i` (the kernel vector `((−x)^b y^{ε_i − b})_b` of `L_{ε_i}` in block `i`, degree
  `ε_i`) and `ev j` (the unit vector of the zero column `j`, degree `0`).
* At `(x₀, y₀) ≠ 0` every vector of `ker L(x₀, y₀)` is, blockwise, a multiple of the kernel vector of each block
  (`LBlock.ker_pencil`) plus arbitrary entries on the zero columns (`kg_ker_decomp`); at `(0, 0)`, `W̃ = 0`.
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

section

variable {K : Type} [Field K]

/-! ### Linearity in `t` -/

theorem kg_Q_lin {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (t x y : K) :
    QcircG ε z0 P₁ P₂ t x y = t • QcircG ε z0 P₁ P₂ 1 0 0 + QcircG ε z0 P₁ P₂ 0 x y := by
  ext (i | i) j
  · simp [QcircG]
    ring
  · simp [QcircG]

theorem kg_C_aff {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K)
    (t a b c a' b' c' : K) :
    CcircG ε z0 P₁ P₂ (t * a + a') (t * b + b') (t * c + c') =
      t • CcircG ε z0 P₁ P₂ a b c + CcircG ε z0 P₁ P₂ a' b' c' := by
  ext i (j | j) <;> simp [CcircG] <;> ring

theorem kg_D_aff {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (B₁ B₂ : Matrix (YI ε) (YI ε) K) (t a b c a' b' c' : K) :
    DcircG ε z0 B₁ B₂ (t * a + a') (t * b + b') (t * c + c') =
      t • DcircG ε z0 B₁ B₂ a b c + DcircG ε z0 B₁ B₂ a' b' c' := by
  ext (i | i) j <;> simp [DcircG] <;> ring

/-! ### Polynomial lifts -/

theorem kg_eval_CPG {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (ε : Fin m → ℕ) (z0 : ℕ)
    (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (p : Fin 3 → K) :
    (CPG g ε z0 P₁ P₂).map (MvPolynomial.eval p) = CcircG ε z0 P₁ P₂ ((g *ᵥ p) 0) ((g *ᵥ p) 1) ((g *ᵥ p) 2) := by
  ext i (j | j) <;>
    simp [CPG, CcircG, Syz.kstep_eval_lf, Matrix.one_apply, apply_ite (MvPolynomial.eval p)]

theorem kg_eval_DPG {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (ε : Fin m → ℕ) (z0 : ℕ)
    (B₁ B₂ : Matrix (YI ε) (YI ε) K) (p : Fin 3 → K) :
    (DPG g ε z0 B₁ B₂).map (MvPolynomial.eval p) = DcircG ε z0 B₁ B₂ ((g *ᵥ p) 0) ((g *ᵥ p) 1) ((g *ᵥ p) 2) := by
  ext (i | i) j <;>
    simp [DPG, DcircG, Syz.kstep_eval_lf, Matrix.one_apply, apply_ite (MvPolynomial.eval p)]

theorem kg_eval_DPG_pc {m : ℕ} (g : Matrix (Fin 3) (Fin 3) K) (ε : Fin m → ℕ) (z0 : ℕ)
    (B₁ B₂ : Matrix (YI ε) (YI ε) K) (t x y : K) :
    (DPG g ε z0 B₁ B₂).map (MvPolynomial.eval ![t, x, y]) =
      DcircG ε z0 B₁ B₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) :=
  kg_eval_DPG g ε z0 B₁ B₂ ![t, x, y]

theorem kg_Zmap {r n : Type} (Z₁ Z₂ : Matrix r n K) (p : Fin 3 → K) :
    (Syz.kstep_Zpoly Z₁ Z₂).map (MvPolynomial.eval p) = p 1 • Z₁ + p 2 • Z₂ := by
  ext i j
  simp [Syz.kstep_Zpoly]
  ring

theorem kg_eval_f {r a b : Type} [Fintype a] [Fintype b] (Z₁ Z₂ : Matrix r (a ⊕ b) K)
    (τP : a → MvPolynomial (Fin 3) K) (p : Fin 3 → K) :
    (MvPolynomial.eval p) ∘ (Syz.kstep_Zpoly Z₁ Z₂ *ᵥ Sum.elim τP 0) =
      (p 1 • Z₁ + p 2 • Z₂) *ᵥ Sum.elim ((MvPolynomial.eval p) ∘ τP) 0 := by
  have hv : (MvPolynomial.eval p) ∘ (Sum.elim τP (0 : b → MvPolynomial (Fin 3) K)) =
      Sum.elim ((MvPolynomial.eval p) ∘ τP) 0 := by
    funext j
    rcases j with j | j <;> simp
  funext i
  rw [Function.comp_apply, RingHom.map_mulVec, kg_Zmap, hv]

theorem kg_hom_f {r a b : Type} [Fintype a] [Fintype b] (Z₁ Z₂ : Matrix r (a ⊕ b) K)
    (τP : a → MvPolynomial (Fin 3) K) (d : ℕ) (hτ : ∀ j, (τP j).IsHomogeneous d) (i : r) :
    ((Syz.kstep_Zpoly Z₁ Z₂ *ᵥ Sum.elim τP 0) i).IsHomogeneous (d + 1) := by
  have h : (∑ j, Syz.kstep_Zpoly Z₁ Z₂ i j * Sum.elim τP 0 j).IsHomogeneous (1 + d) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.IsHomogeneous.mul ?_ ?_
    · exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
    · rcases j with j | j
      · exact hτ j
      · exact MvPolynomial.isHomogeneous_zero _ _ _
  rw [Nat.add_comm 1 d] at h
  exact h

/-! ### From `K[t, x, y]` to `K[t]` at a fixed `(x, y)` -/

/-- Substitute `(t, x, y) ↦ (T, x, y)`. -/
noncomputable def kg_φ (x y : K) : MvPolynomial (Fin 3) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C x, Polynomial.C y]

theorem kg_eval_φ (x y t : K) (q : MvPolynomial (Fin 3) K) :
    (kg_φ x y q).eval t = MvPolynomial.eval ![t, x, y] q := by
  have h : (Polynomial.evalRingHom t).comp (kg_φ x y) = MvPolynomial.eval ![t, x, y] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [kg_φ]
    · intro i
      fin_cases i <;> simp [kg_φ]
  simpa using RingHom.congr_fun h q

/-! ### The `t`-degree argument -/

/-- If `F = (t D₀ + D₁) H(t)` for all `t`, with `F` independent of `t` and `D₀` injective, then `F = 0`. -/
theorem kg_tdeg [Infinite K] {ι κ : Type} [Fintype κ] (D₀ D₁ : Matrix ι κ K) (hD₀ : Function.Injective D₀.mulVec)
    (F : ι → K) (H : κ → Polynomial K) (h : ∀ t : K, F = (t • D₀ + D₁) *ᵥ fun j => (H j).eval t) : F = 0 := by
  classical
  have hpoly : ∀ i, Polynomial.C (F i) =
      ∑ j, (Polynomial.X * Polynomial.C (D₀ i j) + Polynomial.C (D₁ i j)) * H j := by
    intro i
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_C, Polynomial.eval_finsetSum, congrFun (h t) i]
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hcoef : ∀ n, D₀ *ᵥ (fun j => (H j).coeff n) + D₁ *ᵥ (fun j => (H j).coeff (n + 1)) = 0 := by
    intro n
    funext i
    have e : ∀ j, ((Polynomial.X * Polynomial.C (D₀ i j) + Polynomial.C (D₁ i j)) * H j).coeff (n + 1) =
        D₀ i j * (H j).coeff n + D₁ i j * (H j).coeff (n + 1) := by
      intro j
      rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul]
    have h1 := congrArg (fun p => Polynomial.coeff p (n + 1)) (hpoly i)
    simp only [Polynomial.finsetSum_coeff, e, Polynomial.coeff_C, Nat.add_one_ne_zero, ↓reduceIte] at h1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_add_distrib]
    exact h1.symm
  obtain ⟨N, hN⟩ : ∃ N, ∀ j n, N ≤ n → (H j).coeff n = 0 := by
    refine ⟨∑ j, ((H j).natDegree + 1), fun j n hn => Polynomial.coeff_eq_zero_of_natDegree_lt ?_⟩
    have := Finset.single_le_sum (f := fun j => (H j).natDegree + 1) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  have key : ∀ m n, N ≤ n + m → ∀ j, (H j).coeff n = 0 := by
    intro m
    induction m with
    | zero => intro n hn j; exact hN j n (by omega)
    | succ m ih =>
      intro n hn
      by_cases h' : N ≤ n + m
      · exact ih n h'
      · have h3 : (fun j => (H j).coeff (n + 1)) = 0 := funext (ih (n + 1) (by omega))
        have h2 := hcoef n
        rw [h3, Matrix.mulVec_zero, add_zero] at h2
        have h4 : (fun j => (H j).coeff n) = 0 := hD₀ (by rw [h2, Matrix.mulVec_zero])
        exact fun j => congrFun h4 j
  have hH : ∀ j, H j = 0 := fun j => Polynomial.ext fun n => by
    rw [key N n (by omega) j, Polynomial.coeff_zero]
  have h0 : (fun j => (H j).eval 0) = 0 := funext fun j => by simp [hH]
  rw [h 0, h0, Matrix.mulVec_zero]

/-! ### The padded pencil and the test vectors -/

variable {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ)

theorem kg_L_eq (x y : K) :
    x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY ε z0 =
      Matrix.fromCols (blockDiagonal' fun i => x • LBx (ε i) + y • LBy (ε i)) 0 := by
  rw [← LBlock.pencil_blockDiagonal']
  ext r (q | j) <;> simp [Krylov.LpadX, Krylov.LpadY]

/-- The kernel vector of the block `i`, over `K[t, x, y]`. -/
noncomputable def kvP (i : Fin m) : XI ε z0 → MvPolynomial (Fin 3) K :=
  Sum.elim (fun p => if p.1 = i then (-MvPolynomial.X 1) ^ (p.2 : ℕ) * MvPolynomial.X 2 ^ (ε p.1 - p.2) else 0) 0

/-- The kernel vector of the block `i` at `(x, y)`. -/
def kv (i : Fin m) (x y : K) : XI ε z0 → K :=
  Sum.elim (fun p => if p.1 = i then LBlock.kerVec (ε p.1) x y p.2 else 0) 0

/-- The unit vector of the zero column `j`, over `K[t, x, y]`. -/
noncomputable def evP (j : Fin z0) : XI ε z0 → MvPolynomial (Fin 3) K :=
  Sum.elim 0 (fun j' => if j' = j then 1 else 0)

/-- The unit vector of the zero column `j`. -/
def ev (j : Fin z0) : XI ε z0 → K :=
  Sum.elim 0 (fun j' => if j' = j then 1 else 0)

theorem kg_mono_hom (n b : ℕ) (hb : b ≤ n) :
    ((-MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ^ b * MvPolynomial.X 2 ^ (n - b)).IsHomogeneous n := by
  have := ((MvPolynomial.isHomogeneous_X K (1 : Fin 3)).neg.pow b).mul
    ((MvPolynomial.isHomogeneous_X K (2 : Fin 3)).pow (n - b))
  rwa [show 1 * b + 1 * (n - b) = n by omega] at this

theorem kvP_hom (i : Fin m) (p : XI ε z0) : (kvP (K := K) ε z0 i p).IsHomogeneous (ε i) := by
  rcases p with ⟨i', b⟩ | j
  · simp only [kvP, Sum.elim_inl]
    split_ifs with h
    · rw [← h]
      exact kg_mono_hom _ _ (by have := b.isLt; omega)
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem kvP_eval (i : Fin m) (p : Fin 3 → K) :
    (fun q => MvPolynomial.eval p (kvP ε z0 i q)) = kv ε z0 i (p 1) (p 2) := by
  funext q
  rcases q with ⟨i', b⟩ | j
  · simp only [kvP, kv, Sum.elim_inl]
    split_ifs
    · simp [LBlock.kerVec]
    · simp
  · simp [kvP, kv]

theorem kv_ker (i : Fin m) (x y : K) :
    (x • Krylov.LpadX ε z0 + y • Krylov.LpadY ε z0) *ᵥ kv ε z0 i x y = 0 := by
  rw [kg_L_eq, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]
  funext ⟨i', a⟩
  rw [LBlock.blockDiagonal'_mulVec]
  by_cases h : i' = i
  · have hv : (fun b => (kv ε z0 i x y ∘ Sum.inl) ⟨i', b⟩) = LBlock.kerVec (ε i') x y := by
      funext b
      simp [kv, h]
    simp only [hv, LBlock.pencil_mulVec_kerVec, Pi.zero_apply]
  · have hv : (fun b => (kv ε z0 i x y ∘ Sum.inl) ⟨i', b⟩) = 0 := by
      funext b
      simp [kv, h]
    simp only [hv, Matrix.mulVec_zero, Pi.zero_apply]

theorem evP_hom (j : Fin z0) (p : XI ε z0) : (evP (K := K) ε z0 j p).IsHomogeneous 0 := by
  rcases p with q | j'
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · simp only [evP, Sum.elim_inr]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem evP_eval (j : Fin z0) (p : Fin 3 → K) :
    (fun q => MvPolynomial.eval p (evP ε z0 j q)) = ev ε z0 j := by
  funext q
  rcases q with q | j'
  · simp [evP, ev]
  · simp only [evP, ev, Sum.elim_inr]
    split_ifs <;> simp

theorem ev_ker (j : Fin z0) (x y : K) :
    (x • Krylov.LpadX ε z0 + y • Krylov.LpadY ε z0) *ᵥ ev (K := K) ε z0 j = 0 := by
  rw [kg_L_eq, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]
  have h0 : (ev (K := K) ε z0 j ∘ Sum.inl) = 0 := by
    funext q
    simp [ev]
  rw [h0, Matrix.mulVec_zero]

/-- At `(x₀, y₀) ≠ 0`, a matrix killing the test vectors kills `ker L(x₀, y₀)`. -/
theorem kg_ker_decomp {x₀ y₀ : K} (h0 : x₀ ≠ 0 ∨ y₀ ≠ 0) {ι : Type} [Fintype ι] (W : Matrix ι (XI ε z0) K)
    (hkv : ∀ i, W *ᵥ kv ε z0 i x₀ y₀ = 0) (hev : ∀ j, W *ᵥ ev ε z0 j = 0)
    (v : XI ε z0 → K) (hv : (x₀ • Krylov.LpadX ε z0 + y₀ • Krylov.LpadY ε z0) *ᵥ v = 0) : W *ᵥ v = 0 := by
  classical
  have hblk : ∀ i, ∃ c : K, c • LBlock.kerVec (ε i) x₀ y₀ = fun b => v (Sum.inl ⟨i, b⟩) := by
    intro i
    have hmem : (fun b => v (Sum.inl ⟨i, b⟩)) ∈
        LinearMap.ker (x₀ • LBx (ε i) + y₀ • LBy (ε i) : Matrix (Fin (ε i)) (Fin (ε i + 1)) K).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext a
      have := congrFun hv ⟨i, a⟩
      rw [kg_L_eq, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero, LBlock.blockDiagonal'_mulVec] at this
      exact this
    rw [LBlock.ker_pencil (ε i) h0] at hmem
    exact Submodule.mem_span_singleton.mp hmem
  choose c hc using hblk
  funext r
  have e1 : ∀ i, ∑ b, W r (Sum.inl ⟨i, b⟩) * LBlock.kerVec (ε i) x₀ y₀ b = 0 := by
    intro i
    have := congrFun (hkv i) r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, kv, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_ite] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro i' _ hi'
      simp [hi']
    · intro h
      exact absurd (Finset.mem_univ i) h
  have e2 : ∀ j, W r (Sum.inr j) = 0 := by
    intro j
    have := congrFun (hev j) r
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ev] using this
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, e2, zero_mul,
    Finset.sum_const_zero, add_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hb : ∀ b, v (Sum.inl ⟨i, b⟩) = c i * LBlock.kerVec (ε i) x₀ y₀ b := by
    intro b
    have := congrFun (hc i) b
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  calc ∑ b, W r (Sum.inl ⟨i, b⟩) * v (Sum.inl ⟨i, b⟩)
      = ∑ b, c i * (W r (Sum.inl ⟨i, b⟩) * LBlock.kerVec (ε i) x₀ y₀ b) :=
        Finset.sum_congr rfl fun b _ => by rw [hb b]; ring
    _ = 0 := by rw [← Finset.mul_sum, e1 i, mul_zero]

end

/-! ### The kernel step on one test vector -/

theorem kg_test {K : Type} [Field K] [Infinite K] {m : ℕ} {ε : Fin m → ℕ} {z0 m' : ℕ} {ε' : Fin m' → ℕ}
    {z0' : ℕ} (hA : stmt_claimA_gen) (hB : stmt_claimB_gen) (hε' : ∀ i, 1 ≤ ε' i)
    {P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K} {B₁ B₂ : Matrix (YI ε) (YI ε) K}
    (hRQ : ∀ t x y : K, RcircG ε z0 B₁ B₂ t x y * QcircG ε z0 P₁ P₂ t x y = 0)
    {g : Matrix (Fin 3) (Fin 3) K} (hg : IsUnit g.det)
    {Pc₁ Pc₂ : Matrix (XI ε' z0') (XI ε' z0') K} {Bd₁ Bd₂ : Matrix (YI ε') (YI ε') K}
    (hCD : ∀ t x y : K, CcircG ε' z0' Pc₁ Pc₂ t x y * DcircG ε' z0' Bd₁ Bd₂ t x y = 0)
    {Z₁ Z₂ : Matrix (XI ε' z0' ⊕ YI ε') (XI ε z0 ⊕ YI ε) K} {W₁ W₂ : Matrix (YI ε') (XI ε z0) K}
    (hPQ : ∀ t x y : K, (x • Z₁ + y • Z₂) * QcircG ε z0 P₁ P₂ t x y =
      DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * (x • W₁ + y • W₂))
    (d : ℕ) (τP : XI ε z0 → MvPolynomial (Fin 3) K) (hτh : ∀ j, (τP j).IsHomogeneous d)
    (τ : K → K → XI ε z0 → K) (hτe : ∀ p : Fin 3 → K, (fun j => MvPolynomial.eval p (τP j)) = τ (p 1) (p 2))
    (hτk : ∀ x y : K, (x • Krylov.LpadX ε z0 + y • Krylov.LpadY ε z0) *ᵥ τ x y = 0) :
    ∀ x y : K, (x • W₁ + y • W₂) *ᵥ τ x y = 0 := by
  classical
  -- `C` and `D` are affine in `t`
  have hDpc : ∀ t x y : K, DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) =
      t • DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g 1 0 0 0) (Syz.pc g 1 0 0 1) (Syz.pc g 1 0 0 2) +
        DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g 0 x y 0) (Syz.pc g 0 x y 1) (Syz.pc g 0 x y 2) := by
    intro t x y
    rw [Syz.kstep_pc_lin g t x y 0, Syz.kstep_pc_lin g t x y 1, Syz.kstep_pc_lin g t x y 2, kg_D_aff]
  have hCpc : ∀ t x y : K, CcircG ε' z0' Pc₁ Pc₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) =
      t • CcircG ε' z0' Pc₁ Pc₂ (Syz.pc g 1 0 0 0) (Syz.pc g 1 0 0 1) (Syz.pc g 1 0 0 2) +
        CcircG ε' z0' Pc₁ Pc₂ (Syz.pc g 0 x y 0) (Syz.pc g 0 x y 1) (Syz.pc g 0 x y 2) := by
    intro t x y
    rw [Syz.kstep_pc_lin g t x y 0, Syz.kstep_pc_lin g t x y 1, Syz.kstep_pc_lin g t x y 2, kg_C_aff]
  -- `D₀ = D(g e₀)` is injective (Claim B)
  have hD₀ : Function.Injective
      (DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g 1 0 0 0) (Syz.pc g 1 0 0 1) (Syz.pc g 1 0 0 2)).mulVec := by
    apply hB K m' ε' z0' hε'
    by_contra hcon
    simp only [not_or, not_not] at hcon
    have h0 : Syz.pc g 1 0 0 = 0 := by
      ext i
      fin_cases i
      exacts [hcon.1, hcon.2.1, hcon.2.2]
    have h1 : (![1, 0, 0] : Fin 3 → K) = 0 := by
      have := congrArg (fun v => g⁻¹ *ᵥ v) h0
      simp only [Syz.pc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    have := congrFun h1 0
    simp at this
  -- the `t`-coefficient: `P̂ (w; 0) = D₀ W̃ w`
  have hT : ∀ (x y : K) (w : XI ε z0 → K), (x • Z₁ + y • Z₂) *ᵥ Sum.elim w 0 =
      DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g 1 0 0 0) (Syz.pc g 1 0 0 1) (Syz.pc g 1 0 0 2) *ᵥ
        ((x • W₁ + y • W₂) *ᵥ w) := by
    intro x y w
    have h1 := hPQ 1 x y
    have h0 := hPQ 0 x y
    rw [kg_Q_lin ε z0 P₁ P₂ 1 x y, hDpc 1 x y, one_smul, one_smul, Matrix.mul_add,
      Matrix.add_mul (DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g 1 0 0 0) (Syz.pc g 1 0 0 1) (Syz.pc g 1 0 0 2)), h0] at h1
    have h2 := add_right_cancel h1
    have h3 := congrArg (fun M => M *ᵥ w) h2
    simp only [← Matrix.mulVec_mulVec] at h3
    rw [← h3]
    congr 1
    ext (i | i) <;> simp [QcircG, Matrix.fromRows_mulVec]
  -- `C(g(t, x, y)) P̂ (τ; 0) = 0` for all `t`
  have hCf : ∀ x y t : K,
      CcircG ε' z0' Pc₁ Pc₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) *ᵥ
        ((x • Z₁ + y • Z₂) *ᵥ Sum.elim (τ x y) 0) = 0 := by
    intro x y
    have hJM : ∀ t : K, (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY ε z0) * (t • 1 + x • P₁ + y • P₂) =
        (t • 1 + x • B₁ + y • B₂) * (x • Krylov.LpadX ε z0 + y • Krylov.LpadY ε z0) := by
      intro t
      have h := hRQ t x y
      simp only [RcircG, QcircG, Matrix.fromCols_mul_fromRows, Matrix.neg_mul] at h
      exact neg_add_eq_zero.mp h
    have hgood : ∀ t : K, (t • (1 : Matrix (XI ε z0) (XI ε z0) K) + (x • P₁ + y • P₂)).det ≠ 0 →
        (t • (1 : Matrix (YI ε) (YI ε) K) + (x • B₁ + y • B₂)).det ≠ 0 →
        CcircG ε' z0' Pc₁ Pc₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) *ᵥ
          ((x • Z₁ + y • Z₂) *ᵥ Sum.elim (τ x y) 0) = 0 := by
      intro t hM hBt
      rw [← add_assoc] at hM hBt
      obtain ⟨ut, hMu, hJu⟩ := Syz.kstep_key_inv _ _ _ (hJM t) (isUnit_iff_ne_zero.mpr hM)
        (isUnit_iff_ne_zero.mpr hBt) _ (hτk x y)
      have hQu : QcircG ε z0 P₁ P₂ t x y *ᵥ ut = Sum.elim (τ x y) 0 := by
        rw [QcircG, Matrix.fromRows_mulVec, hMu, hJu]
      have h := congrArg (fun M => M *ᵥ ut) (hPQ t x y)
      simp only [← Matrix.mulVec_mulVec, hQu] at h
      rw [h, Matrix.mulVec_mulVec, hCD, Matrix.zero_mulVec]
    obtain ⟨S, hS⟩ : ∃ S : Finset K, ∀ t, t ∉ S →
        (t • (1 : Matrix (XI ε z0) (XI ε z0) K) + (x • P₁ + y • P₂)).det ≠ 0 ∧
          (t • (1 : Matrix (YI ε) (YI ε) K) + (x • B₁ + y • B₂)).det ≠ 0 := by
      refine ⟨((Syz.kstep_finite_bad (x • P₁ + y • P₂)).union
        (Syz.kstep_finite_bad (x • B₁ + y • B₂))).toFinset, fun t ht => ?_⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_union, not_or] at ht
      exact ht
    obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset S
    obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ S)
    have ht₂' : t₂ ∉ S := fun h => ht₂ (Finset.mem_insert_of_mem h)
    have hne : t₁ ≠ t₂ := fun h => ht₂ (h ▸ Finset.mem_insert_self t₁ S)
    have e₁ := hgood t₁ (hS t₁ ht₁).1 (hS t₁ ht₁).2
    have e₂ := hgood t₂ (hS t₂ ht₂').1 (hS t₂ ht₂').2
    rw [hCpc, Matrix.add_mulVec, Matrix.smul_mulVec] at e₁ e₂
    obtain ⟨hα, hβ⟩ := Syz.kstep_affine_zero _ _ hne e₁ e₂
    intro t
    rw [hCpc, Matrix.add_mulVec, Matrix.smul_mulVec, hα, hβ, smul_zero, add_zero]
  -- `C D = 0` over `K[t, x, y]`
  have hCDp : CPG g ε' z0' Pc₁ Pc₂ * DPG g ε' z0' Bd₁ Bd₂ = 0 := by
    refine Matrix.ext fun i j => ?_
    apply MvPolynomial.funext
    intro p
    have h := congrFun (congrFun (hCD ((g *ᵥ p) 0) ((g *ᵥ p) 1) ((g *ᵥ p) 2)) i) j
    rw [← kg_eval_CPG g ε' z0' Pc₁ Pc₂ p, ← kg_eval_DPG g ε' z0' Bd₁ Bd₂ p, ← Matrix.map_mul] at h
    simpa using h
  -- `C f = 0` over `K[t, x, y]`
  have hCz : CPG g ε' z0' Pc₁ Pc₂ *ᵥ (Syz.kstep_Zpoly Z₁ Z₂ *ᵥ Sum.elim τP 0) = 0 := by
    funext i
    apply MvPolynomial.funext
    intro p
    have h := congrFun (hCf (p 1) (p 2) (p 0)) i
    rw [Syz.kstep_pc_eta g p, ← kg_eval_CPG g ε' z0' Pc₁ Pc₂ p, ← hτe p] at h
    have e : (MvPolynomial.eval p) ∘ (Syz.kstep_Zpoly Z₁ Z₂ *ᵥ Sum.elim τP 0) =
        (p 1 • Z₁ + p 2 • Z₂) *ᵥ Sum.elim (fun j => MvPolynomial.eval p (τP j)) 0 := kg_eval_f Z₁ Z₂ τP p
    rw [← e, ← RingHom.map_mulVec] at h
    rw [h]
    simp
  -- Claim A: `f = D h`
  obtain ⟨w, -, hzw⟩ := hA K m' ε' z0' hε' g hg Pc₁ Pc₂ Bd₁ Bd₂ hCDp d
    (Syz.kstep_Zpoly Z₁ Z₂ *ᵥ Sum.elim τP 0) (kg_hom_f Z₁ Z₂ τP d hτh) hCz
  intro x y
  -- the `t`-degree argument: `f = 0`
  have hF : (x • Z₁ + y • Z₂) *ᵥ Sum.elim (τ x y) 0 = 0 := by
    refine kg_tdeg _ (DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g 0 x y 0) (Syz.pc g 0 x y 1) (Syz.pc g 0 x y 2)) hD₀ _
      (fun j => kg_φ x y (w j)) fun t => ?_
    funext i
    have e1 : MvPolynomial.eval ![t, x, y] ((Syz.kstep_Zpoly Z₁ Z₂ *ᵥ Sum.elim τP 0) i) =
        ((x • Z₁ + y • Z₂) *ᵥ Sum.elim (τ x y) 0) i := by
      have := congrFun (kg_eval_f Z₁ Z₂ τP ![t, x, y]) i
      rw [show ((MvPolynomial.eval ![t, x, y]) ∘ τP) = τ x y from hτe ![t, x, y]] at this
      exact this
    have hfun : (fun j => (kg_φ x y (w j)).eval t) = (MvPolynomial.eval ![t, x, y]) ∘ w :=
      funext fun j => kg_eval_φ x y t (w j)
    have e2 : MvPolynomial.eval ![t, x, y] ((DPG g ε' z0' Bd₁ Bd₂ *ᵥ w) i) =
        ((t • DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g 1 0 0 0) (Syz.pc g 1 0 0 1) (Syz.pc g 1 0 0 2) +
          DcircG ε' z0' Bd₁ Bd₂ (Syz.pc g 0 x y 0) (Syz.pc g 0 x y 1) (Syz.pc g 0 x y 2)) *ᵥ
            fun j => (kg_φ x y (w j)).eval t) i := by
      rw [RingHom.map_mulVec, kg_eval_DPG_pc, hDpc t x y, hfun]
    rw [← e1, hzw, e2]
  -- `D₀ W̃ τ = 0`
  have h := hT x y (τ x y)
  rw [hF] at h
  exact hD₀ (by rw [← h, Matrix.mulVec_zero])

/-! ### The kernel step -/

/-- **The kernel step** for general blocks and zero columns, from Claim A, Claim B and the row-vector lemma. -/
theorem kernel_gen_of (hA : stmt_claimA_gen) (hB : stmt_claimB_gen) (hrow : stmt_rowvec_gen) :
    stmt_kernel_gen := by
  intro K _ _ m ε z0 m' ε' z0' hε hε' P₁ P₂ B₁ B₂ hRQ g hg Pc₁ Pc₂ Bd₁ Bd₂ hCD Z₁ Z₂ W₁ W₂ hPQ
  have hkv : ∀ (i : Fin m) (x y : K), (x • W₁ + y • W₂) *ᵥ kv ε z0 i x y = 0 := fun i =>
    kg_test hA hB hε' hRQ hg hCD hPQ (ε i) (kvP ε z0 i) (kvP_hom ε z0 i) (kv ε z0 i) (kvP_eval ε z0 i)
      (kv_ker ε z0 i)
  have hev : ∀ (j : Fin z0) (x y : K), (x • W₁ + y • W₂) *ᵥ ev ε z0 j = 0 := fun j =>
    kg_test hA hB hε' hRQ hg hCD hPQ 0 (evP ε z0 j) (evP_hom ε z0 j) (fun _ _ => ev ε z0 j)
      (evP_eval ε z0 j) (ev_ker ε z0 j)
  refine hrow K m ε z0 hε (YI ε') W₁ W₂ fun x y v hv => ?_
  by_cases h0 : x ≠ 0 ∨ y ≠ 0
  · exact kg_ker_decomp ε z0 h0 _ (fun i => hkv i x y) (fun j => hev j x y) v hv
  · simp only [not_or, not_not] at h0
    rw [h0.1, h0.2, zero_smul, zero_smul, add_zero, Matrix.zero_mulVec]

end SyzGen
end KDV
