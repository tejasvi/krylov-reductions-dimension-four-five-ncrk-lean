import KDV.SpecNF
import KDV.ClaimBG

/-!
# The `z₀`-elimination bound: the structure of a row block killing `Q₁₂`

Let `R(t, x, y) = t R₀ + x R₁ + y R₂` (rows `κ`, columns `S₁ = X ⊕ Y` with `X = XI ε z₀`, `Y = YI ε`) satisfy
`R(t, x, y) Q₁₂(t, x, y) ≡ 0` for the normal form `Q₁₂ = (t + P*(x, y) | Q*_Q(x, y); (L̃(x, y) | 0) | 0)`
(`NF.Q12NF`). Write `R = (R_a | R_b)` along `X ⊕ Y` and `R_b⁰ = R₀`'s `Y`-part. Then:

* `quad_coeffs`: the six coefficients of a product of two linear matrices vanishing identically vanish;
* `toCols₁_R₀`, `toCols₁_R₁`, `toCols₁_R₂`: the `t²` and `t¹` coefficients give `R_a = −R_b⁰ (L̃(x, y) | 0)`;
* `vecMul_R_eq_zero`: every left-kernel vector of `R_b⁰` kills `R₀, R₁, R₂` (the `t⁰` coefficient and the full row
  rank of `(L̃ | 0)` at `(1, 0)` and `(0, 1)`), so `rank R_b⁰ = |κ|` when the family has no common left kernel
  (`rank_Rb_eq`);
* `Rb_Lt_Hpen`: `R_b⁰ L̃(x, y) H(x, y) = 0` for the pencil `H = (P*_{S_right, Z₀} | Q*_{Q, S_right})` (`Hpen`),
  hence `rank H(x, y) + rank R_b⁰ ≤ |S_right|` (`rank_Hpen_add_le`), `S_right = Σ i, Fin (ε_i + 1)`.
-/

namespace KDV
namespace L23C6

open Matrix Module SyzGen

variable {K : Type} [Field K]

/-! ### Linear algebra -/

/-- `rank A + rank B ≤ |m|` when `A B = 0`. -/
theorem rank_add_rank_le_of_mul_eq_zero {l m n : Type} [Fintype l] [Fintype m] [Fintype n] (A : Matrix l m K)
    (B : Matrix m n K) (h : A * B = 0) : A.rank + B.rank ≤ Fintype.card m := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    show A *ᵥ (B *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have h3 := Submodule.finrank_mono h2
  rw [Module.finrank_fintype_fun_eq_card] at h1
  unfold Matrix.rank
  omega

/-- A right factor with injective `vecMul` keeps the rank. -/
theorem rank_mul_of_vecMul_inj {l m n : Type} [Fintype l] [Fintype m] [Fintype n] (A : Matrix l m K)
    (B : Matrix m n K) (hB : Function.Injective fun v : m → K => v ᵥ* B) : (A * B).rank = A.rank := by
  rw [← Matrix.rank_transpose, Matrix.transpose_mul, ← Matrix.rank_transpose A]
  unfold Matrix.rank
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hinj : Function.Injective Bᵀ.mulVecLin := fun v w h => hB (by simpa [Matrix.mulVec_transpose] using h)
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm

/-- `rank A = |l|` when `vecMul A` is injective. -/
theorem rank_eq_of_vecMul_inj {l m : Type} [Fintype l] [Fintype m] (A : Matrix l m K)
    (hA : Function.Injective fun v : l → K => v ᵥ* A) : A.rank = Fintype.card l := by
  rw [← Matrix.rank_transpose]
  unfold Matrix.rank
  have hinj : Function.Injective Aᵀ.mulVecLin := fun v w h => hA (by simpa [Matrix.mulVec_transpose] using h)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

theorem vecMul_inj_of {l m : Type} [Fintype l] (A : Matrix l m K) (h : ∀ v : l → K, v ᵥ* A = 0 → v = 0) :
    Function.Injective fun v : l → K => v ᵥ* A := by
  intro v w hvw
  have e : (v - w) ᵥ* A = 0 := by
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hvw
  exact sub_eq_zero.mp (h _ e)

/-- The six coefficients of `(t R₀ + x R₁ + y R₂)(t Q₀ + x Q₁ + y Q₂) ≡ 0` vanish. -/
theorem quad_coeffs {l m n : Type} [Fintype m] (R₀ R₁ R₂ : Matrix l m K) (Q₀ Q₁ Q₂ : Matrix m n K)
    (h : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * (t • Q₀ + x • Q₁ + y • Q₂) = 0) :
    R₀ * Q₀ = 0 ∧ R₁ * Q₁ = 0 ∧ R₂ * Q₂ = 0 ∧ R₀ * Q₁ + R₁ * Q₀ = 0 ∧ R₀ * Q₂ + R₂ * Q₀ = 0 ∧
      R₁ * Q₂ + R₂ * Q₁ = 0 := by
  have h100 := h 1 0 0
  have h010 := h 0 1 0
  have h001 := h 0 0 1
  have h110 := h 1 1 0
  have h101 := h 1 0 1
  have h011 := h 0 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at h100 h010 h001 h110 h101 h011
  refine ⟨h100, h010, h001, ?_, ?_, ?_⟩
  · simp only [Matrix.add_mul, Matrix.mul_add, h100, h010, zero_add, add_zero] at h110
    rw [add_comm]
    exact h110
  · simp only [Matrix.add_mul, Matrix.mul_add, h100, h001, zero_add, add_zero] at h101
    rw [add_comm]
    exact h101
  · simp only [Matrix.add_mul, Matrix.mul_add, h010, h001, zero_add, add_zero] at h011
    rw [add_comm]
    exact h011

/-! ### The normal form `Q₁₂` -/

variable {m : ℕ} {ε : Fin m → ℕ} {z0 n : ℕ}

/-- `J₀ = diag(I, 0)`, the `t`-part of `Q₁₂`. -/
def J0 (ε : Fin m → ℕ) (z0 n : ℕ) : Matrix (XI ε z0 ⊕ YI ε) (XI ε z0 ⊕ Fin n) K := Matrix.fromBlocks 1 0 0 0

theorem Q12NF_eq (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K) (t x y : K) :
    NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y =
      t • Matrix.fromBlocks 1 0 0 0 + x • Matrix.fromBlocks P₁ QQ₁ (Krylov.LpadX ε z0) 0 +
        y • Matrix.fromBlocks P₂ QQ₂ (Krylov.LpadY ε z0) 0 := by
  rw [NF.Q12NF]
  simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, smul_zero, add_zero, zero_add, add_assoc]

theorem mul_J {κ c : Type} (R : Matrix κ (XI ε z0 ⊕ YI ε) K) (C : Matrix (XI ε z0) (XI ε z0) K)
    (D : Matrix (XI ε z0) c K) (E : Matrix (YI ε) (XI ε z0) K) :
    R * Matrix.fromBlocks C D E 0 = Matrix.fromCols (R.toCols₁ * C + R.toCols₂ * E) (R.toCols₁ * D) := by
  conv_lhs => rw [← Matrix.fromCols_toCols R]
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero]

/-- `L̃(x, y) = x (⊕ L_{ε_i})_x + y (⊕ L_{ε_i})_y`. -/
def Lt (ε : Fin m → ℕ) (x y : K) : Matrix (YI ε) (Σ i, Fin (ε i + 1)) K :=
  x • Matrix.blockDiagonal' (fun i => LBx (ε i)) + y • Matrix.blockDiagonal' (fun i => LBy (ε i))

theorem Lpad_eq (x y : K) :
    x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0 = Matrix.fromCols (Lt ε x y) 0 := by
  ext i (j | j) <;> simp [Krylov.LpadX, Krylov.LpadY, Lt]

theorem Lpad_mul {c : Type} (x y : K) (M : Matrix (XI ε z0) c K) :
    (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) * M = Lt ε x y * M.submatrix Sum.inl id := by
  rw [Lpad_eq]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- `(L̃(x, y) | 0)` has full row rank at every `(x, y) ≠ 0`. -/
theorem vecMul_Lpad_eq_zero (hε : ∀ i, 1 ≤ ε i) {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0) {u : YI ε → K}
    (hu : u ᵥ* (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) = 0) : u = 0 := by
  have hinj := ClaimBG.claimB_gen K m ε z0 hε 0 0 0 x y (Or.inr hxy)
  apply hinj
  rw [Matrix.mulVec_zero]
  have e : (-(x • (Krylov.LpadX (K := K) ε z0)ᵀ + y • (Krylov.LpadY (K := K) ε z0)ᵀ)) *ᵥ u = 0 := by
    rw [← Matrix.transpose_smul, ← Matrix.transpose_smul, ← Matrix.transpose_add, Matrix.neg_mulVec,
      Matrix.mulVec_transpose, hu, neg_zero]
  show Matrix.fromRows _ _ *ᵥ u = 0
  rw [Matrix.fromRows_mulVec, e]
  funext i
  cases i <;> simp

theorem vecMul_Lt_eq_zero (hε : ∀ i, 1 ≤ ε i) {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0) {u : YI ε → K}
    (hu : u ᵥ* Lt ε x y = 0) : u = 0 := by
  refine vecMul_Lpad_eq_zero (z0 := 0) hε hxy ?_
  rw [Lpad_eq, Matrix.vecMul_fromCols, hu, Matrix.vecMul_zero]
  funext i
  cases i <;> rfl

/-! ### The row block `R` -/

/-- `H(x, y) = (P*(x, y)_{S_right, Z₀} | Q*_Q(x, y)_{S_right})`. -/
def Hpen (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K) (x y : K) :
    Matrix (Σ i, Fin (ε i + 1)) (Fin z0 ⊕ Fin n) K :=
  Matrix.fromCols ((x • P₁ + y • P₂).submatrix Sum.inl Sum.inr) ((x • QQ₁ + y • QQ₂).submatrix Sum.inl id)

theorem Hpen_eq (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K) (x y : K) :
    Hpen P₁ P₂ QQ₁ QQ₂ x y = x • Hpen P₁ P₂ QQ₁ QQ₂ 1 0 + y • Hpen P₁ P₂ QQ₁ QQ₂ 0 1 := by
  ext i (j | j) <;> simp [Hpen]

section Row

variable {κ : Type} {P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K} {QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K}
  {R₀ R₁ R₂ : Matrix κ (XI ε z0 ⊕ YI ε) K}

theorem coeffs (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0) :
    R₀ * J0 (K := K) ε z0 n = 0 ∧ R₁ * Matrix.fromBlocks P₁ QQ₁ (Krylov.LpadX ε z0) 0 = 0 ∧
      R₂ * Matrix.fromBlocks P₂ QQ₂ (Krylov.LpadY ε z0) 0 = 0 ∧
      R₀ * Matrix.fromBlocks P₁ QQ₁ (Krylov.LpadX ε z0) 0 + R₁ * J0 (K := K) ε z0 n = 0 ∧
      R₀ * Matrix.fromBlocks P₂ QQ₂ (Krylov.LpadY ε z0) 0 + R₂ * J0 (K := K) ε z0 n = 0 := by
  obtain ⟨h0, h1, h2, h01, h02, -⟩ := quad_coeffs R₀ R₁ R₂ _ _ _ fun t x y => by rw [← Q12NF_eq]; exact hRQ t x y
  exact ⟨h0, h1, h2, h01, h02⟩

/-- `t²`: `R₀`'s `X`-part vanishes. -/
theorem toCols₁_R₀ (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0) :
    R₀.toCols₁ = 0 := by
  have h := congrArg Matrix.toCols₁ (coeffs hRQ).1
  rw [J0, mul_J, Matrix.toCols₁_fromCols, Matrix.mul_one, Matrix.mul_zero, add_zero] at h
  exact h

/-- `t¹`, `x`: `R₁`'s `X`-part is `−R_b⁰ L_x`. -/
theorem toCols₁_R₁ (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0) :
    R₁.toCols₁ = -(R₀.toCols₂ * Krylov.LpadX ε z0) := by
  have h := congrArg Matrix.toCols₁ (coeffs hRQ).2.2.2.1
  have e : (R₀ * Matrix.fromBlocks P₁ QQ₁ (Krylov.LpadX ε z0) 0 + R₁ * J0 (K := K) ε z0 n).toCols₁ =
      R₀.toCols₁ * P₁ + R₀.toCols₂ * Krylov.LpadX ε z0 + R₁.toCols₁ := by
    rw [J0, mul_J, mul_J, Matrix.mul_one, Matrix.mul_zero, add_zero]
    rfl
  rw [e, toCols₁_R₀ hRQ, Matrix.zero_mul, zero_add] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

/-- `t¹`, `y`: `R₂`'s `X`-part is `−R_b⁰ L_y`. -/
theorem toCols₁_R₂ (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0) :
    R₂.toCols₁ = -(R₀.toCols₂ * Krylov.LpadY ε z0) := by
  have h := congrArg Matrix.toCols₁ (coeffs hRQ).2.2.2.2
  have e : (R₀ * Matrix.fromBlocks P₂ QQ₂ (Krylov.LpadY ε z0) 0 + R₂ * J0 (K := K) ε z0 n).toCols₁ =
      R₀.toCols₁ * P₂ + R₀.toCols₂ * Krylov.LpadY ε z0 + R₂.toCols₁ := by
    rw [J0, mul_J, mul_J, Matrix.mul_one, Matrix.mul_zero, add_zero]
    rfl
  rw [e, toCols₁_R₀ hRQ, Matrix.zero_mul, zero_add] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

theorem vecMul_split [Fintype κ] (R : Matrix κ (XI ε z0 ⊕ YI ε) K) (u : κ → K) (ha : u ᵥ* R.toCols₁ = 0)
    (hb : u ᵥ* R.toCols₂ = 0) : u ᵥ* R = 0 := by
  rw [← Matrix.fromCols_toCols R, Matrix.vecMul_fromCols, ha, hb]
  funext i
  cases i <;> rfl

/-- **Left kernel**: every `u` with `u R_b⁰ = 0` kills `R₀`, `R₁`, `R₂`. -/
theorem vecMul_R_eq_zero [Fintype κ] (hε : ∀ i, 1 ≤ ε i)
    (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0) (u : κ → K)
    (hu : u ᵥ* R₀.toCols₂ = 0) : u ᵥ* R₀ = 0 ∧ u ᵥ* R₁ = 0 ∧ u ᵥ* R₂ = 0 := by
  have ha₁ : u ᵥ* R₁.toCols₁ = 0 := by
    rw [toCols₁_R₁ hRQ, Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, hu, Matrix.zero_vecMul, neg_zero]
  have ha₂ : u ᵥ* R₂.toCols₁ = 0 := by
    rw [toCols₁_R₂ hRQ, Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, hu, Matrix.zero_vecMul, neg_zero]
  have hb₁ : u ᵥ* R₁.toCols₂ = 0 := by
    have h := congrArg (fun M => u ᵥ* Matrix.toCols₁ M) (coeffs hRQ).2.1
    have hz0 : (0 : Matrix κ (XI ε z0 ⊕ Fin n) K).toCols₁ = 0 := rfl
    simp only [mul_J, Matrix.toCols₁_fromCols, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ha₁,
      Matrix.zero_vecMul, zero_add, hz0, Matrix.vecMul_zero] at h
    refine vecMul_Lpad_eq_zero (z0 := z0) (x := 1) (y := 0) hε (Or.inl one_ne_zero) ?_
    rw [one_smul, zero_smul, add_zero]
    exact h
  have hb₂ : u ᵥ* R₂.toCols₂ = 0 := by
    have h := congrArg (fun M => u ᵥ* Matrix.toCols₁ M) (coeffs hRQ).2.2.1
    have hz0 : (0 : Matrix κ (XI ε z0 ⊕ Fin n) K).toCols₁ = 0 := rfl
    simp only [mul_J, Matrix.toCols₁_fromCols, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ha₂,
      Matrix.zero_vecMul, zero_add, hz0, Matrix.vecMul_zero] at h
    refine vecMul_Lpad_eq_zero (z0 := z0) (x := 0) (y := 1) hε (Or.inr one_ne_zero) ?_
    rw [one_smul, zero_smul, zero_add]
    exact h
  refine ⟨vecMul_split _ u ?_ hu, vecMul_split _ u ha₁ hb₁, vecMul_split _ u ha₂ hb₂⟩
  rw [toCols₁_R₀ hRQ, Matrix.vecMul_zero]

/-- `rank R_b⁰ = |κ|` when the family `R(t, x, y)` has no common left kernel. -/
theorem rank_Rb_eq [Fintype κ] (hε : ∀ i, 1 ≤ ε i)
    (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0)
    (hfull : ∀ u : κ → K, u ᵥ* R₀ = 0 → u ᵥ* R₁ = 0 → u ᵥ* R₂ = 0 → u = 0) :
    R₀.toCols₂.rank = Fintype.card κ := by
  refine rank_eq_of_vecMul_inj _ (vecMul_inj_of _ fun u hu => ?_)
  obtain ⟨h0, h1, h2⟩ := vecMul_R_eq_zero hε hRQ u hu
  exact hfull u h0 h1 h2

theorem mul_submatrix_id {l m' n' o : Type} [Fintype m'] (A : Matrix l m' K) (B : Matrix m' n' K) (c : o → n') :
    (A * B).submatrix id c = A * B.submatrix id c := by
  ext i j
  simp [Matrix.mul_apply]

/-- **`R_b⁰ L̃(x, y) H(x, y) = 0`**, from the `t = 0` slice. -/
theorem Rb_Lt_Hpen (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0)
    (x y : K) : R₀.toCols₂ * Lt ε x y * Hpen P₁ P₂ QQ₁ QQ₂ x y = 0 := by
  obtain ⟨LL, hLL⟩ : ∃ LL : Matrix (YI ε) (XI ε z0) K,
      LL = x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0 := ⟨_, rfl⟩
  have h := hRQ 0 x y
  rw [NF.Q12NF, zero_smul, zero_smul, zero_add, zero_add, mul_J, ← hLL] at h
  have ha : (x • R₁ + y • R₂).toCols₁ = -(R₀.toCols₂ * LL) := by
    show x • R₁.toCols₁ + y • R₂.toCols₁ = _
    rw [toCols₁_R₁ hRQ, toCols₁_R₂ hRQ, hLL, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, neg_add, smul_neg,
      smul_neg]
  rw [ha] at h
  have hc1 : -(R₀.toCols₂ * LL) * (x • QQ₁ + y • QQ₂) = 0 := by
    have e := congrArg Matrix.toCols₂ h
    rw [Matrix.toCols₂_fromCols] at e
    exact e
  have hc2' : -(R₀.toCols₂ * LL) * (x • P₁ + y • P₂) + (x • R₁ + y • R₂).toCols₂ * LL = 0 := by
    have e := congrArg Matrix.toCols₁ h
    rw [Matrix.toCols₁_fromCols] at e
    exact e
  have hz : ((x • R₁ + y • R₂).toCols₂ * LL).submatrix id (Sum.inr : Fin z0 → XI ε z0) = 0 := by
    rw [mul_submatrix_id, hLL, Lpad_eq]
    ext i j
    simp [Matrix.mul_apply]
  have hc2 : (R₀.toCols₂ * LL * (x • P₁ + y • P₂)).submatrix id (Sum.inr : Fin z0 → XI ε z0) = 0 := by
    have e := congrArg (fun A => -(A.submatrix id (Sum.inr : Fin z0 → XI ε z0))) hc2'
    simp only [Matrix.submatrix_add, Pi.add_apply, hz, add_zero, Matrix.neg_mul, Matrix.submatrix_neg,
      Pi.neg_apply, neg_neg, Matrix.submatrix_zero, Pi.zero_apply, neg_zero] at e
    exact e
  have key : ∀ {c : Type} (W : Matrix (XI ε z0) c K),
      R₀.toCols₂ * Lt ε x y * W.submatrix Sum.inl id = R₀.toCols₂ * LL * W := fun W => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hLL, Lpad_mul]
  rw [Hpen, Matrix.mul_fromCols]
  have e1 : R₀.toCols₂ * Lt ε x y * (x • P₁ + y • P₂).submatrix Sum.inl Sum.inr = 0 := by
    rw [← hc2, ← key, Matrix.mul_assoc, Matrix.mul_assoc, mul_submatrix_id, mul_submatrix_id,
      Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp]
  have e2 : R₀.toCols₂ * Lt ε x y * (x • QQ₁ + y • QQ₂).submatrix Sum.inl id = 0 := by
    rw [key]
    rw [Matrix.neg_mul, neg_eq_zero] at hc1
    exact hc1
  rw [e1, e2, Matrix.fromCols_zero]

theorem card_YI_le : Fintype.card (YI ε) ≤ Fintype.card (Σ i, Fin (ε i + 1)) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact Finset.sum_le_sum fun i _ => Nat.le_succ _

/-- **`rank H(x, y) + rank R_b⁰ ≤ |S_right|`**. -/
theorem rank_Hpen_add_le [Fintype κ] (hε : ∀ i, 1 ≤ ε i)
    (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0) (x y : K) :
    (Hpen P₁ P₂ QQ₁ QQ₂ x y).rank + R₀.toCols₂.rank ≤ Fintype.card (Σ i, Fin (ε i + 1)) := by
  by_cases hxy : x ≠ 0 ∨ y ≠ 0
  · have h := rank_add_rank_le_of_mul_eq_zero _ _ (Rb_Lt_Hpen hRQ x y)
    rw [rank_mul_of_vecMul_inj _ _ (vecMul_inj_of _ fun u hu => vecMul_Lt_eq_zero hε hxy hu)] at h
    omega
  · simp only [not_or, not_not] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    have h0 : Hpen P₁ P₂ QQ₁ QQ₂ (0 : K) 0 = 0 := by
      ext i (j | j) <;> simp [Hpen]
    rw [h0, Matrix.rank_zero, zero_add]
    exact (Matrix.rank_le_card_width _).trans card_YI_le

end Row

end L23C6
end KDV
