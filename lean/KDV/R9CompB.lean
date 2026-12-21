import KDV.R9CompA
import KDV.SpecR9

/-!
# Elementary transforms for the compressions at `r = 9`

* `blk G`: the change of basis `G` on the middle block `β` of `(α ⊕ (β ⊕ γ)) ⊕ κ` (identity elsewhere), with its
  entries on the left (`blk_mul_*`) and on the right (`mul_blk_*`), and `blk G * blk Gi = 1` when `G * Gi = 1`.
* `addRow src coef = 1 + rowN src coef` adds `coef i` times row `src` to row `i`, and `addCol src coef` adds
  `coef j` times column `src` to column `j`; they are invertible when `coef src = 0`, and `big_apply` gives the
  entries of `addRow sR cR * Z * addCol sC cC`.
* `conj`: the data after the change of basis `G` of `B₂` (`r_top Gi`, `G v₅`, `G P̃_{B₂,S₁}`, `P̃_{B₃,B₂} Gi`);
  `shape_conj`: `blk G * M * blk Gi` has the frame shape for the conjugated data.
* `hasComp_frame`: a cover of the transformed frame members gives a compression of `L`; `hasComp_branch`: the same
  for the transform of one branch; `ncrkB_le_of_hasComp`.
-/

namespace KDV
namespace R9Comp

open Matrix Module MLNC R9

variable {K : Type} [Field K]

/-! ### Changes of basis of the middle block -/

/-- The change of basis `G` on `β` in `(α ⊕ (β ⊕ γ)) ⊕ κ`. -/
def blk {α β γ κ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq κ] (G : Matrix β β K) :
    Matrix ((α ⊕ (β ⊕ γ)) ⊕ κ) ((α ⊕ (β ⊕ γ)) ⊕ κ) K :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks G 0 0 1)) 0 0 1

section blk

variable {α β γ κ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq κ]

theorem blk_mul_blk {G Gi : Matrix β β K} (h : G * Gi = 1) :
    (blk (α := α) (γ := γ) (κ := κ) G) * blk Gi = 1 := by
  simp only [blk, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h,
    Matrix.fromBlocks_one]

variable {n : Type} (G : Matrix β β K)

@[simp] theorem blk_mul_a (Y : Matrix ((α ⊕ (β ⊕ γ)) ⊕ κ) n K) (s : α) (j : n) :
    (blk (α := α) (γ := γ) (κ := κ) G * Y) (Sum.inl (Sum.inl s)) j = Y (Sum.inl (Sum.inl s)) j := by
  simp [blk, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

@[simp] theorem blk_mul_b (Y : Matrix ((α ⊕ (β ⊕ γ)) ⊕ κ) n K) (a : β) (j : n) :
    (blk (α := α) (γ := γ) (κ := κ) G * Y) (Sum.inl (Sum.inr (Sum.inl a))) j =
      ∑ b, G a b * Y (Sum.inl (Sum.inr (Sum.inl b))) j := by
  simp [blk, Matrix.mul_apply, Fintype.sum_sum_type]

@[simp] theorem blk_mul_c (Y : Matrix ((α ⊕ (β ⊕ γ)) ⊕ κ) n K) (s : γ) (j : n) :
    (blk (α := α) (γ := γ) (κ := κ) G * Y) (Sum.inl (Sum.inr (Sum.inr s))) j =
      Y (Sum.inl (Sum.inr (Sum.inr s))) j := by
  simp [blk, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

@[simp] theorem blk_mul_k (Y : Matrix ((α ⊕ (β ⊕ γ)) ⊕ κ) n K) (r : κ) (j : n) :
    (blk (α := α) (γ := γ) (κ := κ) G * Y) (Sum.inr r) j = Y (Sum.inr r) j := by
  simp [blk, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

@[simp] theorem mul_blk_a (Y : Matrix n ((α ⊕ (β ⊕ γ)) ⊕ κ) K) (i : n) (s : α) :
    (Y * blk (α := α) (γ := γ) (κ := κ) G) i (Sum.inl (Sum.inl s)) = Y i (Sum.inl (Sum.inl s)) := by
  simp [blk, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

@[simp] theorem mul_blk_b (Y : Matrix n ((α ⊕ (β ⊕ γ)) ⊕ κ) K) (i : n) (b : β) :
    (Y * blk (α := α) (γ := γ) (κ := κ) G) i (Sum.inl (Sum.inr (Sum.inl b))) =
      ∑ a, Y i (Sum.inl (Sum.inr (Sum.inl a))) * G a b := by
  simp [blk, Matrix.mul_apply, Fintype.sum_sum_type]

@[simp] theorem mul_blk_c (Y : Matrix n ((α ⊕ (β ⊕ γ)) ⊕ κ) K) (i : n) (s : γ) :
    (Y * blk (α := α) (γ := γ) (κ := κ) G) i (Sum.inl (Sum.inr (Sum.inr s))) =
      Y i (Sum.inl (Sum.inr (Sum.inr s))) := by
  simp [blk, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

@[simp] theorem mul_blk_k (Y : Matrix n ((α ⊕ (β ⊕ γ)) ⊕ κ) K) (i : n) (r : κ) :
    (Y * blk (α := α) (γ := γ) (κ := κ) G) i (Sum.inr r) = Y i (Sum.inr r) := by
  simp [blk, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

end blk

/-! ### Adding multiples of one row or column -/

/-- `rowN src coef`: `(rowN src coef * Y) i = coef i • Y src`. -/
def rowN {ι : Type} [DecidableEq ι] (src : ι) (coef : ι → K) : Matrix ι ι K :=
  Matrix.of fun i k => if k = src then coef i else 0

/-- `colN src coef`: `(Y * colN src coef) · j = coef j • Y · src`. -/
def colN {ι : Type} [DecidableEq ι] (src : ι) (coef : ι → K) : Matrix ι ι K :=
  Matrix.of fun k j => if k = src then coef j else 0

/-- Adding `coef i` times row `src` to each row `i`. -/
def addRow {ι : Type} [DecidableEq ι] (src : ι) (coef : ι → K) : Matrix ι ι K := 1 + rowN src coef

/-- The inverse of `addRow src coef` when `coef src = 0`. -/
def subRow {ι : Type} [DecidableEq ι] (src : ι) (coef : ι → K) : Matrix ι ι K := 1 - rowN src coef

/-- Adding `coef j` times column `src` to each column `j`. -/
def addCol {ι : Type} [DecidableEq ι] (src : ι) (coef : ι → K) : Matrix ι ι K := 1 + colN src coef

/-- The inverse of `addCol src coef` when `coef src = 0`. -/
def subCol {ι : Type} [DecidableEq ι] (src : ι) (coef : ι → K) : Matrix ι ι K := 1 - colN src coef

theorem rowN_mul_apply {ι n : Type} [Fintype ι] [DecidableEq ι] (src : ι) (coef : ι → K) (Y : Matrix ι n K)
    (i : ι) (j : n) : (rowN src coef * Y) i j = coef i * Y src j := by
  simp [rowN, Matrix.mul_apply]

theorem mul_colN_apply {m ι : Type} [Fintype ι] [DecidableEq ι] (src : ι) (coef : ι → K) (Y : Matrix m ι K)
    (i : m) (j : ι) : (Y * colN src coef) i j = Y i src * coef j := by
  simp [colN, Matrix.mul_apply]

theorem rowN_sq {ι : Type} [Fintype ι] [DecidableEq ι] (src : ι) (coef : ι → K) (h : coef src = 0) :
    rowN src coef * rowN src coef = 0 := by
  ext i j
  rw [rowN_mul_apply]
  simp [rowN, h]

theorem colN_sq {ι : Type} [Fintype ι] [DecidableEq ι] (src : ι) (coef : ι → K) (h : coef src = 0) :
    colN src coef * colN src coef = 0 := by
  ext i j
  rw [mul_colN_apply]
  simp [colN, h]

theorem subRow_mul_addRow {ι : Type} [Fintype ι] [DecidableEq ι] (src : ι) (coef : ι → K) (h : coef src = 0) :
    subRow src coef * addRow src coef = 1 :=
  inv_mul_of_sq_zero _ (rowN_sq src coef h)

theorem addCol_mul_subCol {ι : Type} [Fintype ι] [DecidableEq ι] (src : ι) (coef : ι → K) (h : coef src = 0) :
    addCol src coef * subCol src coef = 1 :=
  mul_inv_of_sq_zero _ (colN_sq src coef h)

/-- The entries of `addRow sR cR * Z * addCol sC cC`. -/
theorem big_apply {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (sR : m) (cR : m → K)
    (sC : n) (cC : n → K) (Z : Matrix m n K) (i : m) (j : n) :
    (addRow sR cR * Z * addCol sC cC) i j = Z i j + Z i sC * cC j + cR i * (Z sR j + Z sR sC * cC j) := by
  simp only [addRow, addCol, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
    mul_colN_apply, rowN_mul_apply]
  ring

theorem mul4_eq {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m m K) (M : Matrix m n K)
    (C D : Matrix n n K) : A * B * M * (C * D) = A * (B * M * C) * D := by
  simp only [Matrix.mul_assoc]

/-! ### The conjugated data and the frame shape -/

theorem lin3_mul_left {m n p : Type} [Fintype n] (G : Matrix m n K) (X : Fin 3 → Matrix n p K) (t x y : K) :
    Syz.SEP.lin3 (fun i => G * X i) t x y = G * Syz.SEP.lin3 X t x y := by
  simp only [Syz.SEP.lin3, Matrix.mul_add, Matrix.mul_smul]

theorem lin3_mul_right {m n p : Type} [Fintype n] (X : Fin 3 → Matrix m n K) (G : Matrix n p K) (t x y : K) :
    Syz.SEP.lin3 (fun i => X i * G) t x y = Syz.SEP.lin3 X t x y * G := by
  simp only [Syz.SEP.lin3, Matrix.add_mul, Matrix.smul_mul]

/-- The data after the change of basis `G` of `B₂`. -/
def conj (d : R9Data K) (G Gi : Matrix (Fin 3) (Fin 3) K) : R9Data K :=
  { d with
    rt := fun i => d.rt i * Gi
    v5 := fun i => G * d.v5 i
    P21 := fun i => G * d.P21 i
    P32 := fun i => d.P32 i * Gi }

section conj

variable (d : R9Data K) (G Gi : Matrix (Fin 3) (Fin 3) K) (t x y : K)

theorem lin3_conj_P21 : Syz.SEP.lin3 (conj d G Gi).P21 t x y = G * Syz.SEP.lin3 d.P21 t x y :=
  lin3_mul_left _ _ _ _ _

theorem lin3_conj_P32 : Syz.SEP.lin3 (conj d G Gi).P32 t x y = Syz.SEP.lin3 d.P32 t x y * Gi :=
  lin3_mul_right _ _ _ _ _

theorem lin3_conj_v5 : Syz.SEP.lin3 (conj d G Gi).v5 t x y = G * Syz.SEP.lin3 d.v5 t x y :=
  lin3_mul_left _ _ _ _ _

theorem lin3_conj_rt : Syz.SEP.lin3 (conj d G Gi).rt t x y = Syz.SEP.lin3 d.rt t x y * Gi :=
  lin3_mul_right _ _ _ _ _

theorem conj_Ro : (conj d G Gi).Ro t x y = d.Ro t x y := rfl

theorem conj_Dp : (conj d G Gi).Dp t x y = d.Dp t x y := rfl

end conj

/-- **The frame shape after the change of basis of `B₂`.** -/
theorem shape_conj (d : R9Data K) {c₂ b₂ : ℕ} (G Gi : Matrix (Fin 3) (Fin 3) K) (t x y : K)
    (M : Matrix (RB ⊕ RR c₂) (RB ⊕ QC b₂) K) (hs : IsR9Shape d t x y M) :
    IsR9Shape (conj d G Gi) t x y
      ((blk G : Matrix (RB ⊕ RR c₂) (RB ⊕ RR c₂) K) * M * (blk Gi : Matrix (RB ⊕ QC b₂) (RB ⊕ QC b₂) K)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i k => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_, fun k j => ?_, fun k j => ?_, fun i q => ?_⟩
  · simp only [mul_blk_a, blk_mul_c]
    exact h1 i j
  · simp only [mul_blk_a, blk_mul_b, h2]
    rw [lin3_conj_P21, Matrix.mul_apply]
  · simp only [mul_blk_b, blk_mul_c, h3]
    rw [lin3_conj_P32, Matrix.mul_apply]
  · simp only [mul_blk_k, blk_mul_c]
    exact h4 i
  · simp only [mul_blk_k, blk_mul_b, h5]
    rw [lin3_conj_v5, Matrix.mul_apply]
  · simp only [mul_blk_k, blk_mul_c]
    exact h6 i
  · rcases i with a | s
    · simp only [mul_blk_k, blk_mul_b, h7, mul_zero, Finset.sum_const_zero]
    · simp only [mul_blk_k, blk_mul_c]
      exact h7 (Sum.inr s) k
  · simp only [mul_blk_a, blk_mul_k]
    exact h8 j
  · simp only [mul_blk_a, blk_mul_k]
    exact h9 j
  · simp only [mul_blk_b, blk_mul_k, h10]
    rw [lin3_conj_rt, Matrix.mul_apply]
  · simp only [mul_blk_a, blk_mul_k]
    exact h11 k j
  · simp only [mul_blk_b, blk_mul_k, h12, zero_mul, Finset.sum_const_zero]
  · simp only [mul_blk_k, blk_mul_k]
    exact h13 i q

/-! ### Back to `L` -/

/-- **A cover of the transformed frame members gives a compression of `L`.** -/
theorem hasComp_frame {c b : ℕ} {L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)} (F : R9Frame L)
    (P Pl : Matrix (RB ⊕ RR F.c₂) (RB ⊕ RR F.c₂) K) (Q Qr : Matrix (RB ⊕ QC F.b₂) (RB ⊕ QC F.b₂) K)
    (hP : Pl * P = Matrix.diagonal fun _ => 1) (hQ : Q * Qr = Matrix.diagonal fun _ => 1)
    (Rs : Finset (RB ⊕ RR F.c₂)) (Cs : Finset (RB ⊕ QC F.b₂))
    (h : ∀ (t x y : K) (M : Matrix (RB ⊕ RR F.c₂) (RB ⊕ QC F.b₂) K), IsR9Shape F.d t x y M →
      ∀ i ∉ Rs, ∀ j ∉ Cs, (P * M * Q) i j = 0) :
    Popcount.HasComp (L : Set (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)) (Rs.card + Cs.card) := by
  have h1 : Popcount.HasComp ((fun B : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K =>
      (F.Xr * B * F.Xc).reindex F.eR F.eC) '' (L : Set _)) (Rs.card + Cs.card) :=
    hasComp_cover_of_mul _ P Q Pl Qr (hP.trans Matrix.diagonal_one) (hQ.trans Matrix.diagonal_one) Rs Cs (by
      rintro _ ⟨B, hB, rfl⟩ i hi j hj
      obtain ⟨t, x, y, hs⟩ := F.shape B hB
      exact h t x y _ hs i hi j hj)
  have h2 : Popcount.HasComp ((fun B : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K => F.Xr * B * F.Xc) ''
      (L : Set _)) (Rs.card + Cs.card) := by
    refine Residual.hasComp_of_reindex F.eR F.eC _ ?_
    rw [Set.image_image]
    exact h1
  refine Popcount.HasComp.of_mul F.Xr F.Xc F.Xr⁻¹ F.Xc⁻¹ (Matrix.nonsing_inv_mul _ F.hXr)
    (Matrix.mul_nonsing_inv _ F.hXc) ?_ h2
  intro B hB
  exact ⟨B, hB, rfl⟩

/-- **One branch**: after the change of basis `G` of `B₂` (`Gi * G = 1`), adding `cR i` times row `sR` to each row
`i` and `cC j` times column `sC` to each column `j` (`cR sR = 0`, `cC sC = 0`), if the transformed members vanish
outside the rows `Rs` and the columns `Cs`, then `L` has a compression of size `|Rs| + |Cs|`. -/
theorem hasComp_branch {c b : ℕ} {L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)} (F : R9Frame L)
    (G Gi : Matrix (Fin 3) (Fin 3) K) (hGi : Gi * G = 1) (sR : RB ⊕ RR F.c₂) (cR : RB ⊕ RR F.c₂ → K)
    (sC : RB ⊕ QC F.b₂) (cC : RB ⊕ QC F.b₂ → K) (hcR : cR sR = 0) (hcC : cC sC = 0)
    (Rs : Finset (RB ⊕ RR F.c₂)) (Cs : Finset (RB ⊕ QC F.b₂))
    (h : ∀ (t x y : K) (Z : Matrix (RB ⊕ RR F.c₂) (RB ⊕ QC F.b₂) K), IsR9Shape (conj F.d G Gi) t x y Z →
      ∀ i ∉ Rs, ∀ j ∉ Cs, Z i j + Z i sC * cC j + cR i * (Z sR j + Z sR sC * cC j) = 0) :
    Popcount.HasComp (L : Set (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)) (Rs.card + Cs.card) := by
  have hP := (mul_left_inv_comp (blk_mul_blk (α := S3) (γ := S3) (κ := RR F.c₂) hGi)
    (subRow_mul_addRow sR cR hcR)).trans Matrix.diagonal_one.symm
  have hQ := (mul_right_inv_comp (blk_mul_blk (α := S3) (γ := S3) (κ := QC F.b₂) hGi)
    (addCol_mul_subCol sC cC hcC)).trans Matrix.diagonal_one.symm
  refine hasComp_frame F _ _ _ _ hP hQ Rs Cs ?_
  intro t x y M hs i hi j hj
  rw [mul4_eq, big_apply]
  exact h t x y _ (shape_conj F.d G Gi t x y M hs) i hi j hj

/-- `ncrk(L) ≤ k` from a compression of size `k`. -/
theorem ncrkB_le_of_hasComp {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) {k : ℕ}
    (h : Popcount.HasComp (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) k) : EightFifths.ncrkB L ≤ k := by
  apply Popcount.ncrk_le_of_hasComp
  refine Residual.hasComp_of_reindex finSumFinEquiv.symm finSumFinEquiv.symm _ ?_
  have hrr : ∀ M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K,
      Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (Matrix.reindex finSumFinEquiv finSumFinEquiv M) =
        M := fun M => by
    ext i j
    simp
  rw [Set.image_image]
  simp only [hrr, Set.image_id']
  exact h

end R9Comp
end KDV
