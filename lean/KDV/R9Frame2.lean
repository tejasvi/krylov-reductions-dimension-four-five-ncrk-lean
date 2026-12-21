import KDV.R9Frame1

/-!
# The frame blocks at `r = 9`

For `B = (P, Q; R, 0)` and the operations `Xrf (X⁻¹) Δr Yr`, `Xcf X Δc Yc` (`R9Frame1`), the transformed matrix is
`(X⁻¹ P X + Δr R X + X⁻¹ Q Δc, X⁻¹ Q Yc; Yr R X, 0)` (`frame_mul`). The frame shape `IsR9Shape` of such a block
matrix is a list of identities between submatrices (`isR9Shape_fromBlocks`), and the submatrices of the factors
are read off directly (`Xi_B3`, `Xm_S1`, `Yr_R1`, `Yc_col4`, …). The clearing operations are
`Δr = (0; 0; −A₁ ω)` (rows `B₃`, by the row `R1`) and `Δc = (−(col4) W₁ | 0)` (columns `S₁`, by `col4`).
-/

namespace KDV
namespace R9
namespace FrameC

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- **The block product.** -/
theorem frame_mul {c b c₂ b₂ : ℕ} (A : Matrix RB (Fin 9) K) (Δ : Matrix RB (Fin c) K) (D : Matrix (RR c₂) (Fin c) K)
    (A' : Matrix (Fin 9) RB K) (Δ' : Matrix (Fin b) RB K) (D' : Matrix (Fin b) (QC b₂) K)
    (P : Matrix (Fin 9) (Fin 9) K) (Q : Matrix (Fin 9) (Fin b) K) (R : Matrix (Fin c) (Fin 9) K) :
    Xrf A Δ D * Matrix.fromBlocks P Q R 0 * Xcf A' Δ' D' =
      Matrix.fromBlocks (A * P * A' + Δ * R * A' + A * Q * Δ') (A * Q * D') (D * R * A') 0 := by
  rw [Xrf, Xcf, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_mul]

/-- **The frame shape of a block matrix** from identities between submatrices. -/
theorem isR9Shape_fromBlocks (d : R9Data K) {c₂ b₂ : ℕ} (t x y : K) (Pf : Matrix RB RB K)
    (Qf : Matrix RB (QC b₂) K) (Rf : Matrix (RR c₂) RB K)
    (h31 : Pf.submatrix (fun i : S3 => Sum.inr (Sum.inr i)) Sum.inl = 0)
    (h21 : Pf.submatrix (fun i : Fin 3 => Sum.inr (Sum.inl i)) Sum.inl = Syz.SEP.lin3 d.P21 t x y)
    (h32 : Pf.submatrix (fun i : S3 => Sum.inr (Sum.inr i)) (fun j : Fin 3 => Sum.inr (Sum.inl j)) =
      Syz.SEP.lin3 d.P32 t x y)
    (hq4 : Qf.submatrix (fun i : S3 => Sum.inr (Sum.inr i)) (fun _ : Fin 1 => Sum.inl 0) = d.Dp t x y)
    (hq5 : Qf.submatrix (fun i : Fin 3 => Sum.inr (Sum.inl i)) (fun _ : Fin 1 => Sum.inr (Sum.inl 0)) =
      Syz.SEP.lin3 d.v5 t x y)
    (hq53 : Qf.submatrix (fun i : S3 => Sum.inr (Sum.inr i)) (fun _ : Fin 1 => Sum.inr (Sum.inl 0)) = 0)
    (hqr : Qf.submatrix (fun i : Fin 3 ⊕ S3 => Sum.inr i) (fun k : Fin b₂ => Sum.inr (Sum.inr k)) = 0)
    (hr1 : Rf.submatrix (fun _ : Fin 1 => Sum.inl 0) Sum.inl = d.Ro t x y)
    (hr21 : Rf.submatrix (fun _ : Fin 1 => Sum.inr (Sum.inl 0)) Sum.inl = 0)
    (hr22 : Rf.submatrix (fun _ : Fin 1 => Sum.inr (Sum.inl 0)) (fun j : Fin 3 => Sum.inr (Sum.inl j)) =
      Syz.SEP.lin3 d.rt t x y)
    (hrr1 : Rf.submatrix (fun k : Fin c₂ => Sum.inr (Sum.inr k)) Sum.inl = 0)
    (hrr2 : Rf.submatrix (fun k : Fin c₂ => Sum.inr (Sum.inr k)) (fun j : Fin 3 => Sum.inr (Sum.inl j)) = 0) :
    IsR9Shape d t x y (Matrix.fromBlocks Pf Qf Rf 0) := by
  refine ⟨fun i j => congrFun (congrFun h31 i) j, fun i j => congrFun (congrFun h21 i) j,
    fun i j => congrFun (congrFun h32 i) j, fun i => congrFun (congrFun hq4 i) 0,
    fun i => congrFun (congrFun hq5 i) 0, fun i => congrFun (congrFun hq53 i) 0,
    fun i k => congrFun (congrFun hqr i) k, fun j => congrFun (congrFun hr1 0) j,
    fun j => congrFun (congrFun hr21 0) j, fun j => congrFun (congrFun hr22 0) j,
    fun k j => congrFun (congrFun hrr1 k) j, fun k j => congrFun (congrFun hrr2 k) j, fun i q => rfl⟩

/-! ### Submatrices -/

theorem sub_add {α β γ δ : Type} (M N : Matrix α β K) (f : γ → α) (g : δ → β) :
    (M + N).submatrix f g = M.submatrix f g + N.submatrix f g := rfl

theorem sub_mul3 {α β γ δ ε ζ : Type} [Fintype β] [Fintype γ] (M : Matrix α β K) (N : Matrix β γ K)
    (O : Matrix γ δ K) (f : ε → α) (g : ζ → δ) :
    (M * N * O).submatrix f g = M.submatrix f id * N * O.submatrix id g := by
  ext i j
  rfl

section Factors

variable {n p c d : ℕ}

theorem Xi_S1 (Λ : Matrix S3 (Fin n) K) (Z : Matrix (Fin 3) (Fin p) K) (Fr₂ : Matrix (Fin p) S3 K)
    (T₂ : Matrix (Fin p) (Fin n) K) : (Xi Λ Z Fr₂ T₂).submatrix Sum.inl id = Λ := rfl

theorem Xi_B2 (Λ : Matrix S3 (Fin n) K) (Z : Matrix (Fin 3) (Fin p) K) (Fr₂ : Matrix (Fin p) S3 K)
    (T₂ : Matrix (Fin p) (Fin n) K) : (Xi Λ Z Fr₂ T₂).submatrix (fun i : Fin 3 => Sum.inr (Sum.inl i)) id = Z * T₂ :=
  rfl

theorem Xi_B3 (Λ : Matrix S3 (Fin n) K) (Z : Matrix (Fin 3) (Fin p) K) (Fr₂ : Matrix (Fin p) S3 K)
    (T₂ : Matrix (Fin p) (Fin n) K) : (Xi Λ Z Fr₂ T₂).submatrix (fun i : S3 => Sum.inr (Sum.inr i)) id = Fr₂ᵀ * T₂ :=
  rfl

theorem Xi_S2 (Λ : Matrix S3 (Fin n) K) (Z : Matrix (Fin 3) (Fin p) K) (Fr₂ : Matrix (Fin p) S3 K)
    (T₂ : Matrix (Fin p) (Fin n) K) :
    (Xi Λ Z Fr₂ T₂).submatrix (fun i : Fin 3 ⊕ S3 => Sum.inr i) id = Matrix.fromRows (Z * T₂) (Fr₂ᵀ * T₂) := by
  ext i j
  rcases i with i | i <;> rfl

theorem Xm_S1 (Fr : Matrix (Fin n) S3 K) (E₂ : Matrix (Fin n) (Fin p) K) (N2 : Matrix (Fin p) (Fin 3) K)
    (N3 : Matrix (Fin p) S3 K) : (Xm Fr E₂ N2 N3).submatrix id Sum.inl = Fr := rfl

theorem Xm_B2 (Fr : Matrix (Fin n) S3 K) (E₂ : Matrix (Fin n) (Fin p) K) (N2 : Matrix (Fin p) (Fin 3) K)
    (N3 : Matrix (Fin p) S3 K) : (Xm Fr E₂ N2 N3).submatrix id (fun j : Fin 3 => Sum.inr (Sum.inl j)) = E₂ * N2 :=
  rfl

theorem Yr_R1 (ω : Matrix (Fin 1) (Fin c) K) (G₂ : Matrix (Fin p) (Fin 1) K) (G₁ : Matrix (Fin p) (Fin d) K)
    (T₂ : Matrix (Fin p) (Fin c) K) : (Yr ω G₂ G₁ T₂).submatrix (fun _ : Fin 1 => Sum.inl 0) id = ω := by
  ext i j
  fin_cases i
  rfl

theorem Yr_R2 (ω : Matrix (Fin 1) (Fin c) K) (G₂ : Matrix (Fin p) (Fin 1) K) (G₁ : Matrix (Fin p) (Fin d) K)
    (T₂ : Matrix (Fin p) (Fin c) K) :
    (Yr ω G₂ G₁ T₂).submatrix (fun _ : Fin 1 => Sum.inr (Sum.inl 0)) id = G₂ᵀ * T₂ := by
  ext i j
  fin_cases i
  rfl

theorem Yr_rest (ω : Matrix (Fin 1) (Fin c) K) (G₂ : Matrix (Fin p) (Fin 1) K) (G₁ : Matrix (Fin p) (Fin d) K)
    (T₂ : Matrix (Fin p) (Fin c) K) :
    (Yr ω G₂ G₁ T₂).submatrix (fun k : Fin d => Sum.inr (Sum.inr k)) id = G₁ᵀ * T₂ := rfl

theorem Yc_col4 {b q : ℕ} (G₂ : Matrix (Fin b) (Fin q) K) (W : Matrix (Fin q) (Fin q) K)
    (s4 s5 : Matrix (Fin q) (Fin 1) K) (G₁ : Matrix (Fin b) (Fin d) K) :
    (Yc G₂ W s4 s5 G₁).submatrix id (fun _ : Fin 1 => Sum.inl 0) = G₂ * W * s4 := by
  ext i j
  fin_cases j
  rfl

theorem Yc_col5 {b q : ℕ} (G₂ : Matrix (Fin b) (Fin q) K) (W : Matrix (Fin q) (Fin q) K)
    (s4 s5 : Matrix (Fin q) (Fin 1) K) (G₁ : Matrix (Fin b) (Fin d) K) :
    (Yc G₂ W s4 s5 G₁).submatrix id (fun _ : Fin 1 => Sum.inr (Sum.inl 0)) = G₂ * W * s5 := by
  ext i j
  fin_cases j
  rfl

theorem Yc_rest {b q : ℕ} (G₂ : Matrix (Fin b) (Fin q) K) (W : Matrix (Fin q) (Fin q) K)
    (s4 s5 : Matrix (Fin q) (Fin 1) K) (G₁ : Matrix (Fin b) (Fin d) K) :
    (Yc G₂ W s4 s5 G₁).submatrix id (fun k : Fin d => Sum.inr (Sum.inr k)) = G₁ := rfl

end Factors

/-! ### The clearing operations -/

/-- `Δr = (0; 0; −A₁ ω)`: subtract `A₁` times the row `R1` from the rows `B₃`. -/
def Dr {c : ℕ} (A₁ : Matrix S3 (Fin 1) K) (ω : Matrix (Fin 1) (Fin c) K) : Matrix RB (Fin c) K :=
  Matrix.fromRows (0 : Matrix S3 (Fin c) K) (Matrix.fromRows (0 : Matrix (Fin 3) (Fin c) K) (-(A₁ * ω)))

/-- `Δc = (−(col4) W₁ | 0)`: subtract `col4` times `W₁` from the columns `S₁`. -/
def Dc {b : ℕ} (v : Matrix (Fin b) (Fin 1) K) (W₁ : Matrix (Fin 1) S3 K) : Matrix (Fin b) RB K :=
  Matrix.fromCols (-(v * W₁)) (0 : Matrix (Fin b) (Fin 3 ⊕ S3) K)

theorem Dr_B3 {c : ℕ} (A₁ : Matrix S3 (Fin 1) K) (ω : Matrix (Fin 1) (Fin c) K) :
    (Dr A₁ ω).submatrix (fun i : S3 => Sum.inr (Sum.inr i)) id = -(A₁ * ω) := rfl

theorem Dr_B2 {c : ℕ} (A₁ : Matrix S3 (Fin 1) K) (ω : Matrix (Fin 1) (Fin c) K) :
    (Dr A₁ ω).submatrix (fun i : Fin 3 => Sum.inr (Sum.inl i)) id = 0 := rfl

theorem Dc_S1 {b : ℕ} (v : Matrix (Fin b) (Fin 1) K) (W₁ : Matrix (Fin 1) S3 K) :
    (Dc v W₁).submatrix id Sum.inl = -(v * W₁) := rfl

theorem Dc_B2 {b : ℕ} (v : Matrix (Fin b) (Fin 1) K) (W₁ : Matrix (Fin 1) S3 K) :
    (Dc v W₁).submatrix id (fun j : Fin 3 => Sum.inr (Sum.inl j)) = 0 := rfl

end FrameC
end R9
end KDV
