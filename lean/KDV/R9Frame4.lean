import KDV.R9Frame3

/-!
# The frame at `r = 9` from its data

`frame_of_data`: from the identities of Lemma 3.1(1), the lifts `b_j` (every member of `L` is
`t b₀ + x b₁ + y b₂ + s A`), the explicit data of both stages written in the coordinates `D₁` (of `(U, V)`),
`T_{2,C}` (of `K^c / C`), `(G₂', G₁')` (of `U₂`), the dual bases `(N₂ | N₃)`, `(Z; F_{r,2}ᵀ)` of `S₂`, the
decomposition `F_{r,2}ᵀ T₂ P F_r = D W₁ + A₁ R°`, and `r_top ≠ 0`, `v₅ ≠ 0`, the operations
`Xrf (X⁻¹) Δr Yr`, `Xcf X Δc Yc` (`R9Frame1`, `R9Frame2`) put `L` into the frame shape.
-/

namespace KDV
namespace R9
namespace FrameC

open Matrix Module MLNC

variable {K : Type} [Field K]

section Blocks

variable {c b : ℕ}

theorem tb11 (X : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K) (s : K) :
    (X + s • Matrix.fromBlocks 1 0 0 0).toBlocks₁₁ = X.toBlocks₁₁ + s • (1 : Matrix (Fin 9) (Fin 9) K) := by
  ext i j
  simp [Matrix.toBlocks₁₁]

theorem tb12 (X : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K) (s : K) :
    (X + s • Matrix.fromBlocks (1 : Matrix (Fin 9) (Fin 9) K) 0 0 0).toBlocks₁₂ = X.toBlocks₁₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂]

theorem tb21 (X : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K) (s : K) :
    (X + s • Matrix.fromBlocks (1 : Matrix (Fin 9) (Fin 9) K) 0 0 0).toBlocks₂₁ = X.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₂₁]

end Blocks

/-- **The frame from its data.** -/
theorem frame_of_data {c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin 9 → K)}
    (L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0)
    (hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0)
    (b₀ b₁ b₂ : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K) (hbL : ∀ t x y : K, t • b₀ + x • b₁ + y • b₂ ∈ L)
    (hpar : ∀ B ∈ L, ∃ t x y s : K, B = t • b₀ + x • b₁ + y • b₂ + s • Matrix.fromBlocks 1 0 0 0)
    (D₁ : Residual.Coords 9 b U V) (Fr : Matrix (Fin 9) S3 K) (Fl : Matrix S3 (Fin 9) K) (hFl : Fl * Fr = 1)
    (hE₁Fr : D₁.E₁ * (D₁.T₁ * Fr) = Fr) (hT₂Fr : D₁.T₂ * Fr = 0) (hFlE : Fr * Fl * D₁.E₁ = D₁.E₁)
    (Fr₂ : Matrix (Fin D₁.p') S3 K) (Z : Matrix (Fin 3) (Fin D₁.p') K) (N2 : Matrix (Fin D₁.p') (Fin 3) K)
    (N3 : Matrix (Fin D₁.p') S3 K) (hZN2 : Z * N2 = 1) (hZN3 : Z * N3 = 0) (hFN2 : Fr₂ᵀ * N2 = 0)
    (hFN3 : Fr₂ᵀ * N3 = 1) (hN : N2 * Z + N3 * Fr₂ᵀ = 1)
    (Fx : Matrix (Fin b) (Fin 1 ⊕ Fin 1) K) (P₁ P₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K)
    (B₁ B₂ : Matrix (Fin 1) (Fin 1) K)
    (hQid : ∀ t x y : K, (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * Fx = Fr * Syz.Qcirc P₁ P₂ t x y)
    (ω : Matrix (Fin 1) (Fin c) K)
    (hω : ∀ t x y : K, ω * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * Fr = Syz.Rcirc B₁ B₂ t x y)
    {pc : ℕ} (T₂c : Matrix (Fin pc) (Fin c) K) (E₂c : Matrix (Fin c) (Fin pc) K) (hTE : T₂c * E₂c = 1)
    (e : Matrix (Fin c) (Fin 1) K) (hωe : ω * e = 1) (hTe : T₂c * e = 0)
    (hRC : ∀ B ∈ L, T₂c * B.toBlocks₂₁ * Fr = 0)
    {d₂ : ℕ} (G₂' : Matrix (Fin pc) (Fin 1) K) (G₁' : Matrix (Fin pc) (Fin d₂) K) (H₂' : Matrix (Fin 1) (Fin pc) K)
    (H₁' : Matrix (Fin d₂) (Fin pc) K) (h22' : H₂' * G₂' = 1) (h12' : H₁' * G₂' = 0) (h21' : H₂' * G₁' = 0)
    (h11' : H₁' * G₁' = 1)
    (hU₂ : ∀ B ∈ L, ∃ M : Matrix S3 (Fin d₂) K, (T₂c * B.toBlocks₂₁ * D₁.E₂)ᵀ * G₁' = Fr₂ * M)
    (Fx₂ : Matrix (Fin pc) (Fin 1 ⊕ Fin 1) K) (g : Matrix (Fin 3) (Fin 3) K)
    (Pc₁ Pc₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) (Bd₁ Bd₂ : Matrix (Fin 1) (Fin 1) K)
    (hQid₂ : ∀ t x y : K, Fx₂ᵀ * T₂c * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂ =
      Syz.Ccirc Pc₁ Pc₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * Fr₂ᵀ)
    (W W' : Matrix (Fin D₁.q) (Fin D₁.q) K) (hW : W' * W = 1) (s4 s5 : Matrix (Fin D₁.q) (Fin 1) K)
    (h44 : s4ᵀ * s4 = 1) (h45 : s4ᵀ * s5 = 0) (h54 : s5ᵀ * s4 = 0) (h55 : s5ᵀ * s5 = 1)
    (hq4 : ∀ t x y : K, Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * W * s4) =
      Syz.Dcirc Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2))
    (hq5 : ∀ t x y : K, Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * W * s5) = 0)
    (hQU : ∀ B ∈ L, D₁.T₂ * B.toBlocks₁₂ * D₁.G₁ = 0)
    (W₁ : Matrix (Fin 1) S3 K) (A₁ : Matrix S3 (Fin 1) K)
    (hdec : ∀ t x y : K, Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr =
      Syz.Dcirc Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * W₁ + A₁ * Syz.Rcirc B₁ B₂ t x y)
    (hRQc : ∀ t x y : K, Syz.Rcirc B₁ B₂ t x y * Syz.Qcirc P₁ P₂ t x y = 0) (hg : IsUnit g.det)
    (hCD : ∀ t x y : K, Syz.Ccirc Pc₁ Pc₂ t x y * Syz.Dcirc Bd₁ Bd₂ t x y = 0)
    (hc : c = d₂ + 2) (hq : D₁.q = 2)
    (hrt : (fun j : Fin 3 => G₂'ᵀ * T₂c * (![b₀, b₁, b₂] j).toBlocks₂₁ * D₁.E₂ * N2) ≠ 0)
    (hv5 : (fun j : Fin 3 => Z * D₁.T₂ * (![b₀, b₁, b₂] j).toBlocks₁₂ * (D₁.G₂ * W * s5)) ≠ 0) :
    Nonempty (R9Frame L) := by
  -- the coordinates of the first nine rows
  set Λ : Matrix S3 (Fin 9) K := Fl * D₁.E₁ * D₁.T₁ with hΛ
  have hΛFr : Λ * Fr = 1 := by rw [hΛ, Matrix.mul_assoc, Matrix.mul_assoc, hE₁Fr, hFl]
  have hΛE : Λ * D₁.E₂ = 0 := by rw [hΛ, Matrix.mul_assoc, D₁.hT₁E₂, Matrix.mul_zero]
  have hXi : Xi Λ Z Fr₂ D₁.T₂ * Xm Fr D₁.E₂ N2 N3 = 1 :=
    Xi_mul_Xm hΛFr hΛE hT₂Fr D₁.hT₂E₂ hZN2 hZN3 hFN2 hFN3
  have hX : Fr * Λ + (D₁.E₂ * N2 * (Z * D₁.T₂) + D₁.E₂ * N3 * (Fr₂ᵀ * D₁.T₂)) = 1 := by
    calc Fr * Λ + (D₁.E₂ * N2 * (Z * D₁.T₂) + D₁.E₂ * N3 * (Fr₂ᵀ * D₁.T₂)) =
        Fr * Fl * D₁.E₁ * D₁.T₁ + D₁.E₂ * (N2 * Z + N3 * Fr₂ᵀ) * D₁.T₂ := by
          rw [hΛ]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hFlE, hN, Matrix.mul_one, D₁.hE]
  -- the linear blocks
  let rtf : Fin 3 → Matrix (Fin 1) (Fin 3) K := fun j => G₂'ᵀ * T₂c * (![b₀, b₁, b₂] j).toBlocks₂₁ * D₁.E₂ * N2
  let v5f : Fin 3 → Matrix (Fin 3) (Fin 1) K := fun j => Z * D₁.T₂ * (![b₀, b₁, b₂] j).toBlocks₁₂ * (D₁.G₂ * W * s5)
  let P21f : Fin 3 → Matrix (Fin 3) S3 K := fun j => Z * D₁.T₂ * (![b₀, b₁, b₂] j).toBlocks₁₁ * Fr -
    Z * D₁.T₂ * (![b₀, b₁, b₂] j).toBlocks₁₂ * (D₁.G₂ * W * s4) * W₁
  let P32f : Fin 3 → Matrix S3 (Fin 3) K := fun j => Fr₂ᵀ * D₁.T₂ * (![b₀, b₁, b₂] j).toBlocks₁₁ * D₁.E₂ * N2 -
    A₁ * (ω * (![b₀, b₁, b₂] j).toBlocks₂₁ * D₁.E₂ * N2)
  have a11 : ∀ X Y : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K, (X + Y).toBlocks₁₁ = X.toBlocks₁₁ + Y.toBlocks₁₁ :=
    fun _ _ => rfl
  have a12 : ∀ X Y : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K, (X + Y).toBlocks₁₂ = X.toBlocks₁₂ + Y.toBlocks₁₂ :=
    fun _ _ => rfl
  have a21 : ∀ X Y : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K, (X + Y).toBlocks₂₁ = X.toBlocks₂₁ + Y.toBlocks₂₁ :=
    fun _ _ => rfl
  have m11 : ∀ (a : K) (X : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K), (a • X).toBlocks₁₁ = a • X.toBlocks₁₁ :=
    fun _ _ => rfl
  have m12 : ∀ (a : K) (X : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K), (a • X).toBlocks₁₂ = a • X.toBlocks₁₂ :=
    fun _ _ => rfl
  have m21 : ∀ (a : K) (X : Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K), (a • X).toBlocks₂₁ = a • X.toBlocks₂₁ :=
    fun _ _ => rfl
  have lrt : ∀ t x y : K, Syz.SEP.lin3 rtf t x y =
      G₂'ᵀ * T₂c * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂ * N2 := fun t x y =>
    lin3_of_add_smul (fun X => G₂'ᵀ * T₂c * X.toBlocks₂₁ * D₁.E₂ * N2)
      (fun X Y => by simp only [a21, Matrix.mul_add, Matrix.add_mul])
      (fun a X => by simp only [m21, Matrix.mul_smul, Matrix.smul_mul]) b₀ b₁ b₂ t x y
  have lv5 : ∀ t x y : K, Syz.SEP.lin3 v5f t x y =
      Z * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * W * s5) := fun t x y =>
    lin3_of_add_smul (fun X => Z * D₁.T₂ * X.toBlocks₁₂ * (D₁.G₂ * W * s5))
      (fun X Y => by simp only [a12, Matrix.mul_add, Matrix.add_mul])
      (fun a X => by simp only [m12, Matrix.mul_smul, Matrix.smul_mul]) b₀ b₁ b₂ t x y
  have lP21 : ∀ t x y : K, Syz.SEP.lin3 P21f t x y =
      Z * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * Fr -
        Z * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₂ * (D₁.G₂ * W * s4) * W₁ := fun t x y =>
    lin3_of_add_smul (fun X => Z * D₁.T₂ * X.toBlocks₁₁ * Fr - Z * D₁.T₂ * X.toBlocks₁₂ * (D₁.G₂ * W * s4) * W₁)
      (fun X Y => by simp only [a11, a12, Matrix.mul_add, Matrix.add_mul]; abel)
      (fun a X => by simp only [m11, m12, Matrix.mul_smul, Matrix.smul_mul, smul_sub]) b₀ b₁ b₂ t x y
  have lP32 : ∀ t x y : K, Syz.SEP.lin3 P32f t x y =
      Fr₂ᵀ * D₁.T₂ * (t • b₀ + x • b₁ + y • b₂).toBlocks₁₁ * D₁.E₂ * N2 -
        A₁ * (ω * (t • b₀ + x • b₁ + y • b₂).toBlocks₂₁ * D₁.E₂ * N2) := fun t x y =>
    lin3_of_add_smul (fun X => Fr₂ᵀ * D₁.T₂ * X.toBlocks₁₁ * D₁.E₂ * N2 - A₁ * (ω * X.toBlocks₂₁ * D₁.E₂ * N2))
      (fun X Y => by simp only [a11, a21, Matrix.mul_add, Matrix.add_mul]; abel)
      (fun a X => by simp only [m11, m21, Matrix.mul_smul, Matrix.smul_mul, smul_sub]) b₀ b₁ b₂ t x y
  let d : R9Data K := ⟨P₁, P₂, B₁, B₂, g, Pc₁, Pc₂, Bd₁, Bd₂, rtf, v5f, P21f, P32f⟩
  -- the relations
  have hrel : d.Rel := by
    refine ⟨hRQc, hg, hCD, hrt, hv5, fun t x y => ?_, fun t x y => ?_, fun t x y => ?_⟩
    · show Syz.SEP.lin3 rtf t x y * Syz.SEP.lin3 v5f t x y = 0
      rw [lrt, lv5]
      exact rel_rv_aux hX G₂' T₂c _ _ _ (hRQ _ (hbL t x y)) (hRC _ (hbL t x y)) (hq5 t x y)
    · show Syz.SEP.lin3 rtf t x y * Syz.SEP.lin3 P21f t x y * Syz.Qcirc P₁ P₂ t x y = 0
      rw [lrt, lP21]
      exact rel_rPQ_aux hX G₂' T₂c _ _ _ Fx _ W₁ A₁ _ _ _ (hRQ _ (hbL t x y)) (hRPQ _ (hbL t x y))
        (hRC _ (hbL t x y)) (hQid t x y) (hdec t x y) (hq4 t x y) (hRQc t x y)
    · show Syz.Ccirc Pc₁ Pc₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) *
        Syz.SEP.lin3 P32f t x y * Syz.SEP.lin3 v5f t x y = 0
      rw [lP32, lv5]
      exact rel_CPv_aux hX D₁.E₁ D₁.T₁ Fl D₁.hE hFlE Fx₂ T₂c _ _ _ ω _ W₁ A₁ _ _ _ (hRQ _ (hbL t x y))
        (hRPQ _ (hbL t x y)) (hRC _ (hbL t x y)) (hω t x y) (hQid₂ t x y) (hdec t x y) (hCD _ _ _) (hq5 t x y)
  -- the operations
  have hYr : Yr ω G₂' G₁' T₂c * Yi ω e E₂c H₂' H₁' = 1 := Yr_mul_Yi hωe hTe hTE h22' h12' h21' h11'
  have hYc : Hc D₁.H₂ W' s4 s5 D₁.H₁ * Yc D₁.G₂ W s4 s5 D₁.G₁ = 1 :=
    Hc_mul_Yc hW D₁.hH₂G₂ D₁.hH₁G₂ D₁.hH₂G₁ D₁.hH₁G₁ h44 h45 h54 h55
  have hc9 : Fintype.card (Fin 9) = Fintype.card RB := by simp
  have hcc : Fintype.card (Fin c) = Fintype.card (RR d₂) := by simp; omega
  have hcb : Fintype.card (Fin b) = Fintype.card (QC (finrank K U)) := by
    have := D₁.hq
    simp
    omega
  let e9 : Fin 9 ≃ RB := Fintype.equivOfCardEq hc9
  let eR : Fin 9 ⊕ Fin c ≃ RB ⊕ RR d₂ := Equiv.sumCongr e9 (Fintype.equivOfCardEq hcc)
  let eC : Fin 9 ⊕ Fin b ≃ RB ⊕ QC (finrank K U) := Equiv.sumCongr e9 (Fintype.equivOfCardEq hcb)
  set XR := Xrf (Xi Λ Z Fr₂ D₁.T₂) (Dr A₁ ω) (Yr ω G₂' G₁' T₂c) with hXR
  set XC := Xcf (Xm Fr D₁.E₂ N2 N3) (Dc (D₁.G₂ * W * s4) W₁) (Yc D₁.G₂ W s4 s5 D₁.G₁) with hXC
  have hXRu : IsUnit (XR.submatrix eR id).det := by
    refine Matrix.isUnit_det_of_right_inverse (B := (Matrix.fromBlocks (Xm Fr D₁.E₂ N2 N3)
      (-(Xm Fr D₁.E₂ N2 N3 * Dr A₁ ω * Yi ω e E₂c H₂' H₁')) 0 (Yi ω e E₂c H₂' H₁')).submatrix id eR) ?_
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hXR, Xrf_mul_inv hXi hYr,
      Matrix.submatrix_one_equiv]
  have hXCu : IsUnit (XC.submatrix id eC).det := by
    refine Matrix.isUnit_det_of_left_inverse (B := (Matrix.fromBlocks (Xi Λ Z Fr₂ D₁.T₂) 0
      (-(Hc D₁.H₂ W' s4 s5 D₁.H₁ * Dc (D₁.G₂ * W * s4) W₁ * Xi Λ Z Fr₂ D₁.T₂))
      (Hc D₁.H₂ W' s4 s5 D₁.H₁)).submatrix eC id) ?_
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hXC, inv_mul_Xcf hXi hYc,
      Matrix.submatrix_one_equiv]
  refine ⟨⟨d, hrel, d₂, finrank K U, eR, eC, XR.submatrix eR id, XC.submatrix id eC, hXRu, hXCu, ?_⟩⟩
  intro B hB
  obtain ⟨t, x, y, s, rfl⟩ := hpar B hB
  refine ⟨t, x, y, ?_⟩
  set Bt := t • b₀ + x • b₁ + y • b₂ with hBt
  have hB0 : (Bt + s • Matrix.fromBlocks (1 : Matrix (Fin 9) (Fin 9) K) 0 0 0) =
      Matrix.fromBlocks (Bt.toBlocks₁₁ + s • 1) Bt.toBlocks₁₂ Bt.toBlocks₂₁ 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Bt + s • Matrix.fromBlocks (1 : Matrix (Fin 9) (Fin 9) K) 0 0 0)]
    rw [tb11, tb12, tb21, hS _ hB]
  rw [reindex_mul, hB0, hXR, hXC, frame_mul]
  have hBtL := hbL t x y
  have hωB : ω * Bt.toBlocks₂₁ * Fr = Syz.Rcirc B₁ B₂ t x y := hω t x y
  have hdecB : Fr₂ᵀ * D₁.T₂ * Bt.toBlocks₁₁ * Fr =
      Syz.Dcirc Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * W₁ +
        A₁ * Syz.Rcirc B₁ B₂ t x y := hdec t x y
  have hq4B : Fr₂ᵀ * D₁.T₂ * Bt.toBlocks₁₂ * (D₁.G₂ * W * s4) =
      Syz.Dcirc Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) := hq4 t x y
  have lP21B : Syz.SEP.lin3 P21f t x y =
      Z * D₁.T₂ * Bt.toBlocks₁₁ * Fr - Z * D₁.T₂ * Bt.toBlocks₁₂ * (D₁.G₂ * W * s4) * W₁ := lP21 t x y
  have lP32B : Syz.SEP.lin3 P32f t x y =
      Fr₂ᵀ * D₁.T₂ * Bt.toBlocks₁₁ * D₁.E₂ * N2 - A₁ * (ω * Bt.toBlocks₂₁ * D₁.E₂ * N2) := lP32 t x y
  have k1 : ∀ {ι γ : Type} (M : Matrix ι (Fin D₁.p') K) (O : Matrix (Fin 9) γ K),
      M * D₁.T₂ * (Bt.toBlocks₁₁ + s • 1) * O = M * D₁.T₂ * Bt.toBlocks₁₁ * O + s • (M * (D₁.T₂ * O)) := by
    intro ι γ M O
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  apply isR9Shape_fromBlocks
  · -- `P̃_{B₃,S₁} = 0`
    rw [sub_add, sub_add, sub_mul3, sub_mul3, sub_mul3, Xi_B3, Xm_S1, Dr_B3, Dc_S1]
    have e2 : -(A₁ * ω) * Bt.toBlocks₂₁ * Fr = -(A₁ * Syz.Rcirc B₁ B₂ t x y) := by
      rw [Matrix.neg_mul, Matrix.neg_mul, ← hωB]
      simp only [Matrix.mul_assoc]
    have e3 : Fr₂ᵀ * D₁.T₂ * Bt.toBlocks₁₂ * -(D₁.G₂ * W * s4 * W₁) =
        -(Syz.Dcirc Bd₁ Bd₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1) (Syz.pc g t x y 2) * W₁) := by
      rw [Matrix.mul_neg, ← hq4B]
      simp only [Matrix.mul_assoc]
    rw [k1, hT₂Fr, Matrix.mul_zero, smul_zero, add_zero, hdecB, e2, e3]
    abel
  · -- `P̃_{B₂,S₁}`
    rw [sub_add, sub_add, sub_mul3, sub_mul3, sub_mul3, Xi_B2, Xm_S1, Dr_B2, Dc_S1]
    show _ = Syz.SEP.lin3 P21f t x y
    have f3 : Z * D₁.T₂ * Bt.toBlocks₁₂ * -(D₁.G₂ * W * s4 * W₁) =
        -(Z * D₁.T₂ * Bt.toBlocks₁₂ * (D₁.G₂ * W * s4) * W₁) := by
      rw [Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    rw [lP21B, k1, hT₂Fr, Matrix.mul_zero, smul_zero, add_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero, f3,
      ← sub_eq_add_neg]
  · -- `P̃_{B₃,B₂}`
    rw [sub_add, sub_add, sub_mul3, sub_mul3, sub_mul3, Xi_B3, Xm_B2, Dr_B3, Dc_B2]
    show _ = Syz.SEP.lin3 P32f t x y
    have e1 : Fr₂ᵀ * D₁.T₂ * (s • (1 : Matrix (Fin 9) (Fin 9) K)) * (D₁.E₂ * N2) = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc Fr₂ᵀ, ← Matrix.mul_assoc D₁.T₂,
        D₁.hT₂E₂, Matrix.one_mul, hFN2, smul_zero]
    rw [lP32B, Matrix.mul_add, Matrix.add_mul, e1, add_zero, Matrix.mul_zero, add_zero, Matrix.neg_mul,
      Matrix.neg_mul, ← sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  · -- `col4 = D` on `B₃`
    rw [sub_mul3, Xi_B3, Yc_col4]
    exact hq4 t x y
  · -- `col5 = v₅` on `B₂`
    rw [sub_mul3, Xi_B2, Yc_col5]
    exact (lv5 t x y).symm
  · -- `col5 = 0` on `B₃`
    rw [sub_mul3, Xi_B3, Yc_col5]
    exact hq5 t x y
  · -- the rest of `Q` on `B₂ ⊔ B₃`
    rw [sub_mul3, Xi_S2, Yc_rest, Matrix.fromRows_mul, Matrix.fromRows_mul]
    have e1 : D₁.T₂ * Bt.toBlocks₁₂ * D₁.G₁ = 0 := hQU _ hBtL
    rw [Matrix.mul_assoc Z, Matrix.mul_assoc Fr₂ᵀ, Matrix.mul_assoc Z, Matrix.mul_assoc Fr₂ᵀ, e1,
      Matrix.mul_zero, Matrix.mul_zero, Matrix.fromRows_zero]
  · -- row `R1 = R°` on `S₁`
    rw [sub_mul3, Yr_R1, Xm_S1]
    exact hω t x y
  · -- row `R2 = 0` on `S₁`
    rw [sub_mul3, Yr_R2, Xm_S1]
    calc G₂'ᵀ * T₂c * Bt.toBlocks₂₁ * Fr = G₂'ᵀ * (T₂c * Bt.toBlocks₂₁ * Fr) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRC _ hBtL, Matrix.mul_zero]
  · -- row `R2 = r_top` on `B₂`
    rw [sub_mul3, Yr_R2, Xm_B2]
    show _ = Syz.SEP.lin3 rtf t x y
    rw [lrt, ← hBt]
    simp only [Matrix.mul_assoc]
  · -- the rest of `R` on `S₁`
    rw [sub_mul3, Yr_rest, Xm_S1]
    calc G₁'ᵀ * T₂c * Bt.toBlocks₂₁ * Fr = G₁'ᵀ * (T₂c * Bt.toBlocks₂₁ * Fr) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRC _ hBtL, Matrix.mul_zero]
  · -- the rest of `R` on `B₂`
    rw [sub_mul3, Yr_rest, Xm_B2]
    obtain ⟨M, hM⟩ := hU₂ _ hBtL
    have e1 : G₁'ᵀ * (T₂c * Bt.toBlocks₂₁ * D₁.E₂) = Mᵀ * Fr₂ᵀ := by
      rw [← Matrix.transpose_transpose (T₂c * Bt.toBlocks₂₁ * D₁.E₂), ← Matrix.transpose_mul, hM,
        Matrix.transpose_mul]
    calc G₁'ᵀ * T₂c * Bt.toBlocks₂₁ * (D₁.E₂ * N2) = G₁'ᵀ * (T₂c * Bt.toBlocks₂₁ * D₁.E₂) * N2 := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [e1, Matrix.mul_assoc, hFN2, Matrix.mul_zero]

end FrameC
end R9
end KDV
