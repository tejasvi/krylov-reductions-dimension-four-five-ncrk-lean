import KDV.StageXA
import KDV.KrylovNF

/-!
# The explicit stage data (`explicit_of`)

For a normalization `N` of `W` and a terminal configuration `T` with `ε ≡ 1`, `z₀ = 0` and `R₀ ΞY` of full column
rank (`R_i = Ψ(w_i)`), the bases `F_x = F_b|_{X-columns}` and `F_r' = F_r` reordered (`colX`, `rowY`) satisfy
`Q(t w₀ + x w₁ + y w₂) F_x = F_r' Q°(t, x, y)`. Completing `R₀ ΞY` to a basis (`S₁ R₀ ΞY = 1`, `S₂ R₀ ΞY = 0`) gives
`Wr = (S₁; S₂)` with `Wr R(t w₀ + x w₁ + y w₂) F_r' = (R°(t, x, y); 0)`: by the coefficient extraction
(`StageF.coeffs`), `R (ΞX; 0) = −R₀ ΞY (x L_x + y L_y)`, and the rows killing `R₀ ΞY` kill `R₁ ΞY` and `R₂ ΞY`.
-/

namespace KDV
namespace StageN

open Matrix Module MLNC Krylov

variable {K : Type} [Field K]

theorem submatrix_rows_cancel {l m n o : Type} [Fintype n] (A : Matrix l n K) (B : Matrix n o K) (e : m ≃ l) :
    (A.submatrix e id * B).submatrix e.symm id = A * B := by
  rw [← sub_rows_mul, Matrix.submatrix_submatrix]
  simp

theorem range_submatrix_cols {m n n' : Type} [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (M : Matrix m n K) (σ : n' ≃ n) : LinearMap.range (M.submatrix id σ).mulVecLin = LinearMap.range M.mulVecLin := by
  have h1 : M.submatrix id σ = M * (1 : Matrix n n K).submatrix id σ := by
    rw [← sub_cols_mul, Matrix.mul_one]
  have h2 : M = M.submatrix id σ * (1 : Matrix n' n' K).submatrix id σ.symm := by
    rw [← sub_cols_mul, Matrix.mul_one, Matrix.submatrix_submatrix]
    simp
  apply le_antisymm
  · rw [h1, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · conv_lhs => rw [h2]
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

namespace Norm

variable {ρ β γ : ℕ} {W : Submodule K (Pr K ρ β γ)} (N : Norm W) (T : KrylovTerminal N.setup)

/-- **The explicit terminal data** when `ε ≡ 1`, `z₀ = 0` and `R₀ ΞY` has full column rank. -/
theorem explicit_of [Infinite K] (hRQ : ∀ w ∈ W, w.2 * w.1 = 0) (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0)
    (hε1 : ∀ i, T.ε i = 1) (hz0 : T.z0 = 0)
    (hrk : (N.Ψ N.w₀ * T.ΞY).rank = Fintype.card (Σ i, Fin (T.ε i)))
    (hli3 : LinearIndependent K ![N.w₀, N.w₁, N.w₂]) :
    Syz.StageExplicit W (Fintype.card (Σ i, Fin (T.ε i))) (LinearMap.range (N.Fb T).mulVecLin)
      (LinearMap.range (N.Fr T).mulVecLin) := by
  set n := Fintype.card (Σ i, Fin (T.ε i)) with hn_def
  have hn : T.k = n := (card_Y hε1).symm
  let e : Fin T.k ≃ Fin n := finCongr hn
  let eX : Fin n ⊕ Fin n ≃ (Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0 := Equiv.ofBijective _ (colX_bijective hε1 hz0 e)
  let eY : Fin n ≃ Σ i, Fin (T.ε i) := Equiv.ofBijective _ (rowY_bijective hε1 e)
  let σ := Equiv.sumCongr eX eY
  -- the `R`-side
  obtain ⟨hc0, hc1, hc2, hcv⟩ := StageF.coeffs N.setup T _ _ _ (N.hR hRQ)
  set F₀ := N.Ψ N.w₀ * T.ΞY with hF₀
  have hinj : Function.Injective F₀.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have h1 := LinearMap.finrank_range_add_finrank_ker F₀.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 : F₀.rank = finrank K (LinearMap.range F₀.mulVecLin) := rfl
    omega
  obtain ⟨SF, hSF⟩ := Residual.exists_leftInv_of_injective F₀ hinj
  obtain ⟨p', F₂, S₁, S₂, -, h11, h12, h21, h22, hcard⟩ := Residual.extend_basis F₀ hSF
  have hγ : n + p' = γ := by
    rw [Fintype.card_fin] at hcard
    exact hcard
  let eW : Fin γ ≃ Fin n ⊕ Fin p' := (finCongr hγ.symm).trans finSumFinEquiv.symm
  have hS₂R : ∀ M : Matrix (Fin γ) (Σ i, Fin (T.ε i)) K, (∀ v : Fin γ → K, v ᵥ* F₀ = 0 → v ᵥ* M = 0) →
      S₂ * M = 0 := by
    intro M hM
    refine Matrix.ext fun a b => ?_
    have hv : S₂ a ᵥ* F₀ = 0 := funext fun b' => congrFun (congrFun h21 a) b'
    exact congrFun (hM (S₂ a) hv) b
  have hS₂1 : S₂ * (N.Ψ N.w₁ * T.ΞY) = 0 := hS₂R _ fun v hv => (hcv v hv).1
  have hS₂2 : S₂ * (N.Ψ N.w₂ * T.ΞY) = 0 := hS₂R _ fun v hv => (hcv v hv).2
  -- `R(t, x, y) Ξ`
  have hG : ∀ t x y : K, (t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T =
      Matrix.fromCols (-(F₀ * (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0)))
        (t • F₀ + x • (N.Ψ N.w₁ * T.ΞY) + y • (N.Ψ N.w₂ * T.ΞY)) := by
    intro t x y
    rw [StageF.Xi, Matrix.mul_fromCols]
    congr 1
    · rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hc0, hc1, hc2]
      simp only [smul_zero, zero_add, Matrix.mul_add, Matrix.mul_smul, smul_neg, neg_add]
    · rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  have hS₁G : ∀ t x y : K, S₁ * ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T) =
      Matrix.fromCols (-(x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0))
        (t • 1 + x • (S₁ * (N.Ψ N.w₁ * T.ΞY)) + y • (S₁ * (N.Ψ N.w₂ * T.ΞY))) := by
    intro t x y
    rw [hG, Matrix.mul_fromCols, Matrix.mul_neg, ← Matrix.mul_assoc, h11, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, h11]
  have hS₂G : ∀ t x y : K, S₂ * ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T) = 0 := by
    intro t x y
    rw [hG, Matrix.mul_fromCols, Matrix.mul_neg, ← Matrix.mul_assoc, h21, Matrix.zero_mul, neg_zero,
      Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, h21, hS₂1, hS₂2]
    simp
  have hfr : ∀ t x y : K, (t • N.w₀ + x • N.w₁ + y • N.w₂).2 * (N.Fr T).submatrix id (Equiv.sumCongr eX eY) =
      ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T).submatrix id (Equiv.sumCongr eX eY) := by
    intro t x y
    rw [← sub_cols_mul, N.snd_mul_Fr T, N.Ψ_lin]
  -- `Wr`
  set Wr : Matrix (Fin γ) (Fin γ) K := (Matrix.fromRows (S₁.submatrix eY id) S₂).submatrix eW id with hWr
  have hWW : Wr * (Matrix.fromCols (F₀.submatrix id eY) F₂).submatrix id eW = 1 := by
    rw [hWr, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.fromRows_mul_fromCols]
    have e1 : S₁.submatrix eY id * F₀.submatrix id eY = 1 := by
      rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, h11, Matrix.submatrix_one_equiv]
    have e2 : S₁.submatrix eY id * F₂ = 0 := by
      rw [← sub_rows_mul, h12]
      ext
      simp
    have e3 : S₂ * F₀.submatrix id eY = 0 := by
      rw [← sub_cols_mul, h21]
      ext
      simp
    rw [e1, e2, e3, h22, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  have hb : ∀ (X : Matrix (Σ i, Fin (T.ε i)) ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) K)
      (Y : Matrix (Σ i, Fin (T.ε i)) (Σ i, Fin (T.ε i)) K),
      ((Matrix.fromCols X Y).submatrix eY id).submatrix id (Equiv.sumCongr eX eY) =
        Matrix.fromCols (X.submatrix eY eX) (Y.submatrix eY eY) := by
    intro X Y
    ext j c
    rcases c with c | c <;> rfl
  have hb0 : ∀ A : Matrix (Fin n) (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ (Σ i, Fin (T.ε i))) K,
      (Matrix.fromRows A (0 : Matrix (Fin p') _ K)).submatrix id (Equiv.sumCongr eX eY) =
        Matrix.fromRows (A.submatrix id (Equiv.sumCongr eX eY)) 0 := by
    intro A
    ext r c
    rcases r with r | r <;> rfl
  have hR : ∀ t x y : K, (Wr * (t • N.w₀ + x • N.w₁ + y • N.w₂).2 *
      (N.Fr T).submatrix id (Equiv.sumCongr eX eY)).reindex eW (Equiv.refl _) =
      Matrix.fromRows (Syz.Rcirc ((S₁ * (N.Ψ N.w₁ * T.ΞY)).submatrix eY eY)
        ((S₁ * (N.Ψ N.w₂ * T.ΞY)).submatrix eY eY) t x y) 0 := by
    intro t x y
    rw [Matrix.mul_assoc, hfr, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl, hWr,
      submatrix_rows_cancel, ← sub_cols_mul, Matrix.fromRows_mul, ← sub_rows_mul, hS₁G, hS₂G, hb0, hb]
    have hL := Lpad_reindex (K := K) e x y
    have hL' : (-(x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0)).submatrix eY eX =
        -Matrix.fromCols (x • (1 : Matrix (Fin n) (Fin n) K)) (y • 1) := by
      rw [Matrix.submatrix_neg, ← hL]
      rfl
    rw [hL', Syz.Rcirc]
    congr 2
    ext i j
    simp [Matrix.one_apply, eY.injective.eq_iff]
  -- the `Q`-identity
  have hQ : ∀ t x y : K, (t • N.w₀ + x • N.w₁ + y • N.w₂).1 * (N.Fb T).submatrix id (fun c => Sum.inl (eX c)) =
      (N.Fr T).submatrix id (Equiv.sumCongr eX eY) *
        Syz.Qcirc (T.Pst₁.submatrix eX eX) (T.Pst₂.submatrix eX eX) t x y := by
    intro t x y
    rw [← sub_cols_mul, N.fst_mul_Fb_lin T hS,
      ← Matrix.submatrix_mul_equiv (N.Fr T) (Mt T t x y) id (Equiv.sumCongr eX eY) (fun c => Sum.inl (eX c)),
      Mt_reindex e eX (fun _ => rfl) eY (fun _ => rfl)]
  -- left inverses
  have hLr : (T.Λ.submatrix id N.er * N.U₁) * N.Fr T = 1 := by
    show T.Λ.submatrix id N.er * N.U₁ * (N.U₁⁻¹ * (Ξ T).submatrix N.er id) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc N.U₁, Matrix.mul_nonsing_inv _ N.hU₁, Matrix.one_mul,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    exact T.hΛ
  have hLb : ((Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0 (1 : Matrix (Fin N.b') (Fin N.b') K)).submatrix id N.eb *
      N.V₁⁻¹) * N.Fb T = 1 := by
    show (Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0 (1 : Matrix (Fin N.b') (Fin N.b') K)).submatrix id N.eb *
      N.V₁⁻¹ * (N.V₁ * (Zb T).submatrix N.eb id) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc N.V₁⁻¹, Matrix.nonsing_inv_mul _ N.hV₁, Matrix.one_mul,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Zb, Matrix.fromBlocks_multiply, N.leftInv_X T]
    simp [Matrix.fromBlocks_one]
  have hfinj : Function.Injective (fun c : Fin n ⊕ Fin n => (Sum.inl (eX c) :
      ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ Fin N.b')) :=
    fun a b h => eX.injective (Sum.inl_injective h)
  refine ⟨N.w₀, N.w₁, N.w₂, (N.Fb T).submatrix id (fun c => Sum.inl (eX c)),
    (N.Fr T).submatrix id (Equiv.sumCongr eX eY), T.Pst₁.submatrix eX eX, T.Pst₂.submatrix eX eX,
    (S₁ * (N.Ψ N.w₁ * T.ΞY)).submatrix eY eY, (S₁ * (N.Ψ N.w₂ * T.ΞY)).submatrix eY eY, p', eW, Wr,
    N.hw₀, N.hw₁, N.hw₂, hli3, N.hspan, range_submatrix_cols _ _,
    ⟨(T.Λ.submatrix id N.er * N.U₁).submatrix (Equiv.sumCongr eX eY) id, ?_⟩, fun v => ?_,
    ⟨((Matrix.fromBlocks T.Λ.toRows₁.toCols₁ 0 0 (1 : Matrix (Fin N.b') (Fin N.b') K)).submatrix id N.eb *
      N.V₁⁻¹).submatrix (fun c => Sum.inl (eX c)) id, ?_⟩, Matrix.isUnit_det_of_right_inverse hWW, hQ, hR⟩
  · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hLr, Matrix.submatrix_one_equiv]
  · refine ⟨(1 : Matrix (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ Fin N.b')
      (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ Fin N.b') K).submatrix id (fun c => Sum.inl (eX c)) *ᵥ v, ?_⟩
    show N.Fb T *ᵥ _ = _
    rw [Matrix.mulVec_mulVec, ← sub_cols_mul, Matrix.mul_one]
  · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hLb, Matrix.submatrix_one _ hfinj]

end Norm

end StageN
end KDV
