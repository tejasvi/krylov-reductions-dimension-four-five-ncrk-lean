import KDV.KrylovX2

/-!
# Lemma 2.2(1): the terminal configuration exists

`terminal_data` builds a `KrylovTerminal` at a terminal admissible subspace (left inverse `Λ`, `Q_i = ΞX Q*_i`,
`(⊕ L_ε | 0) Q_Q* = 0`, `r_{Q_Q} + r₁ ≤ s`), and `exists_terminal` runs the Krylov loop to such a subspace. The
terminal subspace `X = im ΞX` contains the Krylov space pointwise: `P(x, y)^j Q_Q(x, y) = ΞX Y` for all `x, y, j`
(`Kry`).
-/

namespace KDV
namespace Krylov

open Matrix Module MLNC

variable {K : Type} [Field K] {rq c' b' : ℕ} {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}

theorem mat_eq_zero_of_mulVec {F : Type} [Field F] {m n : Type} [Fintype n] [DecidableEq n] (M : Matrix m n F)
    (h : ∀ w, M *ᵥ w = 0) : M = 0 :=
  Matrix.ext fun i j => by
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this

/-- Pointwise specialization of a generic identity `T P^j Q = 0`. -/
theorem eval_of_gen_mul_zero [Infinite K] {m n p : Type} [Fintype p] [DecidableEq p] (T : Matrix m p K)
    (P₁ P₂ : Matrix p p K) (Q₁ Q₂ : Matrix p n K) (j : ℕ) (h : T.map (cst K) * gen P₁ P₂ ^ j * gen Q₁ Q₂ = 0)
    (x y : K) : T * (x • P₁ + y • P₂) ^ j * (x • Q₁ + y • Q₂) = 0 := by
  have hP : T.map MvPolynomial.C * genP P₁ P₂ ^ j * genP Q₁ Q₂ = (0 : Matrix m n (MvPolynomial (Fin 2) K)) := by
    refine Matrix.ext fun i k => ?_
    have h1 := congrFun (congrFun h i) k
    have e : T.map (cst K) = (T.map MvPolynomial.C).map (algebraMap (MvPolynomial (Fin 2) K) (GF K)) := by
      ext a b
      rfl
    rw [e, gen_eq_map, gen_eq_map, ← Matrix.map_pow, ← Matrix.map_mul, ← Matrix.map_mul] at h1
    exact (IsFractionRing.injective (MvPolynomial (Fin 2) K) (GF K)) (by simpa using h1)
  have h2 := congrArg (fun Z => Z.map (MvPolynomial.eval ![x, y])) hP
  simp only [Matrix.map_mul, Matrix.map_pow, eval_genP, Matrix.map_zero _ (map_zero _), Matrix.map_map,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have e2 : (MvPolynomial.eval ![x, y]) ∘ (MvPolynomial.C : K → MvPolynomial (Fin 2) K) = id :=
    funext fun a => MvPolynomial.eval_C a
  rw [e2, Matrix.map_id] at h2
  exact h2

/-- `X = im ΞX` contains the Krylov space pointwise. -/
def Kry {ι : Type} [Fintype ι] (S : Setup Q') (ΞX : Matrix (Fin rq) ι K) : Prop :=
  ∀ (x y : K) (j : ℕ), ∃ Y : Matrix ι (Fin b') K,
    (x • S.B₁.toBlocks₁₁ + y • S.B₂.toBlocks₁₁) ^ j * (x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂) = ΞX * Y

/-- `U M_B Z = Sel · ((⊕ L_ε | 0) · (V⁻¹ Z)_{non-injective rows})`. -/
theorem pencil_mul {s p' a zr z0 k : ℕ} {ε : Fin k → ℕ} {E₁ : Matrix (Fin rq) (Fin s) K}
    {T₂ : Matrix (Fin p') (Fin rq) K} {eR : Fin (p' + c') ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin (p' + c')) (Fin (p' + c')) K}
    {V : Matrix (Fin s) (Fin s) K} (hVd : IsUnit V.det) {B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K}
    {A' : Matrix (Fin a) (Fin 0) K} {BD : Matrix (Σ i, Fin (ε i)) (Σ i, Fin (ε i + 1)) K}
    (h : (U * pencil E₁ T₂ B * V).reindex eR eC = Matrix.fromBlocks A' 0 0 (Matrix.fromBlocks BD 0 0 0))
    {n : Type} (Z : Matrix (Fin s) n K) :
    U * (pencil E₁ T₂ B * Z) =
      Sel eR * (Matrix.fromCols BD 0 * (V⁻¹ * Z).submatrix (fun j => eC.symm (Sum.inr j)) id) := by
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVd
  calc U * (pencil E₁ T₂ B * Z) = U * pencil E₁ T₂ B * V * (V⁻¹ * Z) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V V⁻¹, hVV, Matrix.one_mul]
    _ = _ := by rw [mul_reindex_empty eC, block_cols h, Matrix.mul_assoc]

/-- **Construction of the terminal configuration.** -/
theorem terminal_data [Infinite K] (S : Setup Q') (hA : Aq K rq c' b' ∈ Q')
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0)
    {X : Submodule K (Fin rq → K)} (hX : Inv S X) {s p' : ℕ} {E₁ : Matrix (Fin rq) (Fin s) K}
    {E₂ : Matrix (Fin rq) (Fin p') K} {T₁ : Matrix (Fin s) (Fin rq) K} {T₂ : Matrix (Fin p') (Fin rq) K}
    (hE : E₁ * T₁ + E₂ * T₂ = 1) (hT₁E₁ : T₁ * E₁ = 1) (hT₁E₂ : T₁ * E₂ = 0) (hT₂E₁ : T₂ * E₁ = 0)
    (hT₂E₂ : T₂ * E₂ = 1) (hV : ∀ v ∈ X, T₂ *ᵥ v = 0)
    {a zr z0 k : ℕ} {ε : Fin k → ℕ} (hε : ∀ i, 1 ≤ ε i) {eR : Fin (p' + c') ≃ Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)}
    {eC : Fin s ≃ Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)} {U : Matrix (Fin (p' + c')) (Fin (p' + c')) K}
    {V : Matrix (Fin s) (Fin s) K} {A₁ A₂ : Matrix (Fin a) (Fin 0) K} (hU : IsUnit U.det) (hVd : IsUnit V.det)
    (h₁ : (U * pencil E₁ T₂ S.B₁ * V).reindex eR eC =
      Matrix.fromBlocks A₁ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 0 0))
    (h₂ : (U * pencil E₁ T₂ S.B₂ * V).reindex eR eC =
      Matrix.fromBlocks A₂ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 0 0)) :
    ∃ T : KrylovTerminal S, Kry S T.ΞX := by
  set G := gen (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂) with hGdef
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVd
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVV' : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hVd
  have hcard : Fintype.card (Fin s) = Fintype.card ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) := by
    rw [Fintype.card_congr eC, Fintype.card_sum, Fintype.card_fin, zero_add]
  have hinj : Function.Injective fun j : (Σ i, Fin (ε i + 1)) ⊕ Fin z0 => eC.symm (Sum.inr j) :=
    eC.symm.injective.comp Sum.inr_injective
  -- `T₂ Q_Q = 0`
  have hT₂QQ : T₂.map (cst K) * QQg S = 0 := by
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (bcSp_coords hE hV (hX 0 (Pi.single j 1))).1 i
    simp only [pow_zero, Matrix.one_mul, Matrix.mulVec_single_one, Pi.zero_apply] at h1
    exact h1
  have hT₂Q : T₂ * S.B₁.toBlocks₁₂ = 0 ∧ T₂ * S.B₂.toBlocks₁₂ = 0 := by
    apply gen_eq_zero
    rw [gen_mul_left]
    exact hT₂QQ
  have hQgen : ∀ Qm : Matrix (Fin rq) (Fin b') K, T₂ * Qm = 0 →
      Qm = (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)) *
        (V⁻¹ * (T₁ * Qm)).submatrix (fun j => eC.symm (Sum.inr j)) id := by
    intro Qm hTQ
    calc Qm = (E₁ * T₁ + E₂ * T₂) * Qm := by rw [hE, Matrix.one_mul]
      _ = E₁ * V * (V⁻¹ * (T₁ * Qm)) := by
          rw [Matrix.add_mul, Matrix.mul_assoc E₂, hTQ, Matrix.mul_zero, add_zero]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc V V⁻¹, hVV, Matrix.one_mul]
      _ = _ := by
          rw [mul_reindex_empty eC]
          rfl
  -- the Krylov space lies in `X`
  have hKry : ∀ (x y : K) (j : ℕ), ∃ Y : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Fin b') K,
      (x • S.B₁.toBlocks₁₁ + y • S.B₂.toBlocks₁₁) ^ j * (x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂) =
        (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)) * Y := by
    intro x y j
    have hg : T₂.map (cst K) * Pg S ^ j * QQg S = 0 := by
      refine Matrix.ext fun i jj => ?_
      have h1 := congrFun (bcSp_coords hE hV (hX j (Pi.single jj 1))).1 i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, ← Matrix.mul_assoc] at h1
      exact h1
    have hT := eval_of_gen_mul_zero T₂ _ _ _ _ j hg x y
    rw [Matrix.mul_assoc] at hT
    exact ⟨_, hQgen _ hT⟩
  -- `(⊕ L_ε | 0) Q_Q* = 0`
  have hGQ : G * gen (T₁ * S.B₁.toBlocks₁₂) (T₁ * S.B₂.toBlocks₁₂) = 0 := by
    rw [gen_mul_left]
    refine mat_eq_zero_of_mulVec _ fun w => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have := pencil_kills_krylov S hHI hX hE hV 0 w
    simp only [pow_zero, Matrix.one_mul] at this
    exact this
  obtain ⟨g1, g2, g3⟩ := gen_mul_gen _ _ _ _ hGQ
  have hSel := Sel_transpose_mul (K := K) eR
  have cancel : ∀ {n : Type} (Z : Matrix (Σ i, Fin (ε i)) n K), Sel (K := K) eR * Z = 0 → Z = 0 := by
    intro n Z hZ
    calc Z = (Sel (K := K) eR)ᵀ * Sel (K := K) eR * Z := by rw [hSel, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, hZ, Matrix.mul_zero]
  have hL11 := pencil_mul hVd h₁ (T₁ * S.B₁.toBlocks₁₂)
  have hL22 := pencil_mul hVd h₂ (T₁ * S.B₂.toBlocks₁₂)
  have hL12 := pencil_mul hVd h₁ (T₁ * S.B₂.toBlocks₁₂)
  have hL21 := pencil_mul hVd h₂ (T₁ * S.B₁.toBlocks₁₂)
  rw [g1, Matrix.mul_zero] at hL11
  rw [g2, Matrix.mul_zero] at hL22
  -- `r_{Q_Q} + r₁ ≤ s`
  have hrQQ : sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' Q') +
      Fintype.card (Σ i, Fin (ε i)) ≤ s := by
    have hG := gen_kcf h₁ h₂
    rw [← hGdef] at hG
    have hrankG : Fintype.card (Σ i, Fin (ε i)) ≤ G.rank := by
      obtain ⟨H, hH⟩ := exists_rightInv_blockL (K := K) ε
      have h1 : Fintype.card (Σ i, Fin (ε i)) ≤
          (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))).rank := by
        have := Matrix.rank_mul_le_left
          (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))) H
        rw [hH, Matrix.rank_one] at this
        exact this
      have h2 : (Matrix.blockDiagonal' fun i => gen (LBx (ε i) (K := K)) (LBy (ε i) (K := K))) =
          ((U.map (cst K) * G * V.map (cst K)).reindex eR eC).submatrix
            (fun σ : (Σ i, Fin (ε i)) => Sum.inr (Sum.inl σ))
            (fun τ : (Σ i, Fin (ε i + 1)) => Sum.inr (Sum.inl τ)) := by
        rw [hG]
        rfl
      have h3 := Matrix.rank_submatrix_le ((U.map (cst K) * G * V.map (cst K)).reindex eR eC)
        (fun σ : (Σ i, Fin (ε i)) => (Sum.inr (Sum.inl σ) : Fin a ⊕ ((Σ i, Fin (ε i)) ⊕ Fin zr)))
        (fun τ : (Σ i, Fin (ε i + 1)) => (Sum.inr (Sum.inl τ) : Fin 0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ Fin z0)))
      rw [← h2, Matrix.rank_reindex, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_map hVd),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map hU)] at h3
      omega
    have hQQcol : E₁.map (cst K) * (T₁.map (cst K) * QQg S) = QQg S := by
      have hE' : E₁.map (cst K) * T₁.map (cst K) + E₂.map (cst K) * T₂.map (cst K) = 1 := by
        rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), hE,
          Matrix.map_one _ (map_zero _) (map_one _)]
      have h := congrArg (· * QQg S) hE'
      simp only [Matrix.add_mul, Matrix.mul_assoc, hT₂QQ, Matrix.mul_zero, add_zero, Matrix.one_mul] at h
      exact h
    have hbdd : BddAbove ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) ''
        (Q' : Set _)) :=
      ⟨b', by rintro _ ⟨Y, -, rfl⟩; simpa using Y.toBlocks₁₂.rank_le_card_width⟩
    obtain ⟨Y₃, hY₃, hY₃r⟩ := Nat.sSup_mem
      (s := (fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' (Q' : Set _))
      ⟨_, _, hA, rfl⟩ hbdd
    have hrQQ0 : sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) ''
        (Q' : Set _)) ≤ (QQg S).rank := by
      rw [← hY₃r]
      obtain ⟨t, x, y, rfl⟩ := S.hspan Y₃ hY₃
      have e : (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂ =
          x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂ := by
        ext i j
        simp [Matrix.toBlocks₁₂, Aq]
      show (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂.rank ≤ _
      rw [e]
      have := rank_eval_le ![x, y] S.B₁.toBlocks₁₂ S.B₂.toBlocks₁₂
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      exact this
    have hker : (T₁.map (cst K) * QQg S).rank ≤ finrank (GF K) (LinearMap.ker G.mulVecLin) := by
      apply Submodule.finrank_mono
      rintro _ ⟨w, rfl⟩
      show G *ᵥ ((T₁.map (cst K) * QQg S) *ᵥ w) = 0
      rw [← Matrix.mulVec_mulVec]
      have := pencil_kills_krylov S hHI hX hE hV 0 w
      simpa using this
    have hQQr : (QQg S).rank ≤ (T₁.map (cst K) * QQg S).rank := by
      calc (QQg S).rank = (E₁.map (cst K) * (T₁.map (cst K) * QQg S)).rank := by rw [hQQcol]
        _ ≤ _ := Matrix.rank_mul_le_right _ _
    have hnull := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    rw [Module.finrank_fin_fun] at hnull
    have eG : G.rank = finrank (GF K) (LinearMap.range G.mulVecLin) := rfl
    omega
  -- the left inverse
  let ΞX : Matrix (Fin rq) ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) K := E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)
  let ΞY : Matrix (Fin rq ⊕ Fin c') (Σ i, Fin (ε i)) K :=
    Matrix.fromBlocks E₂ 0 0 (1 : Matrix (Fin c') (Fin c') K) * (U⁻¹ * Sel eR).submatrix finSumFinEquiv id
  let Λ : Matrix (((Σ i, Fin (ε i + 1)) ⊕ Fin z0) ⊕ (Σ i, Fin (ε i))) (Fin rq ⊕ Fin c') K :=
    Matrix.fromRows ((V⁻¹).submatrix (fun j => eC.symm (Sum.inr j)) id *
        Matrix.fromCols T₁ (0 : Matrix (Fin s) (Fin c') K))
      ((Sel eR)ᵀ * U * (Matrix.fromBlocks T₂ 0 0 (1 : Matrix (Fin c') (Fin c') K)).submatrix
        finSumFinEquiv.symm id)
  have hΛ : Matrix.fromRows ((V⁻¹).submatrix (fun j => eC.symm (Sum.inr j)) id *
        Matrix.fromCols T₁ (0 : Matrix (Fin s) (Fin c') K))
      ((Sel eR)ᵀ * U * (Matrix.fromBlocks T₂ 0 0 (1 : Matrix (Fin c') (Fin c') K)).submatrix
        finSumFinEquiv.symm id) *
      Matrix.fromCols (Matrix.fromRows (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)) 0)
        (Matrix.fromBlocks E₂ 0 0 (1 : Matrix (Fin c') (Fin c') K) *
          (U⁻¹ * Sel eR).submatrix finSumFinEquiv id) = 1 := by
    rw [Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one]
    congr 1
    · rw [Matrix.mul_assoc, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc T₁,
        hT₁E₁, Matrix.one_mul]
      calc (V⁻¹).submatrix (fun j => eC.symm (Sum.inr j)) id * V.submatrix id (fun j => eC.symm (Sum.inr j)) =
          (V⁻¹ * V).submatrix (fun j => eC.symm (Sum.inr j)) (fun j => eC.symm (Sum.inr j)) := rfl
        _ = 1 := by rw [hVV', Matrix.submatrix_one _ hinj]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.fromCols T₁ 0), Matrix.fromCols_mul_fromBlocks]
      simp [hT₁E₂]
    · have hT₂X : T₂ * (E₁ * V.submatrix id fun j => eC.symm (Sum.inr j)) = 0 := by
        rw [← Matrix.mul_assoc, hT₂E₁, Matrix.zero_mul]
      rw [Matrix.mul_assoc, ← sub_rows_mul, Matrix.fromBlocks_mul_fromRows, hT₂X]
      simp
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.fromBlocks T₂ 0 0 1 |>.submatrix finSumFinEquiv.symm id),
        ← sub_rows_mul, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, hT₂E₂, Matrix.fromBlocks_one]
      have e1 : (1 : Matrix (Fin p' ⊕ Fin c') (Fin p' ⊕ Fin c') K).submatrix finSumFinEquiv.symm id *
          (U⁻¹ * Sel eR).submatrix finSumFinEquiv id = U⁻¹ * Sel eR := by
        rw [← sub_rows_mul, Matrix.one_mul, Matrix.submatrix_submatrix]
        ext i j
        simp
      rw [e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ U, hUU, Matrix.mul_one, hSel]
  have hΛ' : Λ * Matrix.fromCols (Matrix.fromRows ΞX 0) ΞY = 1 := hΛ
  have hLX : LpadX (K := K) ε z0 * (V⁻¹ * (T₁ * S.B₁.toBlocks₁₂)).submatrix (fun j => eC.symm (Sum.inr j)) id =
      0 := cancel _ hL11.symm
  have hLY : LpadY (K := K) ε z0 * (V⁻¹ * (T₁ * S.B₂.toBlocks₁₂)).submatrix (fun j => eC.symm (Sum.inr j)) id =
      0 := cancel _ hL22.symm
  have hmix : Sel (K := K) eR *
      (Matrix.fromCols (Matrix.blockDiagonal' fun i => LBx (ε i)) 0 *
          (V⁻¹ * (T₁ * S.B₂.toBlocks₁₂)).submatrix (fun j => eC.symm (Sum.inr j)) id +
        Matrix.fromCols (Matrix.blockDiagonal' fun i => LBy (ε i)) 0 *
          (V⁻¹ * (T₁ * S.B₁.toBlocks₁₂)).submatrix (fun j => eC.symm (Sum.inr j)) id) =
      (0 : Matrix (Fin (p' + c')) (Fin b') K) := by
    rw [Matrix.mul_add, ← hL12, ← hL21, ← Matrix.mul_add, g3, Matrix.mul_zero]
  have hLXY : LpadX (K := K) ε z0 * (V⁻¹ * (T₁ * S.B₂.toBlocks₁₂)).submatrix (fun j => eC.symm (Sum.inr j)) id +
      LpadY (K := K) ε z0 * (V⁻¹ * (T₁ * S.B₁.toBlocks₁₂)).submatrix (fun j => eC.symm (Sum.inr j)) id = 0 :=
    cancel _ hmix
  have hrQQ' : sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' Q') +
      Fintype.card (Σ i, Fin (ε i)) ≤ Fintype.card ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) := by
    have := hcard
    rw [Fintype.card_fin] at this
    omega
  refine ⟨⟨k, ε, z0, hε, ΞX, ΞY, Λ, hΛ',
    (V⁻¹ * T₁ * S.B₁.toBlocks₁₁ * E₁ * V).submatrix (fun j => eC.symm (Sum.inr j)) (fun j => eC.symm (Sum.inr j)),
    (V⁻¹ * T₁ * S.B₂.toBlocks₁₁ * E₁ * V).submatrix (fun j => eC.symm (Sum.inr j)) (fun j => eC.symm (Sum.inr j)),
    (V⁻¹ * (T₁ * S.B₁.toBlocks₁₂)).submatrix (fun j => eC.symm (Sum.inr j)) id,
    (V⁻¹ * (T₁ * S.B₂.toBlocks₁₂)).submatrix (fun j => eC.symm (Sum.inr j)) id,
    cols_X hE hU hVd h₁, cols_X hE hU hVd h₂, hQgen _ hT₂Q.1, hQgen _ hT₂Q.2, ⟨hLX, hLY, hLXY⟩, hrQQ'⟩, ?_⟩
  exact hKry

/-- **The Krylov loop reaches a terminal configuration** (Lemma 2.2(1)). -/
theorem exists_terminal [IsAlgClosed K] (hK : H_KCF) (S : Setup Q') (hA : Aq K rq c' b' ∈ Q')
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0) :
    ∃ T : KrylovTerminal S, Kry S T.ΞX := by
  suffices h : ∀ (n : ℕ) (X : Submodule K (Fin rq → K)), finrank K X = n → Inv S X →
      ∃ T : KrylovTerminal S, Kry S T.ΞX from
    h rq ⊤ (by rw [finrank_top, Module.finrank_fin_fun]) (inv_top S)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hXn hX
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, h11, h12, h21, h22, hV, -, -⟩ := Residual.exists_adapted X
  obtain ⟨a, bb, zr, z0, k, ε, eR, eC, U, V, A₁, A₂, hε, hU, hVd, h₁, h₂, x₀, y₀, hxy⟩ :=
    hK K (p' + c') (finrank K X) (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂)
  rcases Nat.eq_zero_or_pos bb with hb | hb
  · subst hb
    exact terminal_data S hA hHI hX hE h11 h12 h21 h22 hV hε hU hVd h₁ h₂
  · refine ih _ ?_ _ rfl (shrink S hHI hX hE hV hVd h₁ h₂ hxy)
    have h1 : finrank K (Submodule.span K (Set.range fun y : (Σ i, Fin (ε i + 1)) ⊕ Fin z0 =>
        (E₁ * V) *ᵥ (Pi.single (eC.symm (Sum.inr y)) (1 : K) : Fin (finrank K X) → K))) ≤
        Fintype.card ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) :=
      finrank_range_le_card _
    have h2 := Fintype.card_congr eC
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at h2
    omega

end Krylov
end KDV
