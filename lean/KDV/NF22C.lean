import KDV.NF22B
import KDV.KCFMain

/-!
# Lemma 2.2(1): the normal form of `Q`

For a normalization `N` of `W = {(Q(B), R(B))}` with the given triple and a terminal configuration `T` of
`Q' = Φ(W)`, the completions of `F_r` and `F_b` give the normal form `NF22` (`mkNF22`):

* `form`: `S Q(t, x, y) T = (S₁ Q G₂  M(t, x, y); S₂ Q G₂  0)` with `M = Q12NF` (`form_blocks`);
* `crk(Q₁₂) = s*`: `rank M(t, x, y) = rank Q(w) F_b ≤ s*` (`StageN.Norm.rank_le_s`), with equality at `w₀`;
* `crk(Q*_Q) = r_{Q_Q}`: `ker Q(B₀) = im V₁ (0; I)`, and `Q(w) V₁ (0; I) = U₁⁻¹ (Φ(w)₁₂; 0)` with
  `Φ(w)₁₂ = ΞX (x Q*₁ + y Q*₂)` (`finrank_ker_map`);
* `(⊕ L_ε | 0) Q*_Q ≡ 0` from the terminal relations, and `q* = r_Q − s*` by counting.
-/

namespace KDV.NF22

open Matrix Module MLNC StageN Krylov

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

theorem toBlocks₁₂_lin (t x y : K) :
    (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ = t • B₀.toBlocks₁₂ + x • B₁.toBlocks₁₂ + y • B₂.toBlocks₁₂ := rfl

theorem lin3_sand {m' n' : Type} (X : Matrix m' (Fin r) K) (Y : Matrix (Fin b) n' K) (t x y : K) :
    Syz.SEP.lin3 (fun v => X * (![B₀, B₁, B₂] v).toBlocks₁₂ * Y) t x y =
      X * (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ * Y := by
  simp only [Syz.SEP.lin3, toBlocks₁₂_lin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

section Mk

variable (N : Norm (L.map (Params.pr1 K r c b))) (T : KrylovTerminal N.setup)

theorem fst_lin (hw0 : N.w₀ = Params.pr1 K r c b B₀) (hw1 : N.w₁ = Params.pr1 K r c b B₁)
    (hw2 : N.w₂ = Params.pr1 K r c b B₂) (t x y : K) :
    (t • N.w₀ + x • N.w₁ + y • N.w₂).1 = (t • B₀ + x • B₁ + y • B₂).toBlocks₁₂ := by
  rw [hw0, hw1, hw2]
  rfl

/-- `T = (G₂ | F_b)`, indexed by `Fin b`. -/
noncomputable def Tmat (Cb : Comp (N.Fb T)) : Matrix (Fin b) (Fin b) K :=
  (Matrix.fromCols Cb.F₂ (N.Fb T)).submatrix id (Cb.e.trans (Equiv.sumComm _ _))

theorem Tmat_mul (Cb : Comp (N.Fb T)) :
    Tmat N T Cb * (Matrix.fromRows Cb.S₂ Cb.S₁).submatrix (Cb.e.trans (Equiv.sumComm _ _)) id = 1 := by
  rw [Tmat, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, add_comm, Cb.h1, Matrix.submatrix_id_id]

/-- `rank M(t, x, y) ≤ s*`, with equality at `(1, 0, 0)`. -/
theorem rank_Mt_le (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0)
    (hHI : ∀ B ∈ N.Qn, ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0) (hKry : Kry N.setup T.ΞX)
    (t x y : K) : (Mt T t x y).rank ≤ Fintype.card (SyzGen.XI T.ε T.z0) := by
  have hw : t • N.w₀ + x • N.w₁ + y • N.w₂ ∈ L.map (Params.pr1 K r c b) :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ t N.hw₀) (Submodule.smul_mem _ x N.hw₁))
      (Submodule.smul_mem _ y N.hw₂)
  have h := N.rank_le_s T hS hHI hKry hw
  rwa [N.fst_mul_Fb_lin T hS, rank_Fr_mul] at h

theorem rank_Mt_one (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0) :
    Fintype.card (SyzGen.XI T.ε T.z0) ≤ (Mt T 1 0 0).rank := by
  have h := N.le_rank_w₀ T
  have e : N.w₀ = (1 : K) • N.w₀ + (0 : K) • N.w₁ + (0 : K) • N.w₂ := by simp
  rw [e, N.fst_mul_Fb_lin T hS, rank_Fr_mul] at h
  exact h

theorem rank_fromRows_zero {m p n : Type} [Fintype m] [Fintype p] [Fintype n] [DecidableEq m]
    (X : Matrix m n K) : (Matrix.fromRows X (0 : Matrix p n K)).rank = X.rank := by
  refine le_antisymm ?_ ?_
  · have e : Matrix.fromRows X (0 : Matrix p n K) = Matrix.fromRows (1 : Matrix m m K) 0 * X := by
      rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    rw [e]
    exact Matrix.rank_mul_le_right _ _
  · have e : X = Matrix.fromCols (1 : Matrix m m K) (0 : Matrix m p K) * Matrix.fromRows X (0 : Matrix p n K) := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
    conv_lhs => rw [e]
    exact Matrix.rank_mul_le_right _ _

theorem rank_X_mul {n : Type} [Fintype n] (M : Matrix (SyzGen.XI T.ε T.z0) n K) : (T.ΞX * M).rank = M.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  calc M.rank = (T.Λ.toRows₁.toCols₁ * T.ΞX * M).rank := by rw [N.leftInv_X T, Matrix.one_mul]
    _ ≤ (T.ΞX * M).rank := by rw [Matrix.mul_assoc]; exact Matrix.rank_mul_le_right _ _

/-- `rank Φ(w)₁₂ = rank (x Q*₁ + y Q*₂)` for `w = t w₀ + x w₁ + y w₂`. -/
theorem rank_Φ12 (t x y : K) :
    (N.Φ (t • N.w₀ + x • N.w₁ + y • N.w₂)).toBlocks₁₂.rank = (x • T.Qst₁ + y • T.Qst₂).rank := by
  have hadd : ∀ M M' : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K,
      (M + M').toBlocks₁₂ = M.toBlocks₁₂ + M'.toBlocks₁₂ := fun _ _ => rfl
  have hsmul : ∀ (a : K) (M : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K),
      (a • M).toBlocks₁₂ = a • M.toBlocks₁₂ := fun _ _ => rfl
  rw [N.Φ_lin, hadd, hadd, hsmul, hsmul, hsmul, T.hQ₁, T.hQ₂, Aq, Matrix.toBlocks_fromBlocks₁₂, smul_zero,
    zero_add, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add, rank_X_mul]

/-- `ker Q(B₀) = im V₁ (0; I)`, and the restriction of `Q(w)` is `U₁⁻¹ (Φ(w)₁₂; 0)`. -/
theorem finrank_ker_map (hw0 : N.w₀ = Params.pr1 K r c b B₀) (hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0)
    {w : StageN.Pr K r b c} (hw : w ∈ L.map (Params.pr1 K r c b)) :
    finrank K ((LinearMap.ker B₀.toBlocks₁₂.mulVecLin).map w.1.mulVecLin) = (N.Φ w).toBlocks₁₂.rank := by
  set E : Matrix (Fin N.rq ⊕ Fin N.b') (Fin N.b') K := Matrix.fromRows 0 1 with hE
  set Km : Matrix (Fin b) (Fin N.b') K := N.V₁ * E.submatrix N.eb id with hKm
  have hQ0 : B₀.toBlocks₁₂ = N.w₀.1 := by rw [hw0]; rfl
  have hQK : ∀ w' : StageN.Pr K r b c, w'.1 * Km = N.U₁⁻¹ * (N.Φ w' * E).submatrix N.er id := by
    intro w'
    rw [N.fst_eq w', hKm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc N.V₁⁻¹, Matrix.nonsing_inv_mul _ N.hV₁, Matrix.one_mul, Matrix.submatrix_mul_equiv]
  have hΦE : ∀ w' ∈ L.map (Params.pr1 K r c b), N.Φ w' * E = Matrix.fromRows (N.Φ w').toBlocks₁₂ 0 := by
    intro w' hw'
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (N.Φ w')]
    rw [hE, Matrix.fromBlocks_mul_fromRows, hS _ (Submodule.mem_map_of_mem hw')]
    simp
  -- `im Km = ker Q(B₀)`
  have hle : LinearMap.range Km.mulVecLin ≤ LinearMap.ker B₀.toBlocks₁₂.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQ0, hQK,
      hΦE _ N.hw₀, N.Φ_w₀, Aq, Matrix.toBlocks_fromBlocks₁₂]
    simp
  have hKr : finrank K (LinearMap.range Km.mulVecLin) = N.b' := by
    have hL : ((Matrix.fromCols (0 : Matrix (Fin N.b') (Fin N.rq) K) 1).submatrix id N.eb * N.V₁⁻¹) * Km = 1 := by
      rw [hKm, Matrix.mul_assoc, ← Matrix.mul_assoc N.V₁⁻¹, Matrix.nonsing_inv_mul _ N.hV₁, Matrix.one_mul,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hE, Matrix.fromCols_mul_fromRows]
      simp
    have h1 : Km.rank = N.b' := by
      refine le_antisymm ?_ ?_
      · exact (Matrix.rank_le_width Km).trans (by simp)
      · calc N.b' = (1 : Matrix (Fin N.b') (Fin N.b') K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
          _ = ((Matrix.fromCols (0 : Matrix (Fin N.b') (Fin N.rq) K) 1).submatrix id N.eb * N.V₁⁻¹ * Km).rank := by
            rw [hL]
          _ ≤ Km.rank := Matrix.rank_mul_le_right _ _
    exact h1
  have hker : finrank K (LinearMap.ker B₀.toBlocks₁₂.mulVecLin) = N.b' := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B₀.toBlocks₁₂.mulVecLin
    have h2 : B₀.toBlocks₁₂.rank = N.rq := by
      rw [hQ0, ← N.rank_Φ, N.Φ_w₀, Aq, LBlock.rank_fromBlocks_zero, Matrix.rank_one, Fintype.card_fin]
    have h3 := Fintype.card_congr N.eb
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h3
    rw [Module.finrank_fin_fun] at h1
    have h4 : B₀.toBlocks₁₂.rank = finrank K (LinearMap.range B₀.toBlocks₁₂.mulVecLin) := rfl
    omega
  have heq : LinearMap.range Km.mulVecLin = LinearMap.ker B₀.toBlocks₁₂.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hKr, hker])
  rw [← heq, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul, hQK, hΦE _ hw]
  show (N.U₁⁻¹ * (Matrix.fromRows (N.Φ w).toBlocks₁₂ 0).submatrix N.er id).rank = _
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ N.hU₁),
    StageN.rank_submatrix_id, rank_fromRows_zero]

end Mk

end KDV.NF22
