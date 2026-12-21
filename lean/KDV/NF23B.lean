import KDV.NF23A
import KDV.ClaimBG
import KDV.CrkS

/-!
# The block normal form of Lemma 2.3: part (1)

In the coordinates of a second-stage form `G : Form23`, write `Q_{2b,1}(B) = (Q_a; Q_y)` for the rows `S_{2b}` of
`U Q₂₁(B)` (`XI ε' z₀'` and `YI ε'` rows). On the rows of `R_{2b,bot,2}`, `R_{2,bot} Q₂₁ ≡ 0` reads
`(t + P'*)ᵀ Q_a + R̃'*ᵀ Q_y ≡ 0` (with `R̃'* = x' L_x + y' L_y`). At `B₀'` this gives `Q_a(B₀') = 0`. Let `E₁` be a
basis of `ker Q_y(B₀')` and `E₂` a complement (`k_R' = rank Q_y(B₀')` columns). Then `Q_{2b,1}(B) E₁ = 0` for every
`B ∈ L`: the `t'`-coefficient of `((t' + P'*)ᵀ Q_a + R̃'*ᵀ Q_y) E₁` gives `Q_a E₁ = 0`, and then `R̃'*ᵀ Q_y E₁ = 0`
gives `Q_y E₁ = 0` (`R̃'*ᵀ` is injective at `(x', y') ≠ 0`, Claim B). With `W' = (E₂ | E₁)`, `Q_{2b,1} W' =
(Q_{2b,1L} | 0)`, `Q_{2b,1} = (Q_{2b,1} E₂) T₂` has `crk = d^row = ncrk = k_R'`, and `R_{2a,bot,1} Q_{2a,1R} ≡ 0`
(`part1`).
-/

namespace KDV
namespace NF
namespace NF23P

open Matrix Module MLNC SyzGen

variable {K : Type} [Field K]

/-- **Lemma 2.3(1)** in the coordinates of a second-stage form. -/
structure Part1 {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ}
    (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (G : Form23 L F eW W B₀' B₁' B₂') where
  kR : ℕ
  q₂ : ℕ
  eQ : Fin F.q ≃ Fin kR ⊕ Fin q₂
  W' : Matrix (Fin F.q) (Fin F.q) K
  hW' : IsUnit W'.det
  hQ2b : ∀ B ∈ L, ((G.U * Q21NF F B * W').reindex G.eS eQ).toBlocks₂₂ = 0
  crk2b : sSup ((fun B => (((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂).rank) ''
    (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = kR
  drow2b : finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    Set.range (((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂)ᵀ.mulVecLin)) = kR
  ncrk2b : ncrkOver K ((fun B => (((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂).reindex
    (Fintype.equivFin _) (Equiv.refl _)) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = kR
  kR_le : kR ≤ Fintype.card (YI G.ε) ∧ kR ≤ F.q
  hRQ : ∀ B ∈ L, ((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS).toBlocks₁₁ *
    ((G.U * Q21NF F B * W').reindex G.eS eQ).toBlocks₁₂ = 0

/-- `Q'₁₂(t, x, y) = R_{2b,bot,2}(t, x, y)ᵀ` of a second-stage form. -/
def Form23.Q12' {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} {F : NF22 L B₀ B₁ B₂} {kt c'' : ℕ}
    {eW : Fin c ≃ Fin kt ⊕ Fin c''} {W : Matrix (Fin c) (Fin c) K}
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (G : Form23 L F eW W B₀' B₁' B₂') (t x y : K) :
    Matrix (XI G.ε G.z0 ⊕ YI G.ε) (XI G.ε G.z0 ⊕ Fin G.n) K :=
  Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ t x y

theorem blk12_mul {α β γ δ ε ζ : Type} [Fintype γ] [Fintype δ] (X : Matrix (α ⊕ β) (γ ⊕ δ) K)
    (Y : Matrix (γ ⊕ δ) (ε ⊕ ζ) K) :
    (X * Y).toBlocks₁₂ = X.toBlocks₁₁ * Y.toBlocks₁₂ + X.toBlocks₁₂ * Y.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

theorem reindex_mul_reindex {α β γ α' β' γ' : Type} [Fintype β] [Fintype β'] (e₁ : α ≃ α') (e₂ : β ≃ β')
    (e₃ : γ ≃ γ') (M : Matrix α β K) (N : Matrix β γ K) :
    M.reindex e₁ e₂ * N.reindex e₂ e₃ = (M * N).reindex e₁ e₃ := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- `L(x, y)ᵀ` is injective at `(x, y) ≠ 0` (Claim B). -/
theorem Lt_inj {m : ℕ} (ε : Fin m → ℕ) (z0 : ℕ) (hε : ∀ i, 1 ≤ ε i) {ι : Type} [Fintype ι] [DecidableEq ι]
    {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0) (Y : Matrix (YI ε) ι K)
    (h : (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0)ᵀ * Y = 0) : Y = 0 := by
  have hinj := ClaimBG.claimB_gen K m ε z0 hε 0 0 0 x y (Or.inr hxy)
  have h' : (x • (Krylov.LpadX (K := K) ε z0)ᵀ + y • (Krylov.LpadY (K := K) ε z0)ᵀ) * Y = 0 := by
    rw [← Matrix.transpose_smul, ← Matrix.transpose_smul, ← Matrix.transpose_add]
    exact h
  ext i j
  have hv : (x • (Krylov.LpadX (K := K) ε z0)ᵀ + y • (Krylov.LpadY (K := K) ε z0)ᵀ) *ᵥ (Y *ᵥ Pi.single j 1) = 0 := by
    rw [Matrix.mulVec_mulVec, h', Matrix.zero_mulVec]
  have hc : DcircG ε z0 0 0 0 x y *ᵥ (Y *ᵥ Pi.single j 1) = DcircG ε z0 0 0 0 x y *ᵥ 0 := by
    rw [Matrix.mulVec_zero, DcircG, Matrix.fromRows_mulVec, Matrix.neg_mulVec, hv, neg_zero]
    simp
  have e := congrFun (hinj hc) i
  rw [Matrix.mulVec_single_one] at e
  exact e

/-- `toRows₁`, `toRows₂` are additive and homogeneous. -/
theorem tr1_add {α β γ : Type} (M N : Matrix (α ⊕ β) γ K) : (M + N).toRows₁ = M.toRows₁ + N.toRows₁ := rfl

theorem tr1_smul {α β γ : Type} (a : K) (M : Matrix (α ⊕ β) γ K) : (a • M).toRows₁ = a • M.toRows₁ := rfl

theorem tr2_add {α β γ : Type} (M N : Matrix (α ⊕ β) γ K) : (M + N).toRows₂ = M.toRows₂ + N.toRows₂ := rfl

theorem tr2_smul {α β γ : Type} (a : K) (M : Matrix (α ⊕ β) γ K) : (a • M).toRows₂ = a • M.toRows₂ := rfl

/-- **Lemma 2.3(1)** holds for every second-stage form. -/
theorem part1 [IsAlgClosed K] {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ}
    (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (hRQ2 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0)
    (B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (h₀ : B₀' ∈ L) (h₁ : B₁' ∈ L) (h₂ : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (G : Form23 L F eW W B₀' B₁' B₂') : Nonempty (Part1 L F eW W G) := by
  -- the rows `S_{2b}` of `U Q₂₁`, linearly in `B`
  let Qb : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (XI G.ε G.z0 ⊕ YI G.ε) (Fin F.q) K :=
    { toFun := fun B => ((G.U * Q21NF F B).reindex G.eS (Equiv.refl _)).toRows₂
      map_add' := fun X Y => by
        rw [show Q21NF F (X + Y) = Q21NF F X + Q21NF F Y from map_add (Q2L F) X Y, Matrix.mul_add]
        ext i j
        rfl
      map_smul' := fun a X => by
        rw [show Q21NF F (a • X) = a • Q21NF F X from map_smul (Q2L F) a X, Matrix.mul_smul]
        ext i j
        rfl }
  have hQbA : Qb (Matrix.fromBlocks 1 0 0 0) = 0 := by
    show ((G.U * Q21NF F (Matrix.fromBlocks 1 0 0 0)).reindex G.eS (Equiv.refl _)).toRows₂ = 0
    rw [Q2_A, Matrix.mul_zero]
    ext i j
    rfl
  have hQbB : ∀ B ∈ L, ∃ t x y : K, Qb B = t • Qb B₀' + x • Qb B₁' + y • Qb B₂' := by
    intro B hB
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    refine ⟨t, x, y, ?_⟩
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hQbA, smul_zero, zero_add]
  -- the identity on the rows of `R_{2b,bot,2}`
  have hrow : ∀ t x y : K, (G.Q12' t x y)ᵀ * Qb (t • B₀' + x • B₁' + y • B₂') = 0 := by
    intro t x y
    have hBt : t • B₀' + x • B₁' + y • B₂' ∈ L :=
      L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂)
    have e1 : (G.W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * G.U⁻¹).reindex G.eR G.eS *
        (G.U * Q21NF F (t • B₀' + x • B₁' + y • B₂')).reindex G.eS (Equiv.refl _) = 0 := by
      rw [reindex_mul_reindex]
      have e0 : G.W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * G.U⁻¹ *
          (G.U * Q21NF F (t • B₀' + x • B₁' + y • B₂')) = 0 := by
        calc _ = G.W₂ * R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * (G.U⁻¹ * G.U) *
              Q21NF F (t • B₀' + x • B₁' + y • B₂') := by simp only [Matrix.mul_assoc]
          _ = G.W₂ * (R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') * Q21NF F (t • B₀' + x • B₁' + y • B₂')) := by
              rw [Matrix.nonsing_inv_mul _ G.hU, Matrix.mul_one, Matrix.mul_assoc]
          _ = 0 := by rw [hRQ2 _ hBt, Matrix.mul_zero]
      rw [e0]
      ext i j
      rfl
    rw [G.form t x y, ← Matrix.fromRows_toRows ((G.U * Q21NF F (t • B₀' + x • B₁' + y • B₂')).reindex G.eS
      (Equiv.refl _)), Matrix.fromBlocks_mul_fromRows] at e1
    have e2 := congrArg Matrix.toRows₂ e1
    rw [Matrix.toRows₂_fromRows, Matrix.zero_mul, zero_add] at e2
    exact e2
  have hrow1 : ∀ t x y : K, (t • 1 + (x • G.P₁ + y • G.P₂))ᵀ * (Qb (t • B₀' + x • B₁' + y • B₂')).toRows₁ +
      (x • Krylov.LpadX (K := K) G.ε G.z0 + y • Krylov.LpadY (K := K) G.ε G.z0)ᵀ *
        (Qb (t • B₀' + x • B₁' + y • B₂')).toRows₂ = 0 := by
    intro t x y
    have e := hrow t x y
    rw [Form23.Q12', Q12NF, Matrix.fromBlocks_transpose, ← Matrix.fromRows_toRows (Qb (t • B₀' + x • B₁' + y • B₂')),
      Matrix.fromBlocks_mul_fromRows] at e
    have e2 := congrArg Matrix.toRows₁ e
    rw [Matrix.toRows₁_fromRows] at e2
    exact e2
  -- `Q_a(B₀') = 0`
  have hQa0 : (Qb B₀').toRows₁ = 0 := by
    have e := hrow1 1 0 0
    simpa using e
  -- the kernel of `Q_y(B₀')`
  set Qy₀ := (Qb B₀').toRows₂ with hQy₀
  obtain ⟨kR, E₁, E₂, T₁, T₂, hE, h11, h12, h21, h22, hV, hE₁, hp⟩ :=
    Residual.exists_adapted (LinearMap.ker Qy₀.mulVecLin)
  have hQyE : Qy₀ * E₁ = 0 := by
    refine Matrix.ext fun i j => ?_
    have e := congrFun (LinearMap.mem_ker.mp (hE₁ (Pi.single j 1))) i
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at e
    exact e
  -- `Q_{2b,1}(B) E₁ = 0`
  have expand : ∀ t x y : K, Qb (t • B₀' + x • B₁' + y • B₂') = t • Qb B₀' + (x • Qb B₁' + y • Qb B₂') := by
    intro t x y
    rw [map_add, map_add, map_smul, map_smul, map_smul, add_assoc]
  have hI : ∀ t x y : K, (t • 1 + (x • G.P₁ + y • G.P₂))ᵀ * ((x • Qb B₁' + y • Qb B₂').toRows₁ * E₁) +
      (x • Krylov.LpadX (K := K) G.ε G.z0 + y • Krylov.LpadY (K := K) G.ε G.z0)ᵀ *
        ((x • Qb B₁' + y • Qb B₂').toRows₂ * E₁) = 0 := by
    intro t x y
    have e := congrArg (· * E₁) (hrow1 t x y)
    have hQa : (Qb (t • B₀' + x • B₁' + y • B₂')).toRows₁ = (x • Qb B₁' + y • Qb B₂').toRows₁ := by
      rw [expand, tr1_add, tr1_smul, hQa0, smul_zero, zero_add]
    have hQy : (Qb (t • B₀' + x • B₁' + y • B₂')).toRows₂ * E₁ = (x • Qb B₁' + y • Qb B₂').toRows₂ * E₁ := by
      rw [expand, tr2_add, tr2_smul, Matrix.add_mul, Matrix.smul_mul, ← hQy₀, hQyE, smul_zero, zero_add]
    beta_reduce at e
    rw [Matrix.add_mul, Matrix.zero_mul, hQa, Matrix.mul_assoc, Matrix.mul_assoc, hQy] at e
    exact e
  have hXY : ∀ x y : K, (x • Qb B₁' + y • Qb B₂').toRows₁ * E₁ = 0 ∧
      (x • Qb B₁' + y • Qb B₂').toRows₂ * E₁ = 0 := by
    intro x y
    have haff : ∀ t : K, (t • 1 + (x • G.P₁ + y • G.P₂))ᵀ * ((x • Qb B₁' + y • Qb B₂').toRows₁ * E₁) +
        (x • Krylov.LpadX (K := K) G.ε G.z0 + y • Krylov.LpadY (K := K) G.ε G.z0)ᵀ *
          ((x • Qb B₁' + y • Qb B₂').toRows₂ * E₁) =
        t • ((x • Qb B₁' + y • Qb B₂').toRows₁ * E₁) +
          ((x • G.P₁ + y • G.P₂)ᵀ * ((x • Qb B₁' + y • Qb B₂').toRows₁ * E₁) +
          (x • Krylov.LpadX (K := K) G.ε G.z0 + y • Krylov.LpadY (K := K) G.ε G.z0)ᵀ *
            ((x • Qb B₁' + y • Qb B₂').toRows₂ * E₁)) := fun t => by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul, Matrix.smul_mul,
        Matrix.one_mul, add_assoc]
    have i1 := hI 1 x y
    have i0 := hI 0 x y
    rw [haff] at i1 i0
    rw [zero_smul, zero_add] at i0
    rw [i0, add_zero, one_smul] at i1
    refine ⟨i1, ?_⟩
    rw [i1, Matrix.mul_zero, zero_add] at i0
    by_cases hxy : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [zero_smul, zero_smul, zero_add,
        show (0 : Matrix (XI G.ε G.z0 ⊕ YI G.ε) (Fin F.q) K).toRows₂ = 0 from rfl, Matrix.zero_mul]
    · exact Lt_inj G.ε G.z0 G.hε (by tauto) _ i0
  have hkey : ∀ B ∈ L, Qb B * E₁ = 0 := by
    intro B hB
    obtain ⟨t, x, y, hB'⟩ := hQbB B hB
    have hM : (x • Qb B₁' + y • Qb B₂') * E₁ = 0 := by
      rw [← Matrix.fromRows_toRows (x • Qb B₁' + y • Qb B₂'), Matrix.fromRows_mul, (hXY x y).1, (hXY x y).2,
        Matrix.fromRows_zero]
    have h0 : Qb B₀' * E₁ = 0 := by
      rw [← Matrix.fromRows_toRows (Qb B₀'), Matrix.fromRows_mul, hQa0, Matrix.zero_mul, ← hQy₀, hQyE,
        Matrix.fromRows_zero]
    rw [hB', add_assoc, Matrix.add_mul, Matrix.smul_mul, h0, smul_zero, zero_add, hM]
  -- the column change `W' = (E₂ | E₁)`
  have hq : finrank K (LinearMap.ker Qy₀.mulVecLin) + kR = F.q := by simpa using hp
  let eQ : Fin F.q ≃ Fin kR ⊕ Fin (finrank K (LinearMap.ker Qy₀.mulVecLin)) :=
    Fintype.equivOfCardEq (by simp; omega)
  set W' : Matrix (Fin F.q) (Fin F.q) K := (Matrix.fromCols E₂ E₁).submatrix id eQ with hW'def
  have hW'u : IsUnit W'.det := by
    refine Matrix.isUnit_det_of_right_inverse (B := (Matrix.fromRows T₂ T₁).submatrix eQ id) ?_
    rw [hW'def, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, add_comm, hE, Matrix.submatrix_id_id]
  have hform : ∀ B, (G.U * Q21NF F B * W').reindex G.eS eQ =
      (G.U * Q21NF F B).reindex G.eS (Equiv.refl _) * Matrix.fromCols E₂ E₁ := by
    intro B
    ext i j
    simp [hW'def, Matrix.reindex_apply, Matrix.mul_apply]
  have hQ2b : ∀ B ∈ L, ((G.U * Q21NF F B * W').reindex G.eS eQ).toBlocks₂₂ = 0 := by
    intro B hB
    rw [hform]
    have e : ((G.U * Q21NF F B).reindex G.eS (Equiv.refl _) * Matrix.fromCols E₂ E₁).toBlocks₂₂ = Qb B * E₁ := by
      ext i j
      rfl
    rw [e, hkey B hB]
  -- `Q_{2b,1} = (Q_{2b,1} E₂) T₂`
  have hfac : ∀ B ∈ L, Qb B = Qb B * E₂ * T₂ := by
    intro B hB
    calc Qb B = Qb B * (E₁ * T₁ + E₂ * T₂) := by rw [hE, Matrix.mul_one]
      _ = Qb B * E₁ * T₁ + Qb B * E₂ * T₂ := by simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = Qb B * E₂ * T₂ := by rw [hkey B hB, Matrix.zero_mul, zero_add]
  have hrkle : ∀ B ∈ L, (Qb B).rank ≤ kR := by
    intro B hB
    rw [hfac B hB]
    calc (Qb B * E₂ * T₂).rank ≤ (Qb B * E₂).rank := Matrix.rank_mul_le_left _ _
      _ ≤ kR := by simpa using (Qb B * E₂).rank_le_card_width
  have hrkQy : Qy₀.rank = kR := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Qy₀.mulVecLin
    rw [Module.finrank_fin_fun] at h1
    change finrank K (LinearMap.range Qy₀.mulVecLin) = kR
    omega
  have hrk0 : (Qb B₀').rank = kR := by
    refine le_antisymm (hrkle B₀' h₀) ?_
    rw [← hrkQy]
    exact Matrix.rank_submatrix_le (Qb B₀') Sum.inr id
  have hbdd : BddAbove ((fun B => (Qb B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) :=
    ⟨kR, by rintro _ ⟨B, hB, rfl⟩; exact hrkle B hB⟩
  refine ⟨⟨kR, _, eQ, W', hW'u, hQ2b, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `crk`
    refine le_antisymm (csSup_le ⟨_, B₀', h₀, rfl⟩ ?_) (le_csSup hbdd ⟨B₀', h₀, hrk0⟩)
    rintro _ ⟨B, hB, rfl⟩
    exact hrkle B hB
  · -- `d^row`
    refine le_antisymm ?_ ?_
    · have hle : Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
          Set.range (Qb B)ᵀ.mulVecLin) ≤ LinearMap.range T₂ᵀ.mulVecLin := by
        rw [Submodule.span_le]
        intro v hv
        simp only [Set.mem_iUnion] at hv
        obtain ⟨B, hB, w, rfl⟩ := hv
        refine ⟨(Qb B * E₂)ᵀ *ᵥ w, ?_⟩
        simp only [Matrix.mulVecLin_apply]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hfac B hB]
      calc _ ≤ finrank K (LinearMap.range T₂ᵀ.mulVecLin) := Submodule.finrank_mono hle
        _ ≤ kR := by simpa using LinearMap.finrank_range_le T₂ᵀ.mulVecLin
    · calc kR = (Qb B₀')ᵀ.rank := by rw [Matrix.rank_transpose, hrk0]
        _ ≤ _ := Submodule.finrank_mono (Submodule.subset_span.trans' (fun v hv =>
            Set.mem_biUnion (show B₀' ∈ (L : Set _) from h₀) hv))
  · -- `ncrk`
    refine le_antisymm ?_ ?_
    · apply Popcount.ncrk_le_of_hasComp
      refine ⟨LinearMap.ker T₂.mulVecLin, ⊥, ?_, ?_⟩
      · rintro _ ⟨B, hB, rfl⟩ u hu
        rw [Submodule.mem_bot]
        have hu' : T₂ *ᵥ u = 0 := hu
        funext i
        show ((Qb B).reindex (Fintype.equivFin _) (Equiv.refl _) *ᵥ u) i = 0
        rw [Matrix.reindex_apply, hfac B hB]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id]
        have e := congrFun (congrArg ((Qb B * E₂) *ᵥ ·) hu') ((Fintype.equivFin _).symm i)
        simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero, Pi.zero_apply] at e
        rw [← e]
        simp [Matrix.mulVec, dotProduct]
      · rw [finrank_bot, zero_add, Fintype.card_fin]
        have h1 : finrank K (LinearMap.range T₂.mulVecLin) + finrank K (LinearMap.ker T₂.mulVecLin) = F.q := by
          have := LinearMap.finrank_range_add_finrank_ker T₂.mulVecLin
          rwa [Module.finrank_fin_fun] at this
        have h2 : finrank K (LinearMap.range T₂.mulVecLin) ≤ kR := by
          have := Submodule.finrank_le (LinearMap.range T₂.mulVecLin)
          rwa [Module.finrank_fin_fun] at this
        omega
    · obtain ⟨U', V', hUV, hk⟩ := Popcount.hasComp_ncrk ((fun B => (((G.U * Q21NF F B).reindex G.eS
        (Equiv.refl _)).toRows₂).reindex (Fintype.equivFin _) (Equiv.refl _)) ''
          (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
      have h1 := CrkS.rank_le_of_maps ((Qb B₀').reindex (Fintype.equivFin _) (Equiv.refl _)) U' V'
        (hUV _ ⟨B₀', h₀, rfl⟩)
      rw [Matrix.rank_reindex, hrk0, Fintype.card_fin] at h1
      have h2 := Submodule.finrank_le U'
      rw [Module.finrank_fin_fun] at h2
      rw [Fintype.card_fin] at hk
      omega
  · -- `k_R' ≤ min(r_{1R}', q_Q*)`
    refine ⟨?_, by omega⟩
    rw [← hrkQy]
    exact Qy₀.rank_le_card_height
  · -- `R_{2a,bot,1} Q_{2a,1R} ≡ 0`
    intro B hB
    have hprod : (G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS * (G.U * Q21NF F B * W').reindex G.eS eQ =
        0 := by
      rw [reindex_mul_reindex]
      have e0 : G.W₂ * R2botNF F eW W B * G.U⁻¹ * (G.U * Q21NF F B * W') = 0 := by
        calc _ = G.W₂ * R2botNF F eW W B * (G.U⁻¹ * G.U) * Q21NF F B * W' := by simp only [Matrix.mul_assoc]
          _ = G.W₂ * (R2botNF F eW W B * Q21NF F B) * W' := by
              rw [Matrix.nonsing_inv_mul _ G.hU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hRQ2 B hB, Matrix.mul_zero, Matrix.zero_mul]
      rw [e0]
      ext i j
      rfl
    have e := congrArg Matrix.toBlocks₁₂ hprod
    rw [blk12_mul, hQ2b B hB, Matrix.mul_zero, add_zero] at e
    exact e

end NF23P
end NF
end KDV
