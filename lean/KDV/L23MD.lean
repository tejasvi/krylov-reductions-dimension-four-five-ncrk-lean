import KDV.L23MC

/-!
# Lemma 2.3: the coordinates of the second stage

For a normal form `G` of Lemma 2.3 (in the coordinates `F`, `eW`, `W`), the total admissible basis change is
`B ↦ diag(Sb, Wb) B diag(Sbi, Tb)` with `Sb = diag(I, U) S` on `F^r`, `Wb = diag(I, W₂) W` on the rows of `R` and
`Tb = T diag(W', I)` on the columns of `Q` (`Sbi Sb = 1`, `Wbi Wb = 1`, `Tb Tbi = 1`). Reindexed along
`F^r = (S₁ ⊕ S_{2a}) ⊕ S_{2b}` (`eRS`), the columns of `Q` as `F^{k_R'} ⊕ (F^{q₂} ⊕ …)` (`eCQ`) and the rows of `R` as
`F^{k_t} ⊕ (F^{q_R'*} ⊕ …)` (`eRR`), the blocks are `P₂`, `Q₂`, `R₂`; they satisfy `R₂ Q₂ = 0` and `R₂ P₂ Q₂ = 0`.

* `P₂_eq`, `Q₂_eq`, `R₂_eq`: the blocks in terms of the blocks of `F` (`PNF`, `QNF`, `W R S⁻¹`), conjugated by
  `diag(I, U)`, `diag(W', I)`, `diag(I, W₂)` (`conj_diag`, `conj_diag'`).
* `Q₂_blocks`: the rows `S_{2b}` of `Q₂` are `(Q_{2b,1L} | 0)`.
* `res₂_eq`: the residual of the compression `(S₁ ⊕ S_{2a}, F^{k_R'})` of `Q₂` is `𝒩_BIG` with zero rows added.
* `R₂_reassoc`: with the rows regrouped as `(F^{k_t} ⊕ F^{q_R'*}) ⊕ …`, `R₂ = (Z *; 0 R_{2b,bot,2})` where `Z` is the
  lower-left block of `𝒩_BIG`.
-/

namespace KDV
namespace L23M

open Matrix Module MLNC NF SyzGen

variable {K : Type} [Field K]

/-! ### Generic block lemmas -/

omit [Field K] in
theorem reindex_trans' {m n m₁ n₁ m₂ n₂ : Type} (e₁ : m ≃ m₁) (e₂ : n ≃ n₁) (f₁ : m₁ ≃ m₂) (f₂ : n₁ ≃ n₂)
    (M : Matrix m n K) : M.reindex (e₁.trans f₁) (e₂.trans f₂) = (M.reindex e₁ e₂).reindex f₁ f₂ := by
  ext i j
  rfl

omit [Field K] in
theorem reindex_symm_reindex' {m n m' n' : Type} (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m' n' K) :
    (M.reindex e₁.symm e₂.symm).reindex e₁ e₂ = M := by
  ext i j
  simp [Matrix.reindex_apply]

theorem reindex_one' {m m' : Type} [DecidableEq m] [DecidableEq m'] (e : m ≃ m') :
    (1 : Matrix m m K).reindex e e = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- `diag(I, A) X diag(I, C)`. -/
theorem conj_diag {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq γ]
    (A : Matrix β β K) (X : Matrix (α ⊕ β) (γ ⊕ δ) K) (C : Matrix δ δ K) :
    Matrix.fromBlocks 1 0 0 A * X * Matrix.fromBlocks 1 0 0 C =
      Matrix.fromBlocks X.toBlocks₁₁ (X.toBlocks₁₂ * C) (A * X.toBlocks₂₁) (A * X.toBlocks₂₂ * C) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]

/-- `diag(I, A) X diag(C, I)`. -/
theorem conj_diag' {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq δ]
    (A : Matrix β β K) (X : Matrix (α ⊕ β) (γ ⊕ δ) K) (C : Matrix γ γ K) :
    Matrix.fromBlocks 1 0 0 A * X * Matrix.fromBlocks C 0 0 1 =
      Matrix.fromBlocks (X.toBlocks₁₁ * C) X.toBlocks₁₂ (A * X.toBlocks₂₁ * C) (A * X.toBlocks₂₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

section Stage2

variable {F : NF22 L B₀ B₁ B₂} {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''} {W : Matrix (Fin c) (Fin c) K}
  {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (G : NF23 L F eW W B₀' B₁' B₂')

/-- `S₁ ⊕ S₂ ≃ (S₁ ⊕ S_{2a}) ⊕ S_{2b}`. -/
def e₂ : (XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p' ≃ ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ (XI G.ε G.z0 ⊕ YI G.ε) :=
  (Equiv.sumCongr (Equiv.refl _) G.eS).trans (Equiv.sumAssoc _ _ _).symm

/-- The columns of `Q`: `F^{q_Q*} ⊕ (XI ε z₀ ⊕ F^n) ≃ F^{k_R'} ⊕ (F^{q₂} ⊕ (XI ε z₀ ⊕ F^n))`. -/
def eQ₂ : Fin F.q ⊕ (XI F.ε F.z0 ⊕ Fin F.n) ≃ Fin G.kR ⊕ (Fin G.q₂ ⊕ (XI F.ε F.z0 ⊕ Fin F.n)) :=
  (Equiv.sumCongr G.eQ (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

/-- The rows of `R`: `F^{k_t} ⊕ F^{c''} ≃ F^{k_t} ⊕ (F^{q_R'*} ⊕ (XI ε' z₀' ⊕ F^{n'}))`. -/
def eR₂ : Fin kt ⊕ Fin c'' ≃ Fin kt ⊕ (Fin G.q ⊕ (XI G.ε G.z0 ⊕ Fin G.n)) :=
  Equiv.sumCongr (Equiv.refl _) G.eR

/-- `diag(I, U)` on `S₁ ⊕ S₂`. -/
def XsU : Matrix ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K :=
  Matrix.fromBlocks 1 0 0 G.U

/-- `diag(I, U⁻¹)` on `S₁ ⊕ S₂`. -/
noncomputable def XsUi : Matrix ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin F.p') K :=
  Matrix.fromBlocks 1 0 0 G.U⁻¹

/-- `diag(W', I)` on the columns of `Q`. -/
def Yw : Matrix (Fin F.q ⊕ (XI F.ε F.z0 ⊕ Fin F.n)) (Fin F.q ⊕ (XI F.ε F.z0 ⊕ Fin F.n)) K :=
  Matrix.fromBlocks G.W' 0 0 1

/-- `diag(W'⁻¹, I)` on the columns of `Q`. -/
noncomputable def Ywi : Matrix (Fin F.q ⊕ (XI F.ε F.z0 ⊕ Fin F.n)) (Fin F.q ⊕ (XI F.ε F.z0 ⊕ Fin F.n)) K :=
  Matrix.fromBlocks G.W'⁻¹ 0 0 1

/-- `diag(I, W₂)` on the rows of `R`. -/
def Zw : Matrix (Fin kt ⊕ Fin c'') (Fin kt ⊕ Fin c'') K := Matrix.fromBlocks 1 0 0 G.W₂

/-- `diag(I, W₂⁻¹)` on the rows of `R`. -/
noncomputable def Zwi : Matrix (Fin kt ⊕ Fin c'') (Fin kt ⊕ Fin c'') K := Matrix.fromBlocks 1 0 0 G.W₂⁻¹

/-- The total change of basis of `F^r`: `diag(I, U) S`. -/
noncomputable def Sb : Matrix (Fin r) (Fin r) K := (XsU G).reindex F.eR.symm F.eR.symm * F.S

/-- Its inverse `S⁻¹ diag(I, U⁻¹)`. -/
noncomputable def Sbi : Matrix (Fin r) (Fin r) K := F.S⁻¹ * (XsUi G).reindex F.eR.symm F.eR.symm

/-- The total change of the columns of `Q`: `T diag(W', I)`. -/
noncomputable def Tb : Matrix (Fin b) (Fin b) K := F.T * (Yw G).reindex F.eC.symm F.eC.symm

/-- Its inverse. -/
noncomputable def Tbi : Matrix (Fin b) (Fin b) K := (Ywi G).reindex F.eC.symm F.eC.symm * F.T⁻¹

/-- The total change of the rows of `R`: `diag(I, W₂) W`. -/
noncomputable def Wb : Matrix (Fin c) (Fin c) K := (Zw G).reindex eW.symm eW.symm * W

/-- Its inverse. -/
noncomputable def Wbi : Matrix (Fin c) (Fin c) K := W⁻¹ * (Zwi G).reindex eW.symm eW.symm

/-- `F^r ≃ (S₁ ⊕ S_{2a}) ⊕ S_{2b}`. -/
def eRS : Fin r ≃ ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ (XI G.ε G.z0 ⊕ YI G.ε) := F.eR.trans (e₂ G)

/-- `F^b ≃ F^{k_R'} ⊕ (F^{q₂} ⊕ (XI ε z₀ ⊕ F^n))`. -/
def eCQ : Fin b ≃ Fin G.kR ⊕ (Fin G.q₂ ⊕ (XI F.ε F.z0 ⊕ Fin F.n)) := F.eC.trans (eQ₂ G)

/-- `F^c ≃ F^{k_t} ⊕ (F^{q_R'*} ⊕ (XI ε' z₀' ⊕ F^{n'}))`. -/
def eRR : Fin c ≃ Fin kt ⊕ (Fin G.q ⊕ (XI G.ε G.z0 ⊕ Fin G.n)) := eW.trans (eR₂ G)

/-- The block `P` in the second-stage coordinates. -/
noncomputable def P₂ (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ (XI G.ε G.z0 ⊕ YI G.ε))
      (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ (XI G.ε G.z0 ⊕ YI G.ε)) K :=
  (Sb G * B.toBlocks₁₁ * Sbi G).reindex (eRS G) (eRS G)

/-- The block `Q` in the second-stage coordinates. -/
noncomputable def Q₂ (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ (XI G.ε G.z0 ⊕ YI G.ε))
      (Fin G.kR ⊕ (Fin G.q₂ ⊕ (XI F.ε F.z0 ⊕ Fin F.n))) K :=
  (Sb G * B.toBlocks₁₂ * Tb G).reindex (eRS G) (eCQ G)

/-- The block `R` in the second-stage coordinates. -/
noncomputable def R₂ (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (Fin kt ⊕ (Fin G.q ⊕ (XI G.ε G.z0 ⊕ Fin G.n)))
      (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ (XI G.ε G.z0 ⊕ YI G.ε)) K :=
  (Wb G * B.toBlocks₂₁ * Sbi G).reindex (eRR G) (eRS G)

/-! ### Inverses -/

theorem XsUi_mul_XsU : XsUi G * XsU G = 1 := by
  rw [XsUi, XsU, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.nonsing_inv_mul _ G.hU,
    Matrix.fromBlocks_one]

theorem Yw_mul_Ywi : Yw G * Ywi G = 1 := by
  rw [Yw, Ywi, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_nonsing_inv _ G.hW',
    Matrix.fromBlocks_one]

theorem Zwi_mul_Zw : Zwi G * Zw G = 1 := by
  rw [Zwi, Zw, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.nonsing_inv_mul _ G.hW₂,
    Matrix.fromBlocks_one]

theorem Sbi_mul_Sb : Sbi G * Sb G = 1 := by
  have e : Sbi G * Sb G = F.S⁻¹ * ((XsUi G).reindex F.eR.symm F.eR.symm * (XsU G).reindex F.eR.symm F.eR.symm) *
      F.S := by simp only [Sbi, Sb, Matrix.mul_assoc]
  rw [e, reindex_mul_reindex, XsUi_mul_XsU, reindex_one', Matrix.mul_one, Matrix.nonsing_inv_mul _ F.hS]

theorem Tb_mul_Tbi : Tb G * Tbi G = 1 := by
  have e : Tb G * Tbi G = F.T * ((Yw G).reindex F.eC.symm F.eC.symm * (Ywi G).reindex F.eC.symm F.eC.symm) *
      F.T⁻¹ := by simp only [Tb, Tbi, Matrix.mul_assoc]
  rw [e, reindex_mul_reindex, Yw_mul_Ywi, reindex_one', Matrix.mul_one, Matrix.mul_nonsing_inv _ F.hT]

theorem Wbi_mul_Wb (hW : IsUnit W.det) : Wbi G * Wb G = 1 := by
  have e : Wbi G * Wb G = W⁻¹ * ((Zwi G).reindex eW.symm eW.symm * (Zw G).reindex eW.symm eW.symm) * W := by
    simp only [Wbi, Wb, Matrix.mul_assoc]
  rw [e, reindex_mul_reindex, Zwi_mul_Zw, reindex_one', Matrix.mul_one, Matrix.nonsing_inv_mul _ hW]

/-! ### The blocks in the coordinates of `F` -/

theorem P₂_eq (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    P₂ G B = (XsU G * PNF F B * XsUi G).reindex (e₂ G) (e₂ G) := by
  have e : Sb G * B.toBlocks₁₁ * Sbi G = (XsU G).reindex F.eR.symm F.eR.symm * (F.S * B.toBlocks₁₁ * F.S⁻¹) *
      (XsUi G).reindex F.eR.symm F.eR.symm := by simp only [Sb, Sbi, Matrix.mul_assoc]
  rw [P₂, eRS, reindex_trans', e, ← reindex_mul_reindex (e₂ := F.eR), ← reindex_mul_reindex (e₂ := F.eR),
    reindex_symm_reindex', reindex_symm_reindex']
  rfl

theorem Q₂_eq (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Q₂ G B = (XsU G * QNF F B * Yw G).reindex (e₂ G) (eQ₂ G) := by
  have e : Sb G * B.toBlocks₁₂ * Tb G = (XsU G).reindex F.eR.symm F.eR.symm * (F.S * B.toBlocks₁₂ * F.T) *
      (Yw G).reindex F.eC.symm F.eC.symm := by simp only [Sb, Tb, Matrix.mul_assoc]
  rw [Q₂, eRS, eCQ, reindex_trans', e, ← reindex_mul_reindex (e₂ := F.eC), ← reindex_mul_reindex (e₂ := F.eR),
    reindex_symm_reindex', reindex_symm_reindex']
  rfl

theorem R₂_eq (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    R₂ G B = (Zw G * (W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR * XsUi G).reindex (eR₂ G) (e₂ G) := by
  have e : Wb G * B.toBlocks₂₁ * Sbi G = (Zw G).reindex eW.symm eW.symm * (W * B.toBlocks₂₁ * F.S⁻¹) *
      (XsUi G).reindex F.eR.symm F.eR.symm := by simp only [Wb, Sbi, Matrix.mul_assoc]
  rw [R₂, eRR, eRS, reindex_trans', e, ← reindex_mul_reindex (e₂ := F.eR), ← reindex_mul_reindex (e₂ := eW),
    reindex_symm_reindex', reindex_symm_reindex']

/-! ### `R Q = 0` and `R P Q = 0` -/

theorem R₂Q₂ [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) : R₂ G B * Q₂ G B = 0 := by
  have hHI := MLNC.lem_higher_id K r c b L hA hrk B hB
  have hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := by simpa using hHI.2 0
  rw [R₂, Q₂, reindex_mul_reindex]
  have e : Wb G * B.toBlocks₂₁ * Sbi G * (Sb G * B.toBlocks₁₂ * Tb G) =
      Wb G * (B.toBlocks₂₁ * (Sbi G * Sb G) * B.toBlocks₁₂) * Tb G := by simp only [Matrix.mul_assoc]
  rw [e, Sbi_mul_Sb, Matrix.mul_one, hRQ, Matrix.mul_zero, Matrix.zero_mul]
  rfl

theorem R₂P₂Q₂ [Infinite K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) : R₂ G B * P₂ G B * Q₂ G B = 0 := by
  have hHI := MLNC.lem_higher_id K r c b L hA hrk B hB
  have hRPQ : B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := by simpa using hHI.2 1
  rw [R₂, P₂, Q₂, reindex_mul_reindex, reindex_mul_reindex]
  have e : Wb G * B.toBlocks₂₁ * Sbi G * (Sb G * B.toBlocks₁₁ * Sbi G) * (Sb G * B.toBlocks₁₂ * Tb G) =
      Wb G * (B.toBlocks₂₁ * (Sbi G * Sb G) * B.toBlocks₁₁ * (Sbi G * Sb G) * B.toBlocks₁₂) * Tb G := by
    simp only [Matrix.mul_assoc]
  rw [e, Sbi_mul_Sb, Matrix.mul_one, Matrix.mul_one, hRPQ, Matrix.mul_zero, Matrix.zero_mul]
  rfl

/-! ### The blocks of `Q₂` and `P₂` -/

theorem Q₂_blocks
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    (Q₂ G B).toBlocks₂₁ = Q2b1LNF G B ∧ (Q₂ G B).toBlocks₂₂ = 0 := by
  have h22 := QNF_22 F hspan hB
  have hQ2b := G.hQ2b B hB
  rw [Q₂_eq, XsU, Yw, conj_diag', h22, Matrix.mul_zero]
  constructor
  · ext i k
    rfl
  · ext i (k | y)
    · exact congrFun (congrFun hQ2b i) k
    · rfl

theorem P₂_21 (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    (P₂ G B).toBlocks₂₁ = Matrix.fromCols (P2b1NF G B) (P2b2aNF G B) := by
  rw [P₂_eq, XsU, XsUi, conj_diag]
  ext i (j | j) <;> rfl

/-! ### The rows of `R₂` -/

/-- `R_{2b,bot,2}(B)`: the rows `XI ε' z₀' ⊕ F^{n'}` and the columns `S_{2b}` of `W₂ R_{2,bot}(B) U⁻¹`. -/
noncomputable def R2bb2NF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (XI G.ε G.z0 ⊕ Fin G.n) (XI G.ε G.z0 ⊕ YI G.ε) K :=
  ((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS).toBlocks₂₂

/-- On `L`, the second-stage normal form holds at some coordinates `(t', x', y')`. -/
theorem G_form_mem
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    ∃ t x y : K, (G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS = Matrix.fromBlocks (Syz.SEP.lin3 G.R2a1 t x y)
      (Syz.SEP.lin3 G.R2b1 t x y) 0 (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ t x y)ᵀ := by
  obtain ⟨s, t, x, y, rfl⟩ := hspan' B hB
  refine ⟨t, x, y, ?_⟩
  have e : R2botNF F eW W (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' +
      x • B₁' + y • B₂') = R2botNF F eW W (t • B₀' + x • B₁' + y • B₂') := by
    simp only [← R2bL_apply, map_add, map_smul, R2bL_A, smul_zero, zero_add]
  rw [e, G.form t x y]

theorem G_form_21
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    ((G.W₂ * R2botNF F eW W B * G.U⁻¹).reindex G.eR G.eS).toBlocks₂₁ = 0 := by
  obtain ⟨t, x, y, e⟩ := G_form_mem G hspan' hB
  rw [e, Matrix.toBlocks_fromBlocks₂₁]

/-- The lower-left block of `𝒩_BIG`: `(R_{1,top} R_{2a,top}; 0 R_{2a,bot,1})`. -/
noncomputable def ZNF (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (Fin kt ⊕ Fin G.q) ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) K :=
  Matrix.fromBlocks (R1topNF F eW W B) (R2aTopNF G B) 0 (R2aBot1NF G B)

theorem R₂_explicit (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    R₂ G B = (Matrix.fromBlocks (R1topNF F eW W B) (((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₁₂ * G.U⁻¹)
      0 (G.W₂ * R2botNF F eW W B * G.U⁻¹)).reindex (eR₂ G) (e₂ G) := by
  rw [R₂_eq, Zw, XsUi, conj_diag, hW0 B hB, Matrix.mul_zero]
  rfl

/-- The columns `S₁ ⊕ S_{2a}` of `R₂` are `(Z; 0)`, rows regrouped. -/
theorem R₂_cols₁ (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    (R₂ G B).toCols₁ = (Matrix.fromRows (ZNF G B) (0 : Matrix (XI G.ε G.z0 ⊕ Fin G.n) _ K)).reindex
      (Equiv.sumAssoc _ _ _) (Equiv.refl _) := by
  have h21 := G_form_21 G hspan' hB
  rw [R₂_explicit G hW0 hB]
  ext (i | i | i) (j | j)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrFun (congrFun h21 i) j

/-- With the rows regrouped as `(F^{k_t} ⊕ F^{q_R'*}) ⊕ (XI ε' z₀' ⊕ F^{n'})`, `R₂ = (Z *; 0 R_{2b,bot,2})`. -/
theorem R₂_reassoc (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    (R₂ G B).reindex (Equiv.sumAssoc _ _ _).symm (Equiv.refl _) = Matrix.fromBlocks (ZNF G B)
      (((R₂ G B).reindex (Equiv.sumAssoc _ _ _).symm (Equiv.refl _)).toBlocks₁₂) 0 (R2bb2NF G B) := by
  have h21 := G_form_21 G hspan' hB
  ext (i | i) (j | j)
  · have := congrFun (congrFun (R₂_cols₁ G hW0 hspan' hB) (Equiv.sumAssoc _ _ _ (Sum.inl i))) j
    rcases i with i | i <;> exact this
  · rfl
  · rw [R₂_explicit G hW0 hB]
    rcases j with j | j
    · rfl
    · exact congrFun (congrFun h21 i) j
  · rw [R₂_explicit G hW0 hB]
    rfl

/-! ### The residual of the second stage -/

/-- The residual `(P₂₁ Q₂₁; R₁ 0)` of the compression `(S₁ ⊕ S_{2a}, F^{k_R'})` in the second-stage coordinates. -/
noncomputable def res₂ (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix ((XI G.ε G.z0 ⊕ YI G.ε) ⊕ (Fin kt ⊕ (Fin G.q ⊕ (XI G.ε G.z0 ⊕ Fin G.n))))
      (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ Fin G.kR) K :=
  Matrix.fromBlocks (P₂ G B).toBlocks₂₁ (Q₂ G B).toBlocks₂₁ (R₂ G B).toCols₁ 0

/-- Adding the zero rows `XI ε' z₀' ⊕ F^{n'}` to `𝒩_BIG`. -/
def ePad : ((XI G.ε G.z0 ⊕ YI G.ε) ⊕ (Fin kt ⊕ Fin G.q)) ⊕ (XI G.ε G.z0 ⊕ Fin G.n) ≃
    (XI G.ε G.z0 ⊕ YI G.ε) ⊕ (Fin kt ⊕ (Fin G.q ⊕ (XI G.ε G.z0 ⊕ Fin G.n))) where
  toFun
    | .inl (.inl s) => .inl s
    | .inl (.inr (.inl i)) => .inr (.inl i)
    | .inl (.inr (.inr q)) => .inr (.inr (.inl q))
    | .inr x => .inr (.inr (.inr x))
  invFun
    | .inl s => .inl (.inl s)
    | .inr (.inl i) => .inl (.inr (.inl i))
    | .inr (.inr (.inl q)) => .inl (.inr (.inr q))
    | .inr (.inr (.inr x)) => .inr x
  left_inv x := by rcases x with (s | i | q) | x <;> rfl
  right_inv y := by rcases y with s | i | q | x <;> rfl

theorem res₂_eq (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    res₂ G B = (Matrix.fromRows (NBigNF G B) (0 : Matrix (XI G.ε G.z0 ⊕ Fin G.n) _ K)).reindex (ePad G)
      (Equiv.refl _) := by
  rw [res₂, P₂_21, (Q₂_blocks G hspan hB).1, R₂_cols₁ G hW0 hspan' hB]
  ext (s | i | q | x) ((j | j) | j) <;> rfl

end Stage2

end L23M
end KDV
