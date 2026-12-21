import KDV.KrylovX3
import KDV.CrkS

/-!
# The compressed block of a terminal configuration

Let `Q'` be a normalized space with a `Setup` (members `t A + x B₁ + y B₂`, `S = 0`) and a terminal configuration
`T` (`KrylovTerminal`). With `Ξ = (ΞX ⊕ 0 | ΞY)`, `Z = diag(ΞX, 1)` and
`M(t, x, y) = (t + P*(x, y), Q*(x, y); (⊕ L_ε | 0)(x, y), 0)` (`Mt`):

* `block_id`: `(t A + x B₁ + y B₂) Z = Ξ M(t, x, y)`, so `(im Z, im Ξ)` is a compression of `Q'`;
* `rank_mul_Z_le`: `rank((t A + x B₁ + y B₂) Z) ≤ s = dim X` when `X = im ΞX` contains the Krylov space pointwise
  (`Kry`). Indeed with `P, Q_Q, R` the blocks of `x B₁ + y B₂` and `𝒦 = Σ_j im P^j Q_Q ⊆ X` (`R 𝒦 = 0`,
  `P 𝒦 ⊆ 𝒦`), the matrix maps `{(v, z) : ΞX v ∈ 𝒦}` (of dimension `≥ dim 𝒦 + b'`) into `𝒦 ⊕ 0`.
-/

namespace KDV
namespace StageN

open Matrix Module MLNC Krylov

variable {K : Type} [Field K] {rq c' b' : ℕ} {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}
  {S : Setup Q'} (T : KrylovTerminal S)

/-- `M(t, x, y) = (t + P*, Q*; (⊕ L_ε | 0), 0)`. -/
def Mt (t x y : K) : Matrix (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ (Σ i, Fin (T.ε i)))
    (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ Fin b') K :=
  Matrix.fromBlocks (t • 1 + (x • T.Pst₁ + y • T.Pst₂)) (x • T.Qst₁ + y • T.Qst₂)
    (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0) 0

/-- `Ξ = (ΞX ⊕ 0 | ΞY)`. -/
def Ξ : Matrix (Fin rq ⊕ Fin c') (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ (Σ i, Fin (T.ε i))) K :=
  Matrix.fromCols (Matrix.fromRows T.ΞX 0) T.ΞY

/-- `Z = diag(ΞX, 1)`. -/
def Zb : Matrix (Fin rq ⊕ Fin b') (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ Fin b') K :=
  Matrix.fromBlocks T.ΞX 0 0 1

theorem mul_fromRows_X (B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) :
    B * Matrix.fromRows T.ΞX (0 : Matrix (Fin b') ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) K) =
      Matrix.fromRows (B.toBlocks₁₁ * T.ΞX) (B.toBlocks₂₁ * T.ΞX) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_mul_fromRows]
  simp

theorem mul_fromRows_one (B : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) :
    B * Matrix.fromRows (0 : Matrix (Fin rq) (Fin b') K) 1 = Matrix.fromRows B.toBlocks₁₂ B.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_mul_fromRows]
  simp

/-- **The block identity** `(t A + x B₁ + y B₂) Z = Ξ M(t, x, y)`. -/
theorem block_id (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0) (t x y : K) :
    (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) * Zb T = Ξ T * Mt T t x y := by
  have hZ : Zb T = Matrix.fromCols (Matrix.fromRows T.ΞX 0) (Matrix.fromRows 0 1) := by
    rw [Zb, Matrix.fromCols_fromRows_eq_fromBlocks]
  have hM : Mt T t x y = Matrix.fromCols
      (Matrix.fromRows (t • 1 + (x • T.Pst₁ + y • T.Pst₂))
        (x • LpadX (K := K) T.ε T.z0 + y • LpadY (K := K) T.ε T.z0))
      (Matrix.fromRows (x • T.Qst₁ + y • T.Qst₂) 0) := by
    rw [Mt, Matrix.fromCols_fromRows_eq_fromBlocks]
  rw [hZ, hM, Ξ, Matrix.mul_fromCols, Matrix.mul_fromCols, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  congr 1
  · rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, mul_fromRows_X,
      mul_fromRows_X, mul_fromRows_X, T.hX₁, T.hX₂]
    have hA : (Aq K rq c' b').toBlocks₁₁ * T.ΞX = T.ΞX ∧ (Aq K rq c' b').toBlocks₂₁ * T.ΞX = 0 := by
      simp [Aq]
    rw [hA.1, hA.2]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add]
    abel
  · rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, mul_fromRows_one,
      mul_fromRows_one, mul_fromRows_one, hS _ S.hB₁, hS _ S.hB₂, T.hQ₁, T.hQ₂]
    have hA : (Aq K rq c' b').toBlocks₁₂ = 0 ∧ (Aq K rq c' b').toBlocks₂₂ = 0 := by
      simp [Aq]
    rw [hA.1, hA.2, Matrix.mul_zero, add_zero, Matrix.fromRows_mul, Matrix.zero_mul]
    ext i j
    rcases i with i | i <;> simp [Matrix.mul_add, Matrix.mul_smul]

theorem toBlocks₁₁_tlin (t x y : K) :
    (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₁ = t • 1 + (x • S.B₁.toBlocks₁₁ + y • S.B₂.toBlocks₁₁) := by
  ext i j
  simp [Matrix.toBlocks₁₁, Aq, add_assoc]

theorem toBlocks₁₂_tlin (t x y : K) :
    (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₁₂ = x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂, Aq]

theorem toBlocks₂₁_tlin (t x y : K) :
    (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₂₁ = x • S.B₁.toBlocks₂₁ + y • S.B₂.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₂₁, Aq]

theorem toBlocks₂₂_tlin (t x y : K) :
    (t • Aq K rq c' b' + x • S.B₁ + y • S.B₂).toBlocks₂₂ = x • S.B₁.toBlocks₂₂ + y • S.B₂.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₂₂, Aq]

/-- **`rank((t A + x B₁ + y B₂) Z) ≤ s`** when `im ΞX` contains the Krylov space pointwise. -/
theorem rank_mul_Z_le (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0)
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0) (hKry : Kry S T.ΞX)
    (t x y : K) :
    ((t • Aq K rq c' b' + x • S.B₁ + y • S.B₂) * Zb T).rank ≤ Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) := by
  set P := x • S.B₁.toBlocks₁₁ + y • S.B₂.toBlocks₁₁ with hP
  set QQ := x • S.B₁.toBlocks₁₂ + y • S.B₂.toBlocks₁₂ with hQQ
  set R := x • S.B₁.toBlocks₂₁ + y • S.B₂.toBlocks₂₁ with hR
  set Bt := t • Aq K rq c' b' + x • S.B₁ + y • S.B₂ with hBt
  have hmem : x • S.B₁ + y • S.B₂ ∈ Q' := Q'.add_mem (Q'.smul_mem _ S.hB₁) (Q'.smul_mem _ S.hB₂)
  have hHIp : ∀ k : ℕ, R * P ^ k * QQ = 0 := by
    intro k
    have h := hHI _ hmem k
    rwa [toBlocks₁₁_lin, toBlocks₁₂_lin, toBlocks₂₁_lin] at h
  set 𝒦 := CrkS.krylov P QQ with h𝒦
  have hPK := CrkS.map_P_le P QQ
  have hRK := CrkS.krylov_le_ker hHIp
  have hQK := CrkS.le_krylov P QQ 0
  have hKX : 𝒦 ≤ LinearMap.range T.ΞX.mulVecLin := by
    rw [h𝒦, CrkS.krylov]
    refine iSup_le fun k => ?_
    obtain ⟨Y, hY⟩ := hKry x y k
    rw [hY, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  set 𝒦' := 𝒦.comap T.ΞX.mulVecLin with h𝒦'
  have hdim : finrank K 𝒦 ≤ finrank K 𝒦' := by
    have hle : 𝒦 ≤ 𝒦'.map T.ΞX.mulVecLin := by
      intro v hv
      obtain ⟨u, rfl⟩ := hKX hv
      exact Submodule.mem_map_of_mem hv
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  let Eb := (LinearEquiv.sumArrowLequivProdArrow ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) (Fin b') K K).symm
  let Ec := (LinearEquiv.sumArrowLequivProdArrow (Fin rq) (Fin c') K K).symm
  let U₀ : Submodule K (((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) ⊕ Fin b' → K) :=
    (𝒦'.prod (⊤ : Submodule K (Fin b' → K))).map Eb.toLinearMap
  let Y₀ : Submodule K (Fin rq ⊕ Fin c' → K) := (𝒦.prod (⊥ : Submodule K (Fin c' → K))).map Ec.toLinearMap
  have hmaps : ∀ u ∈ U₀, (Bt * Zb T) *ᵥ u ∈ Y₀ := by
    intro u hu
    obtain ⟨⟨v, z⟩, hvz, rfl⟩ := Submodule.mem_map.mp hu
    rw [Submodule.mem_prod] at hvz
    have hv : T.ΞX *ᵥ v ∈ 𝒦 := hvz.1
    have hc1 : Eb.toLinearMap (v, z) ∘ Sum.inl = v := funext fun a => rfl
    have hc2 : Eb.toLinearMap (v, z) ∘ Sum.inr = z := funext fun a => rfl
    have hZ : Zb T *ᵥ Eb.toLinearMap (v, z) = (LinearEquiv.sumArrowLequivProdArrow (Fin rq) (Fin b') K K).symm
        (T.ΞX *ᵥ v, z) := by
      funext i
      rw [Zb, Matrix.fromBlocks_mulVec, hc1, hc2]
      rcases i with i | i <;> simp
    rw [← Matrix.mulVec_mulVec, hZ, HigherId2.mulVec_sum, toBlocks₁₁_tlin, toBlocks₁₂_tlin, toBlocks₂₁_tlin,
      toBlocks₂₂_tlin, hS _ S.hB₁, hS _ S.hB₂, ← hP, ← hQQ, ← hR]
    refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
    rw [Submodule.mem_prod]
    refine ⟨?_, ?_⟩
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      refine 𝒦.add_mem (𝒦.add_mem (𝒦.smul_mem _ hv) (hPK (Submodule.mem_map_of_mem hv))) (hQK ?_)
      exact ⟨z, by simp⟩
    · have hRv : R *ᵥ (T.ΞX *ᵥ v) = 0 := hRK hv
      simp [hRv]
  have h1 := CrkS.rank_le_of_maps _ U₀ Y₀ hmaps
  have hU₀ : finrank K U₀ = finrank K 𝒦' + b' := by
    rw [LinearEquiv.finrank_map_eq, HigherId2.finrank_prod', finrank_top, Module.finrank_fin_fun]
  have hY₀ : finrank K Y₀ = finrank K 𝒦 := by
    rw [LinearEquiv.finrank_map_eq, HigherId2.finrank_prod', finrank_bot, add_zero]
  rw [Fintype.card_sum, Fintype.card_fin] at h1
  omega

end StageN
end KDV
