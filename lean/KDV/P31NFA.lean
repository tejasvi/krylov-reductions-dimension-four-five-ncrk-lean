import KDV.L23C6D
import KDV.P31EA
import KDV.Prop31GenA

/-!
# Proposition 3.1 in normal-form coordinates: the explicit terminal blocks

* `extract`: let `R(t, x, y) = t R₀ + x R₁ + y R₂` (rows `κ`, `|κ| = r₁ = |YI ε|`) satisfy
  `R(t, x, y) Q₁₂(t, x, y) ≡ 0` for the normal form `Q₁₂` of Lemma 2.2(1) (`NF.Q12NF`), and have no common left
  kernel. Then `R(t, x, y) = R_b R°(t, x, y)` with `R_b` invertible and `R°(t, x, y) = (−L(x, y) | t + x B₁ + y B₂)`
  (`SyzGen.RcircG`), and `R° Q° ≡ 0` for the first `s` columns `Q° = (t + P*(x, y); L(x, y))` of `Q₁₂`
  (`SyzGen.QcircG`, `Q12NF_eq_fromCols`).
* `hasComp_offdiag`: the matrices `(0 Q; R 0)`, `R` with rows `m₂` and `Q` with columns `n₂`, have a compression of
  size `|m₂| + |n₂|`.
* `rank_le_ncrkL`: `rank M(B) ≤ ncrk(M)` for `B ∈ L`.
-/

namespace KDV
namespace P31NF

open Matrix Module MLNC SyzGen

variable {K : Type} [Field K]

theorem Q12NF_eq_fromCols {m : ℕ} (ε : Fin m → ℕ) (z0 n : ℕ) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K)
    (QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K) (t x y : K) :
    NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y =
      Matrix.fromCols (QcircG ε z0 P₁ P₂ t x y) (Matrix.fromRows (x • QQ₁ + y • QQ₂) 0) := by
  ext (i | i) (j | j) <;> simp [NF.Q12NF, QcircG, add_assoc]

/-- **The explicit form of a row block killing `Q₁₂`**, with `|κ| = r₁`. -/
theorem extract {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ} {ε : Fin m → ℕ} {z0 n : ℕ} (hε : ∀ i, 1 ≤ ε i)
    {P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K} {QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K}
    {R₀ R₁ R₂ : Matrix κ (XI ε z0 ⊕ YI ε) K}
    (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0)
    (hfull : ∀ u : κ → K, u ᵥ* R₀ = 0 → u ᵥ* R₁ = 0 → u ᵥ* R₂ = 0 → u = 0)
    (hcard : Fintype.card κ = Fintype.card (YI ε)) :
    ∃ (Rb : Matrix κ (YI ε) K) (M : Matrix (YI ε) κ K) (B₁ B₂ : Matrix (YI ε) (YI ε) K),
      M * Rb = 1 ∧ Rb * M = 1 ∧
      (∀ t x y : K, t • R₀ + x • R₁ + y • R₂ = Rb * RcircG ε z0 B₁ B₂ t x y) ∧
      ∀ t x y : K, RcircG ε z0 B₁ B₂ t x y * QcircG ε z0 P₁ P₂ t x y = 0 := by
  classical
  obtain ⟨Rb, hRb⟩ : ∃ Rb : Matrix κ (YI ε) K, Rb = R₀.toCols₂ := ⟨_, rfl⟩
  have hinj : ∀ u : κ → K, u ᵥ* Rb = 0 → u = 0 := fun u hu => by
    rw [hRb] at hu
    obtain ⟨h0, h1, h2⟩ := L23C6.vecMul_R_eq_zero hε hRQ u hu
    exact hfull u h0 h1 h2
  let e : YI ε ≃ κ := Fintype.equivOfCardEq hcard.symm
  let Rs : Matrix κ κ K := Rb.reindex (Equiv.refl κ) e
  have hRbs : Rb = Rs.reindex (Equiv.refl κ) e.symm := by
    ext i j
    simp [Rs, Matrix.reindex_apply]
  have hRs_inj : Function.Injective Rs.vecMul := by
    refine L23C6.vecMul_inj_of Rs fun u hu => hinj u ?_
    rw [hRbs]
    funext j
    have h := congrFun hu (e j)
    simpa [Rs, Matrix.vecMul, dotProduct, Matrix.reindex_apply] using h
  have hU : IsUnit Rs.det := (Matrix.isUnit_iff_isUnit_det Rs).mp (Matrix.vecMul_injective_iff_isUnit.mp hRs_inj)
  let M : Matrix (YI ε) κ K := Rs⁻¹.reindex e.symm (Equiv.refl κ)
  have hMRb : M * Rb = 1 := by
    rw [hRbs, L23M.reindex_mul_reindex, Matrix.nonsing_inv_mul _ hU, L23M.reindex_one']
  have hRbM : Rb * M = 1 := by
    rw [hRbs, L23M.reindex_mul_reindex, Matrix.mul_nonsing_inv _ hU, L23M.reindex_one']
  have hexp : ∀ t x y : K, t • R₀ + x • R₁ + y • R₂ =
      Rb * RcircG ε z0 (M * R₁.toCols₂) (M * R₂.toCols₂) t x y := by
    intro t x y
    have e1 : (t • R₀ + x • R₁ + y • R₂).toCols₁ = t • R₀.toCols₁ + x • R₁.toCols₁ + y • R₂.toCols₁ := by
      ext i j
      rfl
    have e2 : (t • R₀ + x • R₁ + y • R₂).toCols₂ = t • R₀.toCols₂ + x • R₁.toCols₂ + y • R₂.toCols₂ := by
      ext i j
      rfl
    have hc1 : (t • R₀ + x • R₁ + y • R₂).toCols₁ =
        Rb * -(x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) := by
      rw [e1, L23C6.toCols₁_R₀ hRQ, L23C6.toCols₁_R₁ hRQ, L23C6.toCols₁_R₂ hRQ, ← hRb]
      simp only [smul_zero, zero_add, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_smul, smul_neg, neg_add]
    have hc2 : (t • R₀ + x • R₁ + y • R₂).toCols₂ = Rb * (t • 1 + x • (M * R₁.toCols₂) + y • (M * R₂.toCols₂)) := by
      rw [e2, ← hRb]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hRbM, Matrix.one_mul]
    rw [← Matrix.fromCols_toCols (t • R₀ + x • R₁ + y • R₂), hc1, hc2, RcircG, Matrix.mul_fromCols]
  refine ⟨Rb, M, M * R₁.toCols₂, M * R₂.toCols₂, hMRb, hRbM, hexp, fun t x y => ?_⟩
  have h := congrArg (M * ·) (hRQ t x y)
  simp only [hexp t x y, Matrix.mul_zero, ← Matrix.mul_assoc, hMRb, Matrix.one_mul] at h
  rw [Q12NF_eq_fromCols, Matrix.mul_fromCols] at h
  have h1 := congrArg Matrix.toCols₁ h
  rw [Matrix.toCols₁_fromCols] at h1
  exact h1

/-- **The off-diagonal compression**: `(0 Q; R 0)` has a compression of size `|m₂| + |n₂|`. -/
theorem hasComp_offdiag {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (S : Set (Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K))
    (h : ∀ X ∈ S, ∃ (Q : Matrix m₁ n₂ K) (R : Matrix m₂ n₁ K), X = Matrix.fromBlocks 0 Q R 0) :
    Popcount.HasComp S (Fintype.card m₂ + Fintype.card n₂) := by
  refine ⟨LinearMap.ker (LinearMap.funLeft K K (Sum.inr : n₂ → n₁ ⊕ n₂)),
    LinearMap.ker (LinearMap.funLeft K K (Sum.inl : m₁ → m₁ ⊕ m₂)), fun X hX u hu => ?_, ?_⟩
  · obtain ⟨Q, R, rfl⟩ := h X hX
    have hu' : ∀ j, u (Sum.inr j) = 0 := fun j => congrFun (LinearMap.mem_ker.mp hu) j
    rw [LinearMap.mem_ker]
    funext i
    simp [LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hu']
  · rw [L23M.finrank_ker_funLeft_inl, L23M.finrank_ker_funLeft_inr, Fintype.card_sum]
    omega

/-- `rank M(B) ≤ ncrk(M)` for `B ∈ L`. -/
theorem rank_le_ncrkL {r c b : ℕ} (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) {m n : Type}
    [Fintype m] [Fintype n] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) : (M B).rank ≤ NF.ncrkL L M := by
  have h := SyzGen.rank_le_ncrk_of_mem
    (S := (fun B => (M B).reindex (Fintype.equivFin m) (Fintype.equivFin n)) '' (L : Set _)) ⟨B, hB, rfl⟩
  rw [Matrix.rank_reindex] at h
  exact h

end P31NF
end KDV
