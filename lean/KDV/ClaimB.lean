import KDV.SpecSyz

/-!
# Claim B of Proposition 3.1: `D` has full column rank at every nonzero point

`D(t, x, y) = (−(x I; y I); t + x B₁ + y B₂)`. If `D u = 0` then `x u = 0` and `y u = 0`, so `u = 0` when
`(x, y) ≠ 0`; when `x = y = 0` the bottom block gives `t u = 0`, so `u = 0` when `t ≠ 0`.
-/

namespace KDV.ClaimB

open Matrix

variable {K : Type} [Field K]

theorem Dcirc_mulVec_inl_inl {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t x y : K) (u : Fin k → K) (i : Fin k) :
    (Syz.Dcirc B₁ B₂ t x y *ᵥ u) (Sum.inl (Sum.inl i)) = -(x * u i) := by
  simp [Syz.Dcirc, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]

theorem Dcirc_mulVec_inl_inr {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t x y : K) (u : Fin k → K) (i : Fin k) :
    (Syz.Dcirc B₁ B₂ t x y *ᵥ u) (Sum.inl (Sum.inr i)) = -(y * u i) := by
  simp [Syz.Dcirc, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]

theorem Dcirc_mulVec_inr_zero {k : ℕ} (B₁ B₂ : Matrix (Fin k) (Fin k) K) (t : K) (u : Fin k → K) (i : Fin k) :
    (Syz.Dcirc B₁ B₂ t 0 0 *ᵥ u) (Sum.inr i) = t * u i := by
  simp [Syz.Dcirc, Matrix.fromRows_mulVec, Matrix.smul_mulVec]

/-- **Claim B**: `D(t, x, y)` is injective at every nonzero point. -/
theorem claimB : Syz.stmt_claimB := by
  intro K _ k B₁ B₂ t x y hne u v huv
  have h : Syz.Dcirc B₁ B₂ t x y *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  suffices hw : u - v = 0 from sub_eq_zero.mp hw
  funext i
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have ht : t ≠ 0 := by
        rcases hne with h' | h' | h'
        · exact h'
        · exact absurd hx h'
        · exact absurd hy h'
      subst hx hy
      have h1 := congrFun h (Sum.inr i)
      rw [Dcirc_mulVec_inr_zero, Pi.zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left ht
    · have h1 := congrFun h (Sum.inl (Sum.inr i))
      rw [Dcirc_mulVec_inl_inr, Pi.zero_apply, neg_eq_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hy
  · have h1 := congrFun h (Sum.inl (Sum.inl i))
    rw [Dcirc_mulVec_inl_inl, Pi.zero_apply, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hx

end KDV.ClaimB
