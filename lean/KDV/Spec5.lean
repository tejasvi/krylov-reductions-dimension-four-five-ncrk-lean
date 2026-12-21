import KDV.Spec4

/-!
# The parameters of the two-stage Krylov reduction (proof interface for Theorems 1.1(1) and 1.3(2))

For a normalized `4`-dimensional space with `N > r/2`, Lemmas 2.2 and 2.3 (with Lemma 2.1 and [Tom26c, Theorem
1.4(1)–(3)]) produce integers `r_Q, r_R, d_Q, d_R, d_col(R), r_{Q_Q}, r'_{R_R}, s_Q, s'_R, r_{1Q}, r'_{1R},
k_Q, k'_R, r'_R, z_{0Q}, z'_{0R}` satisfying the inequalities (i)–(xvii) of the proof of Theorem 1.1(1) and the
additional inequalities (i), (ii), (xiii), (xiv) of the proof of Theorem 1.3(2), with
`d_col(L) ≤ r + d_col(R)`.
-/

namespace KDV

open MLNC Matrix Module

/-- The inequalities of the proofs of Theorems 1.1(1) and 1.3(2) for given `N`, `r` and parameters. -/
def KrylovIneqs (N r rQ rR dQ dR dcR rQQ rRR sQ sR r1Q r1R kQ kR rRp z0Q z0R : ℤ) : Prop :=
  N - rQ - rQQ ≤ 0 ∧ N - rQ - r1Q ≤ 0 ∧ rQQ + r1Q - sQ ≤ 0 ∧ kQ - r1Q ≤ 0 ∧
  3 * N + dQ + 6 * rR + 5 * sQ - r1Q - 5 * kQ ≤ 6 * r ∧
  3 * N + dR + 6 * rR + 12 * rQ - 5 * dQ ≤ 7 * r ∧
  3 * N + dQ + 6 * rQ + 12 * rR - 5 * dR ≤ 7 * r ∧
  rRp + kQ - rR ≤ 0 ∧ N - kQ - rRp - rRR ≤ 0 ∧ N - kQ - rRp - r1R ≤ 0 ∧ rRR + r1R - sR ≤ 0 ∧ kR - r1R ≤ 0 ∧
  3 * N + dR + 6 * rQ + 5 * sR - r1R - 5 * kR ≤ 6 * r ∧
  N - rQ - sQ + z0Q + kQ ≤ 0 ∧ N - kQ - rRp - sR + z0R + kR ≤ 0 ∧
  3 * N + 3 * sQ + 4 * sR + kQ + 3 * kR - 3 * r1Q - 5 * r1R - z0R ≤ 3 * r ∧
  3 * N + 4 * sQ + 3 * sR + 3 * kQ + kR - 5 * r1Q - 3 * r1R - z0Q ≤ 3 * r ∧
  dcR - 6 * rR + 3 * N + 2 * kQ ≤ 0 ∧ dcR - 4 * kQ - 4 * rRp - 2 * sR + 3 * N ≤ 0 ∧ kR + sQ - rQ ≤ 0 ∧
  3 * N + kQ + 6 * rQ + 7 * sR - 2 * r1R - 3 * kR - z0R ≤ 6 * r

/-- The parameters of the two-stage Krylov reduction exist for every normalized space of dimension `≤ 4` over an
algebraically closed field with `N := ncrk(L) − r > r/2`. -/
def stmt_krylov_params : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (r c b : ℕ)
    (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    finrank K L ≤ 4 → Matrix.fromBlocks 1 0 0 0 ∈ L → (∀ B ∈ L, B.rank ≤ r) →
    let N : ℤ := (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r
    (r : ℤ) < 2 * N →
    ∃ rQ rR dQ dR dcR rQQ rRR sQ sR r1Q r1R kQ kR rRp z0Q z0R : ℤ,
      KrylovIneqs N r rQ rR dQ dR dcR rQQ rRR sQ sR r1Q r1R kQ kR rRp z0Q z0R ∧
      (finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
        Set.range B.mulVecLin)) : ℤ) ≤ r + dcR

end KDV
