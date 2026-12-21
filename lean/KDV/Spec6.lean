import KDV.Spec5

/-!
# The terminal parameters of one Krylov stage (interface for Lemmas 2.2 and 2.3)

A pair of matrix spaces `(Q, R)`, parametrized jointly by a space `W` of pairs of dimension `≤ 3` with
`R(w) Q(w) = 0` for every `w ∈ W`, has the terminal parameters of Lemma 2.2(1)–(3) and Lemma 2.3(2)–(3):
`s, r₁, z₀, r_{Q_Q}`, a compression `(U, V)` of `Q` of size `≤ (s + r₁) + (r_Q − s)`, the bounds
`ncrk(Q) ≤ r_Q + r_{Q_Q}` and `r_{Q_Q} + r₁ ≤ s`, `crk(Q₁₂) = s` for the compressed block `Q₁₂ : U → V`, and, with
`k_t := d_col(R₁)` for `R₁ := R|_V`: `k_t = crk(R₁) ≤ r₁`, the `z₀`-elimination bound `ncrk(Q) ≤ r_Q + s − z₀ − k_t`
and the row-span bound `d_row(R₁) ≥ 3 k_t + s − 2 r₁ − z₀`. (Here `r_{Q_Q}` is an integer satisfying the two bounds
displayed; in the paper it is the commutative rank of the block `Q_Q` of a normal form of `Q`.)

The first stage applies this to `(Q(L), R(L))`, the second to `(R_{2,bot}(L)^T, Q_{21}(L)^T)`.
-/

namespace KDV

open MLNC Matrix Module

/-- The terminal parameters of one Krylov stage, for every pair space of dimension `≤ 3` over an algebraically
closed field. -/
def stmt_stage : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ρ β γ : ℕ)
    (W : Submodule K (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K)),
    finrank K W ≤ 3 → (∀ w ∈ W, w.2 * w.1 = 0) →
    let rQ : ℕ := sSup ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1.rank) '' (W : Set _))
    ∃ (s r1 z0 rQQ : ℕ) (U : Submodule K (Fin β → K)) (V : Submodule K (Fin ρ → K)),
      -- (a) the compression `(U, V)` and its size
      (∀ w ∈ W, ∀ u ∈ U, w.1 *ᵥ u ∈ V) ∧ finrank K V ≤ s + r1 ∧ β - finrank K U ≤ rQ - s ∧
      r1 + z0 ≤ s ∧ s ≤ rQ ∧
      -- (b) `ncrk(Q) ≤ r_Q + r_{Q_Q}` and `r_{Q_Q} + r₁ ≤ s`
      ncrkOver K ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1) '' (W : Set _)) ≤
        rQ + rQQ ∧ rQQ + r1 ≤ s ∧
      -- (c), (d) `crk(Q₁₂) = s`
      (∃ w ∈ W, s ≤ finrank K (U.map w.1.mulVecLin)) ∧ (∀ w ∈ W, finrank K (U.map w.1.mulVecLin) ≤ s) ∧
      -- (e)–(g), with `k_t = d_col(R|_V)`
      (let kt : ℕ := finrank K (Submodule.span K
          (⋃ w ∈ (W : Set (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K)),
            (V.map w.2.mulVecLin : Set (Fin γ → K))))
       kt ≤ r1 ∧ (∃ w ∈ W, kt ≤ finrank K (V.map w.2.mulVecLin)) ∧
       ncrkOver K ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1) '' (W : Set _)) +
          z0 + kt ≤ rQ + s ∧
       ∀ (d : ℕ) (E : Matrix (Fin ρ) (Fin d) K), LinearMap.range E.mulVecLin = V →
         3 * kt + s ≤ 2 * r1 + z0 + finrank K (Submodule.span K
           (⋃ w ∈ (W : Set (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K)),
             Set.range (w.2 * E)ᵀ.mulVecLin)))

end KDV
