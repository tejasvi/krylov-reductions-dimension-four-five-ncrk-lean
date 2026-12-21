import KDV.StageE4

/-!
# The bound `r_{Q_Q} ≤ m₁⁽¹⁾ + z₀` (the hypothesis `RQQBound` of the explicit stage)

For every terminal configuration `T` of a normalized space `Q'`, the rank of the `Q_Q`-block of every member of `Q'`
is at most the number of right-singular blocks `L₁` plus the number of zero columns (`StageE4.rQQ_le`).
-/

namespace KDV

open Matrix Krylov

/-- **`r_{Q_Q} ≤ m₁⁽¹⁾ + z₀`** for every terminal configuration (the statement `RQQBound`). -/
theorem rqq_bound : ∀ (K : Type) [Field K] [Infinite K] (rq c' b' : ℕ)
    (Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)) (S : Setup Q') (T : KrylovTerminal S),
    (∀ B ∈ Q', B.toBlocks₂₂ = 0) →
    sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' (Q' : Set _)) ≤
      (Finset.univ.filter fun i => T.ε i = 1).card + T.z0 := by
  intro K _ _ rq c' b' Q' S T _
  rw [← Fintype.card_subtype]
  exact StageE4.rQQ_le S T

end KDV
