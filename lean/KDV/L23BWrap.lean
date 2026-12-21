import KDV.SpecL23S
import KDV.L23BH

/-!
# Lemma 2.3(3), the span bounds, in the vocabulary of `SpecL23M` (`lem23_span : stmt_lem23_span`)

`R1topNF F eW W B` and `Q2b1LNF G B` are, by definition, the blocks of `L23B.lem23_3a` and `L23B.lem23_3b`, and
`drowL`, `dcolL` are the corresponding span dimensions over `B ∈ L`. This file restates:

* `dcolL_R1top`: `d^col(R_{1,top}) = k_Q`, and `drowL_Q2b1L`: `d^row(Q_{2b,1L}) = k_R'` (for Phase A);
* `drowL_R1top_ge`: `d^row(R_{1,top}) ≥ 3 k_Q + s_Q − 2 r_{1Q} − z_{0Q}`;
* `dcolL_Q2b1L_ge`: `d^col(Q_{2b,1L}) ≥ 3 k_R' + s_R' − 2 r_{1R}' − z_{0R}'`;
* `lem23_span : stmt_lem23_span`.
-/

namespace KDV
namespace L23B

open Matrix Module MLNC SyzGen NF

variable {K : Type} [Field K]

section Wrap

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- `d^col(R_{1,top}) = k_Q`. -/
theorem dcolL_R1top (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) (hW : IsUnit W.det)
    (hlow : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hdcol : dcolL L (R1NF F) = kt) : dcolL L (R1topNF F eW W) = kt :=
  dcol_R1top F eW W hW hlow hdcol

/-- `d^row(Q_{2b,1L}) = k_R'`. -/
theorem drowL_Q2b1L (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''}
    {W : Matrix (Fin c) (Fin c) K} {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (G : NF23 L F eW W B₀' B₁' B₂') : drowL L (Q2b1LNF G) = G.kR :=
  drow_Q2b1L F G

/-- **`d^row(R_{1,top}) ≥ 3 k_Q + s_Q − 2 r_{1Q} − z_{0Q}`**. -/
theorem drowL_R1top_ge [IsAlgClosed K]
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L)
    (hrk : ∀ B ∈ L, B.rank ≤ r) (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (hW : IsUnit W.det) (hlow : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hdcol : dcolL L (R1NF F) = kt) :
    (3 * kt + Fintype.card (XI F.ε F.z0) : ℤ) - 2 * Fintype.card (YI F.ε) - F.z0 ≤ drowL L (R1topNF F eW W) := by
  have h : 3 * kt + Fintype.card (XI F.ε F.z0) ≤ 2 * Fintype.card (YI F.ε) + F.z0 + drowL L (R1topNF F eW W) :=
    lem23_3a hA hrk h₀ h₁ h₂ hspan F eW W hW hlow hdcol
  omega

/-- **`d^col(Q_{2b,1L}) ≥ 3 k_R' + s_R' − 2 r_{1R}' − z_{0R}'`**. -/
theorem dcolL_Q2b1L_ge [IsAlgClosed K] (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'')
    (W : Matrix (Fin c) (Fin c) K) (hRQ2 : ∀ B ∈ L, R2botNF F eW W B * Q21NF F B = 0)
    {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (h₀ : B₀' ∈ L) (h₁ : B₁' ∈ L) (h₂ : B₂' ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    (G : NF23 L F eW W B₀' B₁' B₂') :
    (3 * G.kR + Fintype.card (XI G.ε G.z0) : ℤ) - 2 * Fintype.card (YI G.ε) - G.z0 ≤ dcolL L (Q2b1LNF G) := by
  have h : 3 * G.kR + Fintype.card (XI G.ε G.z0) ≤ 2 * Fintype.card (YI G.ε) + G.z0 + dcolL L (Q2b1LNF G) :=
    lem23_3b F eW W hRQ2 h₀ h₁ h₂ hspan G
  omega

end Wrap

/-- **Lemma 2.3(3)**, the span bounds. -/
theorem lem23_span : stmt_lem23_span := by
  intro K _ _ r c b L hA hrk B₀ B₁ B₂ h₀ h₁ h₂ hspan F kt c'' eW W hW hlow hRQ2 _ hdcol B₀' B₁' B₂' h₀' h₁' h₂'
    hspan' _ _ G
  exact ⟨drowL_R1top_ge hA hrk h₀ h₁ h₂ hspan F eW W hW hlow hdcol,
    dcolL_Q2b1L_ge F eW W hRQ2 h₀' h₁' h₂' hspan' G⟩

end L23B
end KDV
