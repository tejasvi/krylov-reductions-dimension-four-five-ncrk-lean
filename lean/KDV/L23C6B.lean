import KDV.L23C6A
import KDV.L23MA

/-!
# The `z₀`-elimination bound: the compression of `Q`

For a family of matrices `M = (X  Q₁₂(t, x, y); Y  0)` (rows `S₁ ⊕ F^{p'}`, columns `F^q ⊕ (X ⊕ F^n)`, with `Q₁₂` in
the normal form `NF.Q12NF`), covering the `z₀` rows `Z₀` and the `q + |S_right|` columns `F^q ⊕ S_right` leaves
`(H(x, y); 0)` with `H = (P*_{S_right, Z₀} | Q*_{Q, S_right})` (`hasComp_Qform`). The pencil `H` spans a space of
dimension `≤ 2`, so `[Tom26c, Theorem 1.4(1)]` turns the rank bound `rank H(x, y) ≤ |S_right| − |κ|` of `L23C6A` into
a compression (`hasComp_Hpen`), and altogether the family has a compression of size
`q + s + (s − z₀ − |κ|)` (`hasComp_z0`), `s = |X| = |S_right| + z₀`.
-/

namespace KDV
namespace L23C6

open Matrix Module SyzGen MLNC

variable {K : Type} [Field K]

theorem hasComp_mono_set {m n : Type} [Fintype m] [Fintype n] {S S' : Set (Matrix m n K)} {k : ℕ}
    (h : Popcount.HasComp S' k) (hS : S ⊆ S') : Popcount.HasComp S k := by
  obtain ⟨U, V, hUV, hk⟩ := h
  exact ⟨U, V, fun A hA => hUV A (hS hA), hk⟩

/-- Rows `((α ⊕ β) ⊕ γ) ⊕ δ` reordered as `β ⊕ (α ⊕ (γ ⊕ δ))`. -/
def rowE (α β γ δ : Type) : ((α ⊕ β) ⊕ γ) ⊕ δ ≃ β ⊕ (α ⊕ (γ ⊕ δ)) where
  toFun
    | .inl (.inl (.inl a)) => .inr (.inl a)
    | .inl (.inl (.inr b)) => .inl b
    | .inl (.inr c) => .inr (.inr (.inl c))
    | .inr d => .inr (.inr (.inr d))
  invFun
    | .inl b => .inl (.inl (.inr b))
    | .inr (.inl a) => .inl (.inl (.inl a))
    | .inr (.inr (.inl c)) => .inl (.inr c)
    | .inr (.inr (.inr d)) => .inr d
  left_inv x := by rcases x with ((a | b) | c) | d <;> rfl
  right_inv x := by rcases x with b | a | c | d <;> rfl

/-- Columns `α ⊕ ((β ⊕ γ) ⊕ δ)` reordered as `(α ⊕ β) ⊕ (γ ⊕ δ)`. -/
def colE (α β γ δ : Type) : α ⊕ ((β ⊕ γ) ⊕ δ) ≃ (α ⊕ β) ⊕ (γ ⊕ δ) where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (.inl (.inl b)) => .inl (.inr b)
    | .inr (.inl (.inr c)) => .inr (.inl c)
    | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr b) => .inr (.inl (.inl b))
    | .inr (.inl c) => .inr (.inl (.inr c))
    | .inr (.inr d) => .inr (.inr d)
  left_inv x := by rcases x with a | (b | c) | d <;> rfl
  right_inv x := by rcases x with (a | b) | c | d <;> rfl

variable {m : ℕ} {ε : Fin m → ℕ} {z0 n : ℕ}

/-- **The pencil `H`**: the family `H(x, y)` spans a space of dimension `≤ 2`, so by `[Tom26c, Theorem 1.4(1)]` it
has a compression of size `k` when every `H(x, y)` has rank `≤ k`. -/
theorem hasComp_Hpen [IsAlgClosed K] (h2 : H_dim2) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K)
    (QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K) {k : ℕ} (hk : ∀ x y : K, (Hpen P₁ P₂ QQ₁ QQ₂ x y).rank ≤ k) :
    Popcount.HasComp (Set.range fun v : K × K => Hpen P₁ P₂ QQ₁ QQ₂ v.1 v.2) k := by
  let e₁ := Fintype.equivFin (Σ i, Fin (ε i + 1))
  let e₂ := Fintype.equivFin (Fin z0 ⊕ Fin n)
  let f : (Fin 2 → K) →ₗ[K]
      Matrix (Fin (Fintype.card (Σ i, Fin (ε i + 1)))) (Fin (Fintype.card (Fin z0 ⊕ Fin n))) K :=
    (LinearMap.proj 0).smulRight (Matrix.reindex e₁ e₂ (Hpen P₁ P₂ QQ₁ QQ₂ 1 0)) +
      (LinearMap.proj 1).smulRight (Matrix.reindex e₁ e₂ (Hpen P₁ P₂ QQ₁ QQ₂ 0 1))
  have hf : ∀ v, f v = Matrix.reindex e₁ e₂ (Hpen P₁ P₂ QQ₁ QQ₂ (v 0) (v 1)) := fun v => by
    rw [Hpen_eq P₁ P₂ QQ₁ QQ₂ (v 0) (v 1)]
    ext i j
    simp [f]
  have hdim : finrank K (LinearMap.range f) ≤ 2 := (LinearMap.finrank_range_le f).trans (by simp)
  have hn := h2 K _ _ (LinearMap.range f) hdim
  have hle : ncrkOver K (LinearMap.range f : Set (Matrix (Fin (Fintype.card (Σ i, Fin (ε i + 1))))
      (Fin (Fintype.card (Fin z0 ⊕ Fin n))) K)) ≤ k := by
    rw [hn]
    refine csSup_le ⟨0, 0, (LinearMap.range f).zero_mem, Matrix.rank_zero⟩ ?_
    rintro _ ⟨M, ⟨v, rfl⟩, rfl⟩
    show (f v).rank ≤ k
    rw [hf, Matrix.rank_reindex]
    exact hk _ _
  refine Residual.hasComp_of_reindex e₁ e₂ _ (hasComp_mono_set ((Popcount.hasComp_ncrk _).mono hle) ?_)
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨![v.1, v.2], by rw [hf]; rfl⟩

/-- **The compression of `Q`**: covering the rows `Z₀` and the columns `F^q ⊕ S_right` leaves `(H; 0)`. -/
theorem hasComp_Qform {p' q : ℕ} (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K)
    (S : Set (Matrix ((XI ε z0 ⊕ YI ε) ⊕ Fin p') (Fin q ⊕ (XI ε z0 ⊕ Fin n)) K))
    (hS : ∀ M ∈ S, ∃ (X : Matrix (XI ε z0 ⊕ YI ε) (Fin q) K) (Y : Matrix (Fin p') (Fin q) K) (t x y : K),
      M = Matrix.fromBlocks X (NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y) Y 0) {k : ℕ}
    (hH : Popcount.HasComp (Set.range fun v : K × K => Hpen P₁ P₂ QQ₁ QQ₂ v.1 v.2) k) :
    Popcount.HasComp S (q + Fintype.card (XI ε z0) + k) := by
  let eR := rowE (Σ i, Fin (ε i + 1)) (Fin z0) (YI ε) (Fin p')
  let eC := colE (Fin q) (Σ i, Fin (ε i + 1)) (Fin z0) (Fin n)
  refine Residual.hasComp_of_reindex eR eC S ?_
  have h3 := L23M.hasComp_fromRows_zero (m₂ := YI ε ⊕ Fin p') _ hH
  have h4 : Popcount.HasComp ((fun X : Matrix ((Σ i, Fin (ε i + 1)) ⊕ (YI ε ⊕ Fin p'))
      ((Fin q ⊕ (Σ i, Fin (ε i + 1))) ⊕ (Fin z0 ⊕ Fin n)) K => X.toCols₂) ''
      ((fun X : Matrix (Fin z0 ⊕ ((Σ i, Fin (ε i + 1)) ⊕ (YI ε ⊕ Fin p')))
        ((Fin q ⊕ (Σ i, Fin (ε i + 1))) ⊕ (Fin z0 ⊕ Fin n)) K => X.toRows₂) ''
        ((Matrix.reindex eR eC) '' S))) k := by
    refine hasComp_mono_set h3 ?_
    rintro _ ⟨_, ⟨_, ⟨M, hM, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨X, Y, t, x, y, rfl⟩ := hS M hM
    refine ⟨Hpen P₁ P₂ QQ₁ QQ₂ x y, ⟨(x, y), rfl⟩, ?_⟩
    ext i j
    rcases i with a | yy | p <;> rcases j with c | d <;>
      simp [eR, eC, rowE, colE, NF.Q12NF, Hpen, Krylov.LpadX, Krylov.LpadY]
  have h5 := L23M.hasComp_of_toCols₂ _ h4
  have h6 := L23M.hasComp_of_toRows₂ _ h5
  refine h6.mono ?_
  simp only [Fintype.card_fin, Fintype.card_sum]
  omega

/-- **The `z₀`-elimination compression**: if `R(t, x, y) Q₁₂(t, x, y) ≡ 0` (rows `κ`, no common left kernel), the
family `(X  Q₁₂; Y  0)` has a compression of size `q + s + (|S_right| − |κ|)`. -/
theorem hasComp_z0 [IsAlgClosed K] (h2 : H_dim2) (hε : ∀ i, 1 ≤ ε i) {p' q : ℕ} {κ : Type} [Fintype κ]
    {P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K} {QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K}
    {R₀ R₁ R₂ : Matrix κ (XI ε z0 ⊕ YI ε) K}
    (hRQ : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0)
    (hfull : ∀ u : κ → K, u ᵥ* R₀ = 0 → u ᵥ* R₁ = 0 → u ᵥ* R₂ = 0 → u = 0)
    (S : Set (Matrix ((XI ε z0 ⊕ YI ε) ⊕ Fin p') (Fin q ⊕ (XI ε z0 ⊕ Fin n)) K))
    (hS : ∀ M ∈ S, ∃ (X : Matrix (XI ε z0 ⊕ YI ε) (Fin q) K) (Y : Matrix (Fin p') (Fin q) K) (t x y : K),
      M = Matrix.fromBlocks X (NF.Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y) Y 0) :
    Popcount.HasComp S (q + Fintype.card (XI ε z0) +
      (Fintype.card (Σ i, Fin (ε i + 1)) - Fintype.card κ)) := by
  have hrk := rank_Rb_eq hε hRQ hfull
  refine hasComp_Qform P₁ P₂ QQ₁ QQ₂ S hS (hasComp_Hpen h2 P₁ P₂ QQ₁ QQ₂ fun x y => ?_)
  have := rank_Hpen_add_le hε hRQ x y
  omega

end L23C6
end KDV
