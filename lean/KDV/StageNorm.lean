import KDV.KrylovX3
import KDV.KrylovNF
import KDV.LBlock
import KDV.Spec6

/-!
# Normalizing a pair space for the Krylov loop

Let `W` be a space of pairs `(Q, R) ∈ Mat_{ρ × β}(K) × Mat_{γ × ρ}(K)` with `r_Q = crk Q(W) ≥ 1`. Pick `w₀ ∈ W`
with `rank Q(w₀) = r_Q`, invertible `U₁, V₁` with `U₁ Q(w₀) V₁ = diag(I_{r_Q}, 0)` (after reindexing
`Fin ρ ≃ Fin r_Q ⊕ Fin c'` and `Fin β ≃ Fin r_Q ⊕ Fin b'`), and extend `w₀` to a spanning triple `(w₀, w₁, w₂)` of
`W` (`Norm`, `exists_norm`). Put `Φ(w) = U₁ Q(w) V₁` and `Ψ(w) = R(w) U₁⁻¹` (reindexed). Then `Ψ(w) Φ(w) = 0` when
`R(w) Q(w) = 0` (`Ψ_mul_Φ`), and the space `Q' = Φ(W)` contains `A = diag(I, 0)`, has dimension `≤ dim W`, all
ranks `≤ r_Q`, and every member is `t A + x Φ(w₁) + y Φ(w₂)` (`setup`).
-/

namespace KDV
namespace StageN

open Matrix Module MLNC Krylov

variable {K : Type} [Field K] {ρ β γ : ℕ}

/-- A nonzero vector of a space of dimension `≤ 3` extends to a spanning triple. -/
theorem exists_span3 {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] {W : Submodule K M}
    {a : M} (ha : a ∈ W) (ha0 : a ≠ 0) (hdim : finrank K W ≤ 3) :
    ∃ w₁ w₂ : M, w₁ ∈ W ∧ w₂ ∈ W ∧ ∀ w ∈ W, ∃ t x y : K, w = t • a + x • w₁ + y • w₂ := by
  let a' : W := ⟨a, ha⟩
  have ha' : a' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hW : finrank K (W ⧸ (K ∙ a')) ≤ 2 := by
    have h1 := Submodule.finrank_quotient_add_finrank (K ∙ a')
    have h2 : finrank K (K ∙ a') = 1 := finrank_span_singleton ha'
    omega
  let bW := Module.finBasis K (W ⧸ (K ∙ a'))
  choose lift hlift using Submodule.mkQ_surjective (K ∙ a')
  let w₁ : W ⧸ (K ∙ a') := if h : 0 < finrank K (W ⧸ (K ∙ a')) then bW ⟨0, h⟩ else 0
  let w₂ : W ⧸ (K ∙ a') := if h : 1 < finrank K (W ⧸ (K ∙ a')) then bW ⟨1, h⟩ else 0
  have hspan : ∀ q : W ⧸ (K ∙ a'), q ∈ Submodule.span K {w₁, w₂} := by
    intro q
    have hq : q ∈ Submodule.span K (Set.range bW) := by
      rw [bW.span_eq]
      exact Submodule.mem_top
    refine Submodule.span_mono ?_ hq
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hi2 : i < 2 := lt_of_lt_of_le hi hW
    interval_cases i
    · exact Or.inl (by simp [w₁, hi])
    · exact Or.inr (by simp [w₂, hi])
  refine ⟨(lift w₁ : M), lift w₂, (lift w₁).2, (lift w₂).2, ?_⟩
  intro w hw
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp (hspan ((K ∙ a').mkQ ⟨w, hw⟩))
  have hmem : (⟨w, hw⟩ : W) - x • lift w₁ - y • lift w₂ ∈ (K ∙ a') := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have e : (K ∙ a').mkQ ((⟨w, hw⟩ : W) - x • lift w₁ - y • lift w₂) = 0 := by
      rw [map_sub, map_sub, map_smul, map_smul, hlift, hlift, ← hxy]
      abel
    exact e
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨t, x, y, ?_⟩
  have e := congrArg Subtype.val ht
  simp only [SetLike.val_smul, Submodule.coe_sub] at e
  rw [show t • a = w - x • (lift w₁ : M) - y • (lift w₂ : M) from e]
  abel

/-- Pairs `(Q, R)`. -/
abbrev Pr (K : Type) [Field K] (ρ β γ : ℕ) := Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K

/-- **Normalization data** of a pair space. -/
structure Norm (W : Submodule K (Pr K ρ β γ)) where
  rq : ℕ
  c' : ℕ
  b' : ℕ
  er : Fin ρ ≃ Fin rq ⊕ Fin c'
  eb : Fin β ≃ Fin rq ⊕ Fin b'
  U₁ : Matrix (Fin ρ) (Fin ρ) K
  V₁ : Matrix (Fin β) (Fin β) K
  hU₁ : IsUnit U₁.det
  hV₁ : IsUnit V₁.det
  w₀ : Pr K ρ β γ
  w₁ : Pr K ρ β γ
  w₂ : Pr K ρ β γ
  hw₀ : w₀ ∈ W
  hw₁ : w₁ ∈ W
  hw₂ : w₂ ∈ W
  hspan : ∀ w ∈ W, ∃ t x y : K, w = t • w₀ + x • w₁ + y • w₂
  hA : U₁ * w₀.1 * V₁ = (Matrix.fromBlocks (1 : Matrix (Fin rq) (Fin rq) K) 0 0 0).submatrix er eb
  hrank : ∀ w ∈ W, w.1.rank ≤ rq
  hpos : 1 ≤ rq

variable {W : Submodule K (Pr K ρ β γ)}

namespace Norm

variable (N : Norm W)

/-- `Φ(w) = U₁ Q(w) V₁`, reindexed. -/
def Φ : Pr K ρ β γ →ₗ[K] Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K where
  toFun w := (N.U₁ * w.1 * N.V₁).submatrix N.er.symm N.eb.symm
  map_add' w w' := by
    ext i j
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' a w := by
    ext i j
    simp [Matrix.mul_smul, Matrix.smul_mul]

/-- `Ψ(w) = R(w) U₁⁻¹`, reindexed. -/
noncomputable def Ψ : Pr K ρ β γ →ₗ[K] Matrix (Fin γ) (Fin N.rq ⊕ Fin N.c') K where
  toFun w := (w.2 * N.U₁⁻¹).submatrix id N.er.symm
  map_add' w w' := by
    ext i j
    simp [Matrix.add_mul]
  map_smul' a w := by
    ext i j
    simp [Matrix.smul_mul]

theorem Φ_apply (w : Pr K ρ β γ) : N.Φ w = (N.U₁ * w.1 * N.V₁).submatrix N.er.symm N.eb.symm := rfl

theorem Ψ_apply (w : Pr K ρ β γ) : N.Ψ w = (w.2 * N.U₁⁻¹).submatrix id N.er.symm := rfl

/-- `Q(w) = U₁⁻¹ Φ(w) V₁⁻¹` (reindexed back). -/
theorem fst_eq (w : Pr K ρ β γ) : w.1 = N.U₁⁻¹ * (N.Φ w).submatrix N.er N.eb * N.V₁⁻¹ := by
  rw [Φ_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ N.hV₁, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ N.hU₁, Matrix.one_mul]

theorem Ψ_mul_Φ {w : Pr K ρ β γ} (hw : w.2 * w.1 = 0) : N.Ψ w * N.Φ w = 0 := by
  rw [Ψ_apply, Φ_apply, Matrix.submatrix_mul_equiv]
  have e : w.2 * N.U₁⁻¹ * (N.U₁ * w.1 * N.V₁) = w.2 * w.1 * N.V₁ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc N.U₁⁻¹ N.U₁, Matrix.nonsing_inv_mul _ N.hU₁, Matrix.one_mul]
  rw [e, hw, Matrix.zero_mul]
  rfl

theorem Φ_w₀ : N.Φ N.w₀ = Aq K N.rq N.c' N.b' := by
  rw [Φ_apply, N.hA, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm,
    Matrix.submatrix_id_id]

theorem rank_Φ (w : Pr K ρ β γ) : (N.Φ w).rank = w.1.rank := by
  rw [Φ_apply, Matrix.rank_submatrix, Matrix.rank_mul_eq_left_of_isUnit_det _ _ N.hV₁,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ N.hU₁]

/-- The normalized space `Q' = Φ(W)`. -/
def Qn : Submodule K (Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K) := W.map N.Φ

theorem Aq_mem : Aq K N.rq N.c' N.b' ∈ N.Qn := ⟨N.w₀, N.hw₀, N.Φ_w₀⟩

theorem rank_le : ∀ B ∈ N.Qn, B.rank ≤ N.rq := by
  rintro _ ⟨w, hw, rfl⟩
  rw [rank_Φ]
  exact N.hrank w hw

theorem finrank_Qn : finrank K N.Qn ≤ finrank K W := Submodule.finrank_map_le _ _

/-- Every member of `Q'` is `t A + x Φ(w₁) + y Φ(w₂)`. -/
def setup : Setup N.Qn where
  B₁ := N.Φ N.w₁
  B₂ := N.Φ N.w₂
  hB₁ := Submodule.mem_map_of_mem N.hw₁
  hB₂ := Submodule.mem_map_of_mem N.hw₂
  hspan := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, x, y, rfl⟩ := N.hspan w hw
    exact ⟨t, x, y, by rw [map_add, map_add, map_smul, map_smul, map_smul, Φ_w₀]⟩

theorem setup_B₁ : N.setup.B₁ = N.Φ N.w₁ := rfl

theorem setup_B₂ : N.setup.B₂ = N.Φ N.w₂ := rfl

/-- `Φ(t w₀ + x w₁ + y w₂) = t A + x B₁ + y B₂`. -/
theorem Φ_lin (t x y : K) :
    N.Φ (t • N.w₀ + x • N.w₁ + y • N.w₂) = t • Aq K N.rq N.c' N.b' + x • N.setup.B₁ + y • N.setup.B₂ := by
  rw [map_add, map_add, map_smul, map_smul, map_smul, Φ_w₀, setup_B₁, setup_B₂]

end Norm

/-- **Normalization exists** when `r_Q ≥ 1`. -/
theorem exists_norm (hdim : finrank K W ≤ 3)
    (hpos : 1 ≤ sSup ((fun w : Pr K ρ β γ => w.1.rank) '' (W : Set (Pr K ρ β γ)))) :
    ∃ N : Norm W, N.rq = sSup ((fun w : Pr K ρ β γ => w.1.rank) '' (W : Set (Pr K ρ β γ))) := by
  have hbdd : BddAbove ((fun w : Pr K ρ β γ => w.1.rank) '' (W : Set (Pr K ρ β γ))) :=
    ⟨ρ, by rintro _ ⟨w, -, rfl⟩; simpa using w.1.rank_le_card_height⟩
  obtain ⟨w₀, hw₀, hr₀⟩ := Nat.sSup_mem (s := (fun w : Pr K ρ β γ => w.1.rank) '' (W : Set (Pr K ρ β γ)))
    ⟨_, _, W.zero_mem, rfl⟩ hbdd
  have hr₀' : w₀.1.rank = sSup ((fun w : Pr K ρ β γ => w.1.rank) '' (W : Set (Pr K ρ β γ))) := hr₀
  obtain ⟨ρ₀, c', b', U₁, V₁, er, eb, hU, hV, hNF⟩ := Residual.exists_rect_normal_form w₀.1
  have hρ₀ : ρ₀ = w₀.1.rank := by
    have h1 : (U₁ * w₀.1 * V₁).rank = w₀.1.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU]
    rw [hNF, Matrix.rank_submatrix, LBlock.rank_fromBlocks_zero, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  have hw0ne : w₀ ≠ 0 := by
    intro h
    rw [h] at hr₀'
    simp only [Prod.fst_zero, Matrix.rank_zero] at hr₀'
    omega
  obtain ⟨w₁, w₂, hw₁, hw₂, hsp⟩ := exists_span3 hw₀ hw0ne hdim
  refine ⟨⟨ρ₀, c', b', er, eb, U₁, V₁, hU, hV, w₀, w₁, w₂, hw₀, hw₁, hw₂, hsp, hNF, fun w hw => ?_, ?_⟩, ?_⟩
  · rw [hρ₀, hr₀']
    exact le_csSup hbdd ⟨w, hw, rfl⟩
  · omega
  · show ρ₀ = _
    omega

end StageN
end KDV
