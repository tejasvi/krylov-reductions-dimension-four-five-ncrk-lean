import KDV.StageF
import KDV.SpecNF

/-!
# Lemma 2.3(3), Phase B: the abstract row-span bound for a block annihilating `Q12NF`

Both span bounds of Lemma 2.3(3),
`d_row(R_{1,top}) ≥ 3 k_Q + s_Q − 2 r_{1Q} − z_{0Q}` and `d_col(Q_{2b,1L}) ≥ 3 k_R' + s_R' − 2 r_{1R}' − z_{0R}'`,
are instances of one statement about a linear family `R(t, x, y) = t R₀ + x R₁ + y R₂` (rows `ι`, columns
`XI ε z₀ ⊕ YI ε`) with `R(t, x, y) Q12NF(t, x, y) = 0` identically (`drow_ge_Q12NF`):

`3 d_col(R) + s ≤ 2 r₁ + z₀ + d_row(R)`, with `s = |XI ε z₀|` and `r₁ = |YI ε|`.

The paper's argument (proofs of Lemmas 2.2(3), 2.3(3)) runs as follows. On the columns `XI ε z₀`, the identity reads
`R_a (t + P*(x, y)) + R_b (x L_x + y L_y) = 0`. Its `t²`- and `t`-coefficients give `R_{a,0} = 0` and
`R_{a,i} = −R_{b,0} L_i`, and its `t⁰`-part with Claim B gives `v R_{b,0} = 0 ⇒ v R_{b,1} = v R_{b,2} = 0`
(`StageF.tcoefG`, with the right inverse `StageF.hL_pad` of the padded `L`-form over `K(x, y)`). Then:
* `d_col(R) ≤ rank R_{b,0}` (`StageF.colspanG`);
* `3 rank R_{b,0} + Σ (ε_i + 1) ≤ d_row(R) + 2 r₁` (`StageF.drowG`, with the surjectivity of
  `(u₁, u₂) ↦ u₁ L_x + u₂ L_y` onto the `Σ (ε_i + 1)` non-padding columns, `StageF.covec_Lpad`).

For stage 1 apply it to `R_{1,top}`, where `d_col(R_{1,top}) = k_Q` comes from the row form. For stage 2 apply it to
`Q_{2b,1L}ᵀ` against `R_{2b,bot,2}ᵀ = Q12NF'`, where `d_col(Q_{2b,1L}ᵀ) = d_row(Q_{2b,1L}) = k_R'`.
`drow_ge_of_lin` restates the bound for a family `f(B)`, `B ∈ L`, given by a linear map `f` with `f(A) = 0` when
`L = span(A, B₀, B₁, B₂)` (`span_fam_eq`, `span_famT_eq`).
-/

namespace KDV
namespace L23B

open Matrix Module MLNC SyzGen NF

variable {K : Type} [Field K]

/-- A linear family `t R₀ + x R₁ + y R₂` with columns `XI ⊕ YI` is `(t A₀ + x A₁ + y A₂ | t B₀ + x B₁ + y B₂)`. -/
theorem fam_fromCols {ι X Y : Type} (R₀ R₁ R₂ : Matrix ι (X ⊕ Y) K) (t x y : K) :
    t • R₀ + x • R₁ + y • R₂ = Matrix.fromCols (t • R₀.toCols₁ + x • R₁.toCols₁ + y • R₂.toCols₁)
      (t • R₀.toCols₂ + x • R₁.toCols₂ + y • R₂.toCols₂) := by
  ext i (j | j) <;> simp [Matrix.toCols₁_apply, Matrix.toCols₂_apply, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr]

/-- **The abstract span bound**: if `R(t, x, y) = t R₀ + x R₁ + y R₂` annihilates `Q12NF ε z₀ n P₁ P₂ QQ₁ QQ₂` from
the left identically, then `3 d_col(R) + |XI ε z₀| ≤ 2 |YI ε| + z₀ + d_row(R)`. -/
theorem drow_ge_Q12NF [Infinite K] {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (ε : Fin m → ℕ) (z0 n : ℕ)
    (hε : ∀ i, 1 ≤ ε i) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K)
    (R₀ R₁ R₂ : Matrix ι (XI ε z0 ⊕ YI ε) K)
    (hR : ∀ t x y : K, (t • R₀ + x • R₁ + y • R₂) * Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0) :
    3 * finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
        Set.range (t • R₀ + x • R₁ + y • R₂).mulVecLin)) + Fintype.card (XI ε z0) ≤
      2 * Fintype.card (YI ε) + z0 + finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
        Set.range (t • R₀ + x • R₁ + y • R₂)ᵀ.mulVecLin)) := by
  -- the identity on the columns `XI ε z₀`
  have h : ∀ t x y : K, (t • R₀.toCols₁ + x • R₁.toCols₁ + y • R₂.toCols₁) *
      (t • (1 : Matrix (XI ε z0) (XI ε z0) K) + x • P₁ + y • P₂) +
      (t • R₀.toCols₂ + x • R₁.toCols₂ + y • R₂.toCols₂) *
        (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) = 0 := by
    intro t x y
    have e := congrArg Matrix.toCols₁ (hR t x y)
    rw [Q12NF, ← Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.mul_fromCols, Matrix.toCols₁_fromCols,
      fam_fromCols, Matrix.fromCols_mul_fromRows] at e
    rw [add_assoc (t • (1 : Matrix (XI ε z0) (XI ε z0) K))]
    exact e
  obtain ⟨hA₀, hA₁, hA₂, hB⟩ := StageF.tcoefG (StageF.hL_pad ε z0) h
  have hcol := StageF.colspanG hA₀ hA₁ hA₂ hB
  have hrow := StageF.drowG (Krylov.LpadX (K := K) ε z0) (Krylov.LpadY (K := K) ε z0)
    (StageF.covec_Lpad ε z0 hε) (B₁ := R₁.toCols₂) (B₂ := R₂.toCols₂) hA₀ hA₁ hA₂
  have e1 : Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range (t • R₀ + x • R₁ + y • R₂).mulVecLin) =
      Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range (Matrix.fromCols
        (t • R₀.toCols₁ + x • R₁.toCols₁ + y • R₂.toCols₁)
        (t • R₀.toCols₂ + x • R₁.toCols₂ + y • R₂.toCols₂)).mulVecLin) := by
    congr 1
    exact Set.iUnion_congr fun t => Set.iUnion_congr fun x => Set.iUnion_congr fun y => by rw [fam_fromCols]
  have e2 : Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range (t • R₀ + x • R₁ + y • R₂)ᵀ.mulVecLin) =
      Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range (Matrix.fromCols
        (t • R₀.toCols₁ + x • R₁.toCols₁ + y • R₂.toCols₁)
        (t • R₀.toCols₂ + x • R₁.toCols₂ + y • R₂.toCols₂))ᵀ.mulVecLin) := by
    congr 1
    exact Set.iUnion_congr fun t => Set.iUnion_congr fun x => Set.iUnion_congr fun y => by rw [fam_fromCols]
  have hcol' : finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range (t • R₀ + x • R₁ + y • R₂).mulVecLin)) ≤ R₀.toCols₂.rank := by
    rw [e1]
    exact hcol
  have hrow' : 3 * R₀.toCols₂.rank + Fintype.card (Σ i, Fin (ε i + 1)) ≤
      finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
        Set.range (t • R₀ + x • R₁ + y • R₂)ᵀ.mulVecLin)) + 2 * Fintype.card (YI ε) := by
    rw [e2]
    exact hrow
  have hcard : Fintype.card (XI ε z0) = Fintype.card (Σ i, Fin (ε i + 1)) + z0 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-! ### Families over `L = span(A, B₀, B₁, B₂)` -/

section Families

variable {X : Type} [AddCommGroup X] [Module K X] {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
/-- Under `L = span(A, B₀, B₁, B₂)` and `f(A) = 0`, the members `f(B)`, `B ∈ L`, are the
`t f(B₀) + x f(B₁) + y f(B₂)`. -/
theorem fam_mem_iff (L : Submodule K X) {A B₀ B₁ B₂ : X} (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K, B = s • A + t • B₀ + x • B₁ + y • B₂) (f : X →ₗ[K] Matrix ι κ K)
    (hfA : f A = 0) (M : Matrix ι κ K) :
    (∃ B ∈ L, f B = M) ↔ ∃ t x y : K, t • f B₀ + x • f B₁ + y • f B₂ = M := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    refine ⟨t, x, y, ?_⟩
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hfA, smul_zero, zero_add]
  · rintro ⟨t, x, y, rfl⟩
    refine ⟨t • B₀ + x • B₁ + y • B₂, L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂),
      ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul]

omit [Fintype ι] in
/-- The column spaces of `f(B)`, `B ∈ L`, span the same space as those of the linear family. -/
theorem span_fam_eq (L : Submodule K X) {A B₀ B₁ B₂ : X} (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K, B = s • A + t • B₀ + x • B₁ + y • B₂) (f : X →ₗ[K] Matrix ι κ K)
    (hfA : f A = 0) :
    Submodule.span K (⋃ B ∈ (L : Set X), Set.range (f B).mulVecLin) =
      Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range (t • f B₀ + x • f B₁ + y • f B₂).mulVecLin) := by
  congr 1
  ext w
  simp only [Set.mem_iUnion, Set.mem_range, SetLike.mem_coe, exists_prop]
  constructor
  · rintro ⟨B, hB, v, rfl⟩
    obtain ⟨t, x, y, e⟩ := (fam_mem_iff L h₀ h₁ h₂ hspan f hfA (f B)).mp ⟨B, hB, rfl⟩
    exact ⟨t, x, y, v, by rw [e]⟩
  · rintro ⟨t, x, y, v, rfl⟩
    obtain ⟨B, hB, e⟩ := (fam_mem_iff L h₀ h₁ h₂ hspan f hfA _).mpr ⟨t, x, y, rfl⟩
    exact ⟨B, hB, v, by rw [e]⟩

omit [Fintype κ] in
/-- The row spaces of `f(B)`, `B ∈ L`, span the same space as those of the linear family. -/
theorem span_famT_eq (L : Submodule K X) {A B₀ B₁ B₂ : X} (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K, B = s • A + t • B₀ + x • B₁ + y • B₂) (f : X →ₗ[K] Matrix ι κ K)
    (hfA : f A = 0) :
    Submodule.span K (⋃ B ∈ (L : Set X), Set.range (f B)ᵀ.mulVecLin) =
      Submodule.span K (⋃ (t : K) (x : K) (y : K), Set.range (t • f B₀ + x • f B₁ + y • f B₂)ᵀ.mulVecLin) := by
  congr 1
  ext w
  simp only [Set.mem_iUnion, Set.mem_range, SetLike.mem_coe, exists_prop]
  constructor
  · rintro ⟨B, hB, v, rfl⟩
    obtain ⟨t, x, y, e⟩ := (fam_mem_iff L h₀ h₁ h₂ hspan f hfA (f B)).mp ⟨B, hB, rfl⟩
    exact ⟨t, x, y, v, by rw [e]⟩
  · rintro ⟨t, x, y, v, rfl⟩
    obtain ⟨B, hB, e⟩ := (fam_mem_iff L h₀ h₁ h₂ hspan f hfA _).mpr ⟨t, x, y, rfl⟩
    exact ⟨B, hB, v, by rw [e]⟩

end Families

/-- **The span bound for a family over `L`**: if `f` is linear with `f(A) = 0`, `L = span(A, B₀, B₁, B₂)` and
`f(t B₀ + x B₁ + y B₂) Q12NF(t, x, y) = 0` identically, then
`3 d_col(f(L)) + |XI ε z₀| ≤ 2 |YI ε| + z₀ + d_row(f(L))`. -/
theorem drow_ge_of_lin [Infinite K] {X : Type} [AddCommGroup X] [Module K X] {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Submodule K X) {A B₀ B₁ B₂ : X} (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K, B = s • A + t • B₀ + x • B₁ + y • B₂) {m : ℕ} (ε : Fin m → ℕ) (z0 n : ℕ)
    (hε : ∀ i, 1 ≤ ε i) (P₁ P₂ : Matrix (XI ε z0) (XI ε z0) K) (QQ₁ QQ₂ : Matrix (XI ε z0) (Fin n) K)
    (f : X →ₗ[K] Matrix ι (XI ε z0 ⊕ YI ε) K) (hfA : f A = 0)
    (hR : ∀ t x y : K, f (t • B₀ + x • B₁ + y • B₂) * Q12NF ε z0 n P₁ P₂ QQ₁ QQ₂ t x y = 0) :
    3 * finrank K (Submodule.span K (⋃ B ∈ (L : Set X), Set.range (f B).mulVecLin)) + Fintype.card (XI ε z0) ≤
      2 * Fintype.card (YI ε) + z0 + finrank K (Submodule.span K (⋃ B ∈ (L : Set X), Set.range (f B)ᵀ.mulVecLin)) := by
  rw [span_fam_eq L h₀ h₁ h₂ hspan f hfA, span_famT_eq L h₀ h₁ h₂ hspan f hfA]
  refine drow_ge_Q12NF ε z0 n hε P₁ P₂ QQ₁ QQ₂ (f B₀) (f B₁) (f B₂) fun t x y => ?_
  have e : t • f B₀ + x • f B₁ + y • f B₂ = f (t • B₀ + x • B₁ + y • B₂) := by
    rw [map_add, map_add, map_smul, map_smul, map_smul]
  rw [e]
  exact hR t x y

end L23B
end KDV
