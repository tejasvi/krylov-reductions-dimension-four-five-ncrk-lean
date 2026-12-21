import KDV.ParamsStage
import KDV.ResTilde

/-!
# The inequalities from Lemma 2.3(3)–(5)

In the setting of `KDV.ParamsStage` (first-stage compression `(U, V)` with coordinates `D₁`, `DC`; second-stage
compression `(U₂, V₂)` of `R₂bot(L)ᵀ` with coordinates `D₂`; `R_low = G₁ᵀ R₂bot T₁ᵀ`):

* `tilde_ineqs` — (xvi), (xvii): Lemma 2.3(5) (`ResTilde.resTilde`) with `Π = E₁(D₂)ᵀ`, `M = G₁(D₂)ᵀ T₂_C`.
* `bounds_ineqs` — (xiii), (s-xiv): the residual bounds (`ResBounds.N_bounds`) for the compression
  `(U_max(V'), V')`, `V' = V ⊔ E₂(V₂^⊥)`, where `q ≤ k_R'` (`codim_maxU_le`), `p' ≤ dim V₂` and
  `d_col(Q₂₁') ≥ d_col(E₁(D₂)ᵀ Q₂₁)` (`colDim_factor`).
* `sii_ineq` — (s-ii): `d_col R ≤ 4 k_Q + 4 r_R' + 2 s_R' − 3N`: `d_col R ≤ k_Q + d_col R₂bot`,
  `d_col R₂bot ≤ (codim U₂) + d_col R_low` (project by `G₁ᵀ`), `crk R_low ≤ s'`,
  `ncrk R₂bot ≤ ncrk R_low + codim U₂` (lift compressions), and `[Tom26c, Theorem 1.4(3)]` for `R_low(L)`.
-/

namespace KDV.Params

open Matrix Module MLNC KDV.Residual KDV.EightFifths KDV.Alpha5 KDV.ResBounds KDV.Stage1 KDV.ResTilde

variable {K : Type} [Field K] {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-! ### Spans -/

/-- `C = span ⋃ R(B) V ⊆ span ⋃ im R(B) E₁'` for adapted coordinates `D'` of a compression with `V ⊆ V'`. -/
theorem Csp_le_colSpan (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    {U' : Submodule K (Fin b → K)} {V' : Submodule K (Fin r → K)} (D : Coords r b U' V') (hVV : V ≤ V') :
    Csp L V ≤ colSpan (R1 D L) := by
  unfold Csp
  rw [Submodule.span_le]
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨B, hB, v, hv, rfl⟩ := hx
  apply Submodule.subset_span
  simp only [Set.mem_iUnion]
  refine ⟨_, ⟨B, hB, rfl⟩, D.T₁ *ᵥ v, ?_⟩
  show (B.toBlocks₂₁ * D.E₁) *ᵥ (D.T₁ *ᵥ v) = B.toBlocks₂₁ *ᵥ v
  rw [← Matrix.mulVec_mulVec, mem_eq D (hVV hv)]

/-- `S₂ ⊆ d_row` span of `E₁(D₂)ᵀ Q₂₁`. -/
theorem S2_le_rowSpan (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) (D₁ : Coords r b U V)
    {β : ℕ} {U₂ : Submodule K (Fin β → K)} {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' β U₂ V₂) :
    S2 L D₁ V₂ ≤ rowSpan (PQ21 D₁ D₂.E₁ᵀ L) := by
  unfold S2
  rw [Submodule.span_le]
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨B, hB, v, hv, rfl⟩ := hx
  apply Submodule.subset_span
  simp only [Set.mem_iUnion]
  refine ⟨_, ⟨B, hB, rfl⟩, D₂.T₁ *ᵥ v, ?_⟩
  show (D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂)ᵀ *ᵥ (D₂.T₁ *ᵥ v) = (D₁.T₂ * B.toBlocks₁₂ * D₁.G₂)ᵀ *ᵥ v
  have e : (D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂)ᵀ = (D₁.T₂ * B.toBlocks₁₂ * D₁.G₂)ᵀ * D₂.E₁ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [e, ← Matrix.mulVec_mulVec, mem_eq D₂ hv]

/-! ### (xvi), (xvii) -/

/-- **(xvi), (xvii)** from Lemma 2.3(5). -/
theorem tilde_ineqs (h3 : H_span3) [IsAlgClosed K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hr : 1 ≤ r)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V))
    {U₂ : Submodule K (Fin DC.p' → K)} {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' DC.p' U₂ V₂)
    (hQ₂ : ∀ B ∈ L, ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) {s r1 z0 s' r1' z0' : ℕ}
    (hV : finrank K V ≤ s + r1) (hc : ∃ B ∈ L, s ≤ finrank K (U.map B.toBlocks₁₂.mulVecLin))
    (hg1 : 3 * finrank K (Csp L V) + s ≤ 2 * r1 + z0 + rowDim (R1 D₁ L))
    (hV₂ : finrank K V₂ ≤ s' + r1') (hc₂ : ∃ B ∈ L, s' ≤ finrank K (U₂.map (R₂botLin D₁ DC B)ᵀ.mulVecLin))
    (hg2 : 3 * finrank K (S2 L D₁ V₂) + s' ≤ 2 * r1' + z0' + colDim ((fun B : Matrix (Fin r ⊕ Fin c)
      (Fin r ⊕ Fin b) K => D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂) '' (L : Set _))) :
    3 * ((ncrkB L : ℤ) - r) + 3 * s + 4 * s' + finrank K (Csp L V) + 3 * finrank K (S2 L D₁ V₂) - 3 * r1 -
        5 * r1' - z0' ≤ 3 * r ∧
      3 * ((ncrkB L : ℤ) - r) + 4 * s + 3 * s' + 3 * finrank K (Csp L V) + finrank K (S2 L D₁ V₂) - 5 * r1 -
        3 * r1' - z0 ≤ 3 * r := by
  have hs : ∃ B ∈ L, s ≤ (D₁.T₁ * B.toBlocks₁₂ * D₁.G₁).rank := by
    obtain ⟨B, hB, h⟩ := hc
    exact ⟨B, hB, h.trans (finrank_map_U_le D₁ (hQ B hB))⟩
  have hσ : ∃ B ∈ L, s' ≤ (rlowLin D₁ DC D₂ B).rank := by
    obtain ⟨B, hB, h⟩ := hc₂
    exact ⟨B, hB, h.trans (rank_rlow_ge L D₁ DC D₂ (hQ₂ B hB))⟩
  have hPm : ∃ Pm' : Matrix (Fin D₁.p') (Fin (finrank K V₂)) K, D₂.E₁ᵀ * Pm' = 1 :=
    ⟨D₂.T₁ᵀ, by rw [← Matrix.transpose_mul, D₂.hT₁E₁, Matrix.transpose_one]⟩
  obtain ⟨-, -, -, -, H5a, H5b⟩ := resTilde h3 L hdim hA hrk hr hQ D₁ D₂.E₁ᵀ hPm (D₂.G₁ᵀ * DC.T₂)
    (rlowLin D₁ DC D₂) (hM_rlow L D₁ DC D₂ hQ₂) hs hσ
  have H5a' : 3 * ((ncrkB L : ℤ) - r) - 3 * ((D₁.p' : ℤ) - finrank K V₂) + colDim (PQ21 D₁ D₂.E₁ᵀ L) +
      colDim (R1 D₁ L) ≤ 6 * (((finrank K V : ℤ) - s) + ((finrank K V₂ : ℤ) - s')) := H5a
  have H5b' : 3 * ((ncrkB L : ℤ) - r) - 3 * ((D₁.p' : ℤ) - finrank K V₂) + rowDim (PQ21 D₁ D₂.E₁ᵀ L) +
      rowDim (R1 D₁ L) ≤ 6 * (((finrank K V : ℤ) - s) + ((finrank K V₂ : ℤ) - s')) := H5b
  have hcR : finrank K (Csp L V) ≤ colDim (R1 D₁ L) := Submodule.finrank_mono (Csp_le_colSpan L D₁ le_rfl)
  have hrP : finrank K (S2 L D₁ V₂) ≤ rowDim (PQ21 D₁ D₂.E₁ᵀ L) := Submodule.finrank_mono (S2_le_rowSpan L D₁ D₂)
  have hcP : colDim (PQ21 D₁ D₂.E₁ᵀ L) = colDim ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂) '' (L : Set _)) := rfl
  have hp := D₁.hp
  constructor <;> omega

/-! ### (xiii), (s-xiv) -/

/-- **(xiii), (s-xiv)** from the residual bounds for `(U_max(V'), V')`. -/
theorem bounds_ineqs (h3 : H_span3) [IsAlgClosed K] (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r) (hr : 1 ≤ r)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V))
    {U₂ : Submodule K (Fin DC.p' → K)} {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' DC.p' U₂ V₂)
    (hQ₂ : ∀ B ∈ L, ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) {s' r1' z0' : ℕ}
    (hV₂ : finrank K V₂ ≤ s' + r1') (hc₂ : ∃ B ∈ L, s' ≤ finrank K (U₂.map (R₂botLin D₁ DC B)ᵀ.mulVecLin))
    (hg2 : 3 * finrank K (S2 L D₁ V₂) + s' ≤ 2 * r1' + z0' + colDim ((fun B : Matrix (Fin r ⊕ Fin c)
      (Fin r ⊕ Fin b) K => D₂.E₁ᵀ * D₁.T₂ * B.toBlocks₁₂ * D₁.G₂) '' (L : Set _))) :
    3 * ((ncrkB L : ℤ) - r) + drow (Rsp L) + 6 * crk (Qsp L) + 5 * s' - r1' - 5 * finrank K (S2 L D₁ V₂) ≤
        6 * r ∧
      3 * ((ncrkB L : ℤ) - r) + finrank K (Csp L V) + 6 * crk (Qsp L) + 7 * s' - 2 * r1' -
        3 * finrank K (S2 L D₁ V₂) - z0' ≤ 6 * r := by
  obtain ⟨D'⟩ := exists_coords (K := K) (maxU L (Vbig D₁ V₂)) (Vbig D₁ V₂)
  have hQ' : ∀ B ∈ L, ∀ u ∈ maxU L (Vbig D₁ V₂), B.toBlocks₁₂ *ᵥ u ∈ Vbig D₁ V₂ :=
    fun B hB u hu => mem_maxU.mp hu B hB
  obtain ⟨Hrow, Hcol⟩ := N_bounds h3 L hdim hA hrk hr hQ' D' (rlowLin D₁ DC D₂) (hlow_rlow L D₁ DC D₂ hQ₂ D')
  -- `q ≤ k_R'`
  have hq := maxU_q L D'
  have hS2 : ∀ B ∈ L, ∀ v ∈ V₂, (D₁.T₂ * B.toBlocks₁₂ * D₁.G₂)ᵀ *ᵥ v ∈ S2 L D₁ V₂ :=
    fun B hB v hv => Submodule.subset_span (Set.mem_biUnion hB (Submodule.mem_map_of_mem hv))
  have hq2 := codim_maxU_le L D₁ hQ V₂ (S2 L D₁ V₂) hS2
  have hqD := D'.hq
  -- `p' ≤ dim V₂`
  have hpD := D'.hp
  have hVb := finrank_Vbig D₁ V₂
  -- `σ ≥ s'`
  have hσ : s' ≤ maxRk (rlowLin D₁ DC D₂ '' (L : Set _)) := by
    obtain ⟨B, hB, h⟩ := hc₂
    refine (h.trans (rank_rlow_ge L D₁ DC D₂ (hQ₂ B hB))).trans (le_csSup ?_ ⟨_, ⟨B, hB, rfl⟩, rfl⟩)
    exact ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
  -- `d_col(R₁') ≥ k_Q` and `d_col(Q₂₁') ≥ d_col(E₁(D₂)ᵀ Q₂₁)`
  have hcR : finrank K (Csp L V) ≤ colDim (R1 D' L) :=
    Submodule.finrank_mono (Csp_le_colSpan L D' (le_Vbig D₁ V₂))
  have hΦV : ∀ v ∈ V, (D₂.E₁ᵀ * D₁.T₂).mulVecLin v = 0 := by
    intro v hv
    show (D₂.E₁ᵀ * D₁.T₂) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec, D₁.hV v hv, Matrix.mulVec_zero]
  have hΦM : ∀ y ∈ Span1.perp V₂, (D₂.E₁ᵀ * D₁.T₂).mulVecLin (D₁.E₂ *ᵥ y) = 0 := by
    intro y hy
    show (D₂.E₁ᵀ * D₁.T₂) *ᵥ (D₁.E₂ *ᵥ y) = 0
    have e : D₂.E₁ᵀ * D₁.T₂ * D₁.E₂ = D₂.E₁ᵀ := by rw [Matrix.mul_assoc, D₁.hT₂E₂, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, e]
    exact transpose_perp D₂.E₁ (E₁_mem D₂) hy
  have hΦ : ∀ v ∈ Vbig D₁ V₂, (D₂.E₁ᵀ * D₁.T₂) *ᵥ v = 0 := kill_Vbig D₁ V₂ _ hΦV hΦM
  have hcQ := colDim_factor L D' hQ' (D₂.E₁ᵀ * D₁.T₂) hΦ D₁.G₂
  have hRr : rowDim (Rset L) = drow (Rsp L) := rfl
  have hQr : maxRk (Qset L) = crk (Qsp L) := rfl
  constructor <;> omega

/-! ### (s-ii) -/

section Sii

variable {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}

/-- `G₁ᵀ R₂bot(B) = R_low(B) E₁ᵀ`. -/
theorem rlow_factor (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V)) {U₂ : Submodule K (Fin DC.p' → K)}
    {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' DC.p' U₂ V₂)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hQ₂ : ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) :
    D₂.G₁ᵀ * R₂botLin D₁ DC B = rlowLin D₁ DC D₂ B * D₂.E₁ᵀ := by
  have e2 := T₂_mul_G₁ D₂ hQ₂
  have e3 : D₂.G₁ᵀ * R₂botLin D₁ DC B * D₂.T₂ᵀ = 0 := by
    have h := congrArg Matrix.transpose e2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    exact h
  have e4 : D₂.T₁ᵀ * D₂.E₁ᵀ + D₂.T₂ᵀ * D₂.E₂ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add, D₂.hE, Matrix.transpose_one]
  show D₂.G₁ᵀ * R₂botLin D₁ DC B = D₂.G₁ᵀ * R₂botLin D₁ DC B * D₂.T₁ᵀ * D₂.E₁ᵀ
  generalize R₂botLin D₁ DC B = R₂ at e3 ⊢
  calc D₂.G₁ᵀ * R₂ = D₂.G₁ᵀ * R₂ * (D₂.T₁ᵀ * D₂.E₁ᵀ + D₂.T₂ᵀ * D₂.E₂ᵀ) := by rw [e4, Matrix.mul_one]
    _ = D₂.G₁ᵀ * R₂ * D₂.T₁ᵀ * D₂.E₁ᵀ + D₂.G₁ᵀ * R₂ * D₂.T₂ᵀ * D₂.E₂ᵀ := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = D₂.G₁ᵀ * R₂ * D₂.T₁ᵀ * D₂.E₁ᵀ := by rw [e3, Matrix.zero_mul, add_zero]

/-- `G₁ᵀ R₂bot(B) x = 0` for `x ∈ V₂^⊥`. -/
theorem G₁_R₂bot_perp (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V)) {U₂ : Submodule K (Fin DC.p' → K)}
    {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' DC.p' U₂ V₂)
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hQ₂ : ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂)
    {y : Fin D₁.p' → K} (hy : y ∈ Span1.perp V₂) : D₂.G₁ᵀ *ᵥ (R₂botLin D₁ DC B *ᵥ y) = 0 := by
  refine transpose_perp D₂.G₁ D₂.hU ?_
  rw [Span1.mem_perp]
  intro u hu
  have h1 : y ⬝ᵥ ((R₂botLin D₁ DC B)ᵀ *ᵥ u) = 0 := (Span1.mem_perp.mp hy) _ (hQ₂ u hu)
  have h2 := dot_transpose (R₂botLin D₁ DC B)ᵀ y u
  rw [Matrix.transpose_transpose, h1] at h2
  exact h2

/-- `dim ker G₁ᵀ ≤ β − dim U₂`. -/
theorem finrank_ker_G₁ {ρ β : ℕ} {U₂ : Submodule K (Fin β → K)} {V₂ : Submodule K (Fin ρ → K)}
    (D₂ : Coords ρ β U₂ V₂) : finrank K (LinearMap.ker D₂.G₁ᵀ.mulVecLin) + finrank K U₂ ≤ β := by
  have k1 := LinearMap.finrank_range_add_finrank_ker D₂.G₁ᵀ.mulVecLin
  rw [Module.finrank_fin_fun] at k1
  have k2 : finrank K U₂ ≤ D₂.G₁ᵀ.rank := by
    have e : D₂.G₁ᵀ * D₂.H₁ᵀ = 1 := by rw [← Matrix.transpose_mul, D₂.hH₁G₁, Matrix.transpose_one]
    have e1 := Matrix.rank_mul_le_left D₂.G₁ᵀ D₂.H₁ᵀ
    rw [e, Matrix.rank_one, Fintype.card_fin] at e1
    exact e1
  have e2 : D₂.G₁ᵀ.rank = finrank K (LinearMap.range D₂.G₁ᵀ.mulVecLin) := rfl
  omega

/-- **`d_col R₂bot ≤ (β − dim U₂) + d_col R_low`.** -/
theorem dcol_R₂bot_le (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V)) {U₂ : Submodule K (Fin DC.p' → K)}
    {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' DC.p' U₂ V₂)
    (hQ₂ : ∀ B ∈ L, ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) :
    dcol (L.map (R₂botLin D₁ DC)) + finrank K U₂ ≤ DC.p' + dcol (L.map (rlowLin D₁ DC D₂)) := by
  have hle : (Submodule.span K (⋃ X ∈ ((L.map (R₂botLin D₁ DC) : Submodule K _) :
      Set (Matrix (Fin DC.p') (Fin D₁.p') K)), Set.range X.mulVecLin)).map D₂.G₁ᵀ.mulVecLin ≤
      Submodule.span K (⋃ X ∈ ((L.map (rlowLin D₁ DC D₂) : Submodule K _) :
        Set (Matrix (Fin (finrank K U₂)) (Fin (finrank K V₂)) K)), Set.range X.mulVecLin) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, hX, w, rfl⟩ := hx
    obtain ⟨B, hB, rfl⟩ := hX
    apply Submodule.subset_span
    simp only [Set.mem_iUnion]
    refine ⟨rlowLin D₁ DC D₂ B, ⟨B, hB, rfl⟩, D₂.E₁ᵀ *ᵥ w, ?_⟩
    show rlowLin D₁ DC D₂ B *ᵥ (D₂.E₁ᵀ *ᵥ w) = D₂.G₁ᵀ *ᵥ (R₂botLin D₁ DC B *ᵥ w)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rlow_factor D₁ DC D₂ (hQ₂ B hB)]
  have h1 := finrank_le_map_add D₂.G₁ᵀ.mulVecLin (Submodule.span K (⋃ X ∈ ((L.map (R₂botLin D₁ DC) :
    Submodule K _) : Set (Matrix (Fin DC.p') (Fin D₁.p') K)), Set.range X.mulVecLin))
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_ker_G₁ D₂
  unfold dcol
  omega

/-- **`crk R_low ≤ s'`** when every `dim R₂bot(B)ᵀ U₂ ≤ s'`. -/
theorem crk_rlow_le (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V)) {U₂ : Submodule K (Fin DC.p' → K)}
    {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' DC.p' U₂ V₂) {s' : ℕ}
    (hd : ∀ B ∈ L, finrank K (U₂.map (R₂botLin D₁ DC B)ᵀ.mulVecLin) ≤ s') :
    crk (L.map (rlowLin D₁ DC D₂)) ≤ s' := by
  unfold crk
  refine csSup_le' ?_
  rintro _ ⟨X, hX, rfl⟩
  obtain ⟨B, hB, rfl⟩ := hX
  have e : (rlowLin D₁ DC D₂ B) = (D₂.T₁ * ((R₂botLin D₁ DC B)ᵀ * D₂.G₁))ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    rfl
  have h1 : ((R₂botLin D₁ DC B)ᵀ * D₂.G₁).rank ≤ finrank K (U₂.map (R₂botLin D₁ DC B)ᵀ.mulVecLin) := by
    apply Submodule.finrank_mono
    rintro _ ⟨α, rfl⟩
    exact ⟨D₂.G₁ *ᵥ α, D₂.hU α, by
      show (R₂botLin D₁ DC B)ᵀ *ᵥ (D₂.G₁ *ᵥ α) = ((R₂botLin D₁ DC B)ᵀ * D₂.G₁) *ᵥ α
      rw [Matrix.mulVec_mulVec]⟩
  show (rlowLin D₁ DC D₂ B).rank ≤ s'
  rw [e, Matrix.rank_transpose]
  exact ((Matrix.rank_mul_le_right _ _).trans h1).trans (hd B hB)

/-- **`ncrk R₂bot ≤ ncrk R_low + (β − dim U₂)`**: a compression `(U', V')` of `R_low(L)` lifts to the compression
`(T₁ᵀ U' + V₂^⊥, (G₁ᵀ)⁻¹ V')` of `R₂bot(L)`. -/
theorem ncrk_R₂bot_le (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V)) {U₂ : Submodule K (Fin DC.p' → K)}
    {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' DC.p' U₂ V₂)
    (hQ₂ : ∀ B ∈ L, ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) :
    ncrkS (L.map (R₂botLin D₁ DC)) + finrank K U₂ ≤ ncrkS (L.map (rlowLin D₁ DC D₂)) + DC.p' := by
  obtain ⟨U', V', hUV, hk⟩ := Popcount.hasComp_ncrk ((L.map (rlowLin D₁ DC D₂) : Submodule K _) :
    Set (Matrix (Fin (finrank K U₂)) (Fin (finrank K V₂)) K))
  rw [Fintype.card_fin] at hk
  let U'' : Submodule K (Fin D₁.p' → K) := U'.map D₂.T₁ᵀ.mulVecLin ⊔ Span1.perp V₂
  let V'' : Submodule K (Fin DC.p' → K) := V'.comap D₂.G₁ᵀ.mulVecLin
  have hUV'' : ∀ X ∈ ((L.map (R₂botLin D₁ DC) : Submodule K _) : Set (Matrix (Fin DC.p') (Fin D₁.p') K)),
      ∀ x ∈ U'', X *ᵥ x ∈ V'' := by
    intro X hX x hx
    obtain ⟨B, hB, rfl⟩ := hX
    have hle : U'' ≤ V''.comap (R₂botLin D₁ DC B).mulVecLin := by
      refine sup_le ?_ ?_
      · rintro _ ⟨u', hu', rfl⟩
        show D₂.G₁ᵀ *ᵥ (R₂botLin D₁ DC B *ᵥ (D₂.T₁ᵀ *ᵥ u')) ∈ V'
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rlow_factor D₁ DC D₂ (hQ₂ B hB),
          Matrix.mul_assoc, ← Matrix.transpose_mul, D₂.hT₁E₁, Matrix.transpose_one, Matrix.mul_one]
        exact hUV _ ⟨B, hB, rfl⟩ u' hu'
      · intro y hy
        show D₂.G₁ᵀ *ᵥ (R₂botLin D₁ DC B *ᵥ y) ∈ V'
        rw [G₁_R₂bot_perp D₁ DC D₂ (hQ₂ B hB) hy]
        exact V'.zero_mem
    exact hle hx
  have hT₁inj : Function.Injective D₂.T₁ᵀ.mulVecLin := by
    intro x y hxy
    have h := congrArg (fun z => D₂.E₁ᵀ *ᵥ z) hxy
    have e : D₂.E₁ᵀ * D₂.T₁ᵀ = 1 := by rw [← Matrix.transpose_mul, D₂.hT₁E₁, Matrix.transpose_one]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, e, Matrix.one_mulVec] at h
    exact h
  have hinf : U'.map D₂.T₁ᵀ.mulVecLin ⊓ Span1.perp V₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨u', -, rfl⟩ := Submodule.mem_map.mp hx1
    have hu0 : u' = 0 := by
      funext i
      have h : (D₂.T₁ᵀ *ᵥ u') ⬝ᵥ (D₂.E₁ *ᵥ Pi.single i 1) = 0 :=
        (Span1.mem_perp.mp hx2) _ (E₁_mem D₂ (Pi.single i 1))
      have h2 := dot_transpose D₂.T₁ u' (D₂.E₁ *ᵥ Pi.single i 1)
      rw [h, Matrix.mulVec_mulVec, D₂.hT₁E₁, Matrix.one_mulVec, dotProduct_single, mul_one] at h2
      exact h2.symm
    rw [hu0, map_zero]
  have hdU : finrank K U' + D₁.p' ≤ finrank K U'' + finrank K V₂ := by
    have h1 : finrank K U'' + finrank K (U'.map D₂.T₁ᵀ.mulVecLin ⊓ Span1.perp V₂ : Submodule K _) =
        finrank K (U'.map D₂.T₁ᵀ.mulVecLin) + finrank K (Span1.perp V₂) :=
      Submodule.finrank_sup_add_finrank_inf_eq _ _
    rw [hinf, finrank_bot, add_zero] at h1
    have h2 := (Submodule.equivMapOfInjective _ hT₁inj U').finrank_eq
    have h3 := Span1.finrank_perp V₂
    rw [Fintype.card_fin] at h3
    omega
  have hdV : finrank K V'' + finrank K U₂ ≤ finrank K V' + DC.p' := by
    have h1 : finrank K V'' ≤ finrank K (V' ⊓ LinearMap.range D₂.G₁ᵀ.mulVecLin : Submodule K _) +
        finrank K (LinearMap.ker D₂.G₁ᵀ.mulVecLin) := finrank_comap_le D₂.G₁ᵀ.mulVecLin V'
    have h2 := Submodule.finrank_mono (inf_le_left : V' ⊓ LinearMap.range D₂.G₁ᵀ.mulVecLin ≤ V')
    have h3 := finrank_ker_G₁ D₂
    omega
  have hc := Popcount.ncrk_le_of_hasComp ((L.map (R₂botLin D₁ DC) : Submodule K _) :
    Set (Matrix (Fin DC.p') (Fin D₁.p') K)) ⟨U'', V'', hUV'', le_rfl⟩
  rw [Fintype.card_fin] at hc
  have hU''le := Submodule.finrank_le U''
  rw [Module.finrank_fin_fun] at hU''le
  have hU'le := Submodule.finrank_le U'
  rw [Module.finrank_fin_fun] at hU'le
  have hV₂le := Submodule.finrank_le V₂
  rw [Module.finrank_fin_fun] at hV₂le
  unfold ncrkS
  omega

/-- **(s-ii)**: `d_col R(L) − 4 k_Q − 4 r_R' − 2 s' + 3N ≤ 0`. -/
theorem sii_ineq (h3 : H_span3) [IsAlgClosed K] (hdim : finrank K L ≤ 4) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hrk : ∀ B ∈ L, B.rank ≤ r) (hN : r + 1 ≤ ncrkB L) (D₁ : Coords r b U V) (DC : AdaptedC (Csp L V))
    {U₂ : Submodule K (Fin DC.p' → K)} {V₂ : Submodule K (Fin D₁.p' → K)} (D₂ : Coords D₁.p' DC.p' U₂ V₂)
    (hQ₂ : ∀ B ∈ L, ∀ u ∈ U₂, (R₂botLin D₁ DC B)ᵀ *ᵥ u ∈ V₂) {s' : ℕ}
    (hUd : DC.p' - finrank K U₂ + s' ≤ crk (L.map (R₂botLin D₁ DC)))
    (hd : ∀ B ∈ L, finrank K (U₂.map (R₂botLin D₁ DC B)ᵀ.mulVecLin) ≤ s') :
    (dcol (Rsp L) : ℤ) - 4 * finrank K (Csp L V) - 4 * crk (L.map (R₂botLin D₁ DC)) - 2 * s' +
      3 * ((ncrkB L : ℤ) - r) ≤ 0 := by
  have hr := one_le_r L hrk hN
  have h1 := dcol_R_le L D₁ DC
  have h2 := dcol_R₂bot_le D₁ DC D₂ hQ₂
  have h3' := crk_rlow_le D₁ DC D₂ hd
  have h4 := ncrk_R₂bot_le D₁ DC D₂ hQ₂
  have h5 := ineq_N2 L hA hrk D₁ DC
  have hdimR : finrank K (L.map (rlowLin D₁ DC D₂)) ≤ 3 := by
    have hA0 : rlowLin D₁ DC D₂ (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) = 0 := by
      show D₂.G₁ᵀ * (DC.T₂ * (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K).toBlocks₂₁ *
        D₁.E₂) * D₂.T₁ᵀ = 0
      rw [Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
    have h := finrank_map_succ_le L (rlowLin D₁ DC D₂) hA (A_ne_zero hr) hA0
    omega
  have hS : (dcol (L.map (rlowLin D₁ DC D₂)) : ℤ) ≤
      3 * (2 * crk (L.map (rlowLin D₁ DC D₂)) - ncrkS (L.map (rlowLin D₁ DC D₂))) :=
    (h3 K (finrank K U₂) (finrank K V₂) (L.map (rlowLin D₁ DC D₂)) hdimR).1
  have hU₂le := Submodule.finrank_le U₂
  rw [Module.finrank_fin_fun] at hU₂le
  omega

end Sii

end KDV.Params
