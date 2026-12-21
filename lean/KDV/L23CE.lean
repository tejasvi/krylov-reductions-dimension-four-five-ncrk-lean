import KDV.L23CA

/-!
# Lemma 2.3(3), the third bound (`stmt_lem23_dcolR`)

In the second-stage coordinates (`L23M.R₂`, rows regrouped as `(F^{k_t} ⊕ F^{q_R'*}) ⊕ …`) the rows below the first
`k_t + q_R'*` are `(0 | R_{2b,bot,2})` (`R₂_rows₂`). Hence `ncrk(R) ≤ k_t + q_R'* + ncrk(R_{2b,bot,2})`
(`ncrkR_le2`) and `d^col(R) ≤ k_t + q_R'* + d^col(R_{2b,bot,2})` (`dcolR_le2`). With `dim R_{2b,bot,2} ≤ 3`,
`crk(R_{2b,bot,2}) ≤ s_R'` (`crk_R2bb2_le`), `N ≤ ncrk(R)` (Lemma 3.1(2) of [Tom26c]), `q_R'* = r_R' − s_R'` and
[Tom26c, Theorem 1.4(3)] this gives `d^col(R) ≤ 4k_Q + 4r_R' + 2s_R' − 3N`.
-/

namespace KDV
namespace L23C

open Matrix Module MLNC NF SyzGen L23M

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- Zero columns on the left do not increase `d^col`. -/
theorem dcolL_fromCols_zero_left_le {m n n₁ : Type} [Fintype m] [Fintype n] [Fintype n₁]
    (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix m n K) :
    NF.dcolL L (fun B => Matrix.fromCols (0 : Matrix m n₁ K) (M B)) ≤ NF.dcolL L M := by
  unfold NF.dcolL
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_iUnion] at hv
  obtain ⟨B, hB, w, rfl⟩ := hv
  apply Submodule.subset_span
  refine Set.mem_iUnion₂.2 ⟨B, hB, w ∘ Sum.inr, ?_⟩
  show M B *ᵥ (w ∘ Sum.inr) = Matrix.fromCols 0 (M B) *ᵥ w
  rw [Matrix.fromCols_mulVec, Matrix.zero_mulVec, zero_add]

section Stage2

variable {F : NF22 L B₀ B₁ B₂} {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''} {W : Matrix (Fin c) (Fin c) K}
  {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (G : NF23 L F eW W B₀' B₁' B₂')

theorem R2bb2_A : R2bb2NF G (Matrix.fromBlocks 1 0 0 0) = 0 := by
  rw [R2bb2NF, ← R2bL_apply, R2bL_A, Matrix.mul_zero, Matrix.zero_mul]
  rfl

/-- The rows below `F^{k_t} ⊕ F^{q_R'*}` in the second-stage coordinates: `(0 | R_{2b,bot,2})`. -/
theorem R₂_rows₂ (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂')
    {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} (hB : B ∈ L) :
    ((R₂ G B).reindex (Equiv.sumAssoc _ _ _).symm (Equiv.refl _)).toRows₂ =
      Matrix.fromCols (0 : Matrix (XI G.ε G.z0 ⊕ Fin G.n) ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) K) (R2bb2NF G B) := by
  rw [R₂_reassoc G hW0 hspan' hB]
  ext i (j | j) <;> rfl

/-- **`ncrk(R) ≤ k_t + q_R'* + ncrk(R_{2b,bot,2})`**. -/
theorem ncrkR_le2 (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂') :
    ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)) ≤
      kt + G.q + NF.ncrkL L (R2bb2NF G) := by
  set k := NF.ncrkL L (R2bb2NF G)
  have h1 := hasComp_fromCols_zero_left (n₁ := (XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) _ (hasComp_ncrkL L (R2bb2NF G))
  have h2 : Popcount.HasComp ((fun X : Matrix ((Fin kt ⊕ Fin G.q) ⊕ (XI G.ε G.z0 ⊕ Fin G.n))
      (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ (XI G.ε G.z0 ⊕ YI G.ε)) K => X.toRows₂) ''
      ((fun B => (R₂ G B).reindex (Equiv.sumAssoc _ _ _).symm (Equiv.refl _)) ''
        (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))) k := by
    have hset : (fun X : Matrix ((Fin kt ⊕ Fin G.q) ⊕ (XI G.ε G.z0 ⊕ Fin G.n))
        (((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) ⊕ (XI G.ε G.z0 ⊕ YI G.ε)) K => X.toRows₂) ''
        ((fun B => (R₂ G B).reindex (Equiv.sumAssoc _ _ _).symm (Equiv.refl _)) ''
          (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) =
        (fun X => Matrix.fromCols (0 : Matrix (XI G.ε G.z0 ⊕ Fin G.n) ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) K) X) ''
          ((R2bb2NF G) '' (L : Set _)) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun B hB => R₂_rows₂ G hW0 hspan' hB
    rw [hset]
    exact h1
  have h3 := hasComp_of_toRows₂ _ h2
  have h4 : Popcount.HasComp ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => Wb G * B.toBlocks₂₁ * Sbi G) ''
      (L : Set _)) (Fintype.card (Fin kt ⊕ Fin G.q) + k) := by
    refine Residual.hasComp_of_reindex ((eRR G).trans (Equiv.sumAssoc _ _ _).symm) ((eRS G).trans (Equiv.refl _))
      _ ?_
    rw [Set.image_image]
    have hset : (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => (Wb G * B.toBlocks₂₁ * Sbi G).reindex
        ((eRR G).trans (Equiv.sumAssoc _ _ _).symm) ((eRS G).trans (Equiv.refl _))) '' (L : Set _) =
        (fun B => (R₂ G B).reindex (Equiv.sumAssoc _ _ _).symm (Equiv.refl _)) '' (L : Set _) :=
      Set.image_congr fun B _ => reindex_trans' _ _ _ _ _
    rw [hset]
    exact h3
  have h5 : Popcount.HasComp ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _))
      (Fintype.card (Fin kt ⊕ Fin G.q) + k) := by
    refine Popcount.HasComp.of_mul (Wb G) (Sbi G) (Wbi G) (Sb G) (Wbi_mul_Wb G hW) (Sbi_mul_Sb G)
      (S' := (fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => Wb G * B.toBlocks₂₁ * Sbi G) '' (L : Set _))
      ?_ h4
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨B, hB, rfl⟩
  have h6 := Popcount.ncrk_le_of_hasComp _ h5
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h6
  exact h6

/-- **`d^col(R) ≤ k_t + q_R'* + d^col(R_{2b,bot,2})`**. -/
theorem dcolR_le2 (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂') :
    dcolL L (fun B => B.toBlocks₂₁) ≤ kt + G.q + dcolL L (R2bb2NF G) := by
  have h1 : dcolL L (fun B => B.toBlocks₂₁) =
      dcolL L (fun B => Wbi G * (Wb G * B.toBlocks₂₁ * Sbi G) * Sb G) := by
    refine dcolL_congr fun B _ => ?_
    simp only [Matrix.mul_assoc]
    rw [Sbi_mul_Sb, Matrix.mul_one, ← Matrix.mul_assoc, Wbi_mul_Wb G hW, Matrix.one_mul]
  have h2 := dcolL_mul_le (L := L) (Wbi G) (Sb G) (fun B => Wb G * B.toBlocks₂₁ * Sbi G)
  have h3 := dcolL_le_reindex (L := L) ((eRR G).trans (Equiv.sumAssoc _ _ _).symm) ((eRS G).trans (Equiv.refl _))
    (fun B => Wb G * B.toBlocks₂₁ * Sbi G)
  have h4 := dcolL_le_toRows₂ (L := L) (fun B => (Wb G * B.toBlocks₂₁ * Sbi G).reindex
    ((eRR G).trans (Equiv.sumAssoc _ _ _).symm) ((eRS G).trans (Equiv.refl _)))
  have h5 : dcolL L (fun B => ((Wb G * B.toBlocks₂₁ * Sbi G).reindex
      ((eRR G).trans (Equiv.sumAssoc _ _ _).symm) ((eRS G).trans (Equiv.refl _))).toRows₂) =
      dcolL L (fun B => Matrix.fromCols (0 : Matrix (XI G.ε G.z0 ⊕ Fin G.n) ((XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) K)
        (R2bb2NF G B)) := by
    refine dcolL_congr fun B hB => ?_
    rw [reindex_trans']
    exact R₂_rows₂ G hW0 hspan' hB
  have h6 := dcolL_fromCols_zero_left_le (L := L) (n₁ := (XI F.ε F.z0 ⊕ YI F.ε) ⊕ Fin G.a) (R2bb2NF G)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h4
  omega

/-- **`crk(R_{2b,bot,2}) ≤ s_R'`**. -/
theorem crk_R2bb2_le
    (hspan' : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀' + x • B₁' + y • B₂') :
    crkL L (R2bb2NF G) ≤ Fintype.card (XI G.ε G.z0) := by
  have hbdd : BddAbove (Set.range fun v : Fin 3 → K =>
      (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ (v 0) (v 1) (v 2)).rank) :=
    ⟨Fintype.card (XI G.ε G.z0 ⊕ Fin G.n), by rintro _ ⟨v, rfl⟩; exact Matrix.rank_le_card_width _⟩
  unfold NF.crkL
  apply csSup_le'
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨t, x, y, e⟩ := G_form_mem G hspan' hB
  have e2 : R2bb2NF G B = (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ t x y)ᵀ := by
    rw [R2bb2NF, e, Matrix.toBlocks_fromBlocks₂₂]
  show (R2bb2NF G B).rank ≤ _
  rw [e2, Matrix.rank_transpose, ← G.crk22]
  exact le_csSup hbdd ⟨![t, x, y], rfl⟩

end Stage2

end L23C

namespace NF

open Matrix Module MLNC SyzGen L23M L23C

/-- **Lemma 2.3(3)**, the third bound (`stmt_lem23_dcolR`). -/
theorem lem23_dcolR : stmt_lem23_dcolR := by
  intro K _ _ r c b L hA hrk N B₀ B₁ B₂ _hB₀ _hB₁ _hB₂ hspan F kt c'' eW W hW hW0 _hRQ0 _hkt _hdkt B₀' B₁' B₂' hB₀'
    _hB₁' _hB₂' hspan' hmax _hpos G
  have hN : N = (EightFifths.ncrkB L : ℤ) - r := rfl
  have hNR := (MLNC.lem_higher_id_2 K r c b L hA hrk).2
  have hRmin := min_le_right
    (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _)))
    (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)))
  have hncrkB : EightFifths.ncrkB L = ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) := rfl
  have h1 := ncrkR_le2 G hW hW0 hspan'
  have h2 := dcolR_le2 G hW hW0 hspan'
  have h3 := crk_R2bb2_le G hspan'
  have h4 : (dcolL L (R2bb2NF G) : ℤ) ≤ 3 * (2 * (crkL L (R2bb2NF G) : ℤ) - NF.ncrkL L (R2bb2NF G)) :=
    (transfer_span (R2bb2L G) (dimL_le_three (R2bb2L G) hspan (R2bb2_A G))).1
  have hcrk : crkL L (R2botNF F eW W) = (R2botNF F eW W B₀').rank :=
    le_antisymm (csSup_le' (by rintro _ ⟨B, hB, rfl⟩; exact hmax B hB)) (rank_le_crkL _ hB₀')
  have hq := G.hq
  rw [hN]
  omega

end NF
end KDV
