import KDV.SpecL23C
import KDV.L23MF
import KDV.StageE4
import KDV.Dim3
import KDV.Dim2
import KDV.Span3
import KDV.KCFMain

/-!
# The numerical assertions of Lemmas 2.2 and 2.3: transfer of [Tom26c, Theorem 1.4], `r_{Q_Q}`, `r_R'`

* `transfer_ub`, `transfer_span`: for a linear family `g(B)`, `B ∈ L`, with `dim ≤ 3`, [Tom26c, Theorem 1.4(2), (3)]
  give `2 ncrk(g) ≤ 3 crk(g)` and `d^col(g), d^row(g) ≤ 3(2 crk(g) − ncrk(g))` (via the image `L.map g` with
  rows and columns indexed by `Fin`).
* `rQQ_le_aux`, `lem22_rQQ` (**Lemma 2.2(2)**, both stages): `(⊕ L_ε | 0)(x Q*₁ + y Q*₂) ≡ 0` forces
  `rank(x Q*₁ + y Q*₂) ≤ m₁^{(1)} + z₀` (`StageE4.rank_QQ_le`), so `r_{Q_Q} ≤ m₁^{(1)*} + z₀*` and
  `r_{R_R}' ≤ m_{1R}^{(1)'} + z_{0R}'`.
* `lem23_rRp` (**Lemma 2.3**, preamble): `k_Q + crk(R_{2,bot}) ≤ r_R` (`L23M.crk_R2bot_add`).
-/

namespace KDV
namespace L23C

open Matrix Module MLNC NF SyzGen L23M

variable {K : Type} [Field K]

/-! ### Transfer of [Tom26c, Theorem 1.4(2), (3)] to families -/

section Transfer

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)} {m n : Type} [Fintype m]
  [Fintype n]

/-- `g` with rows and columns indexed by `Fin`. -/
noncomputable def gFin (g : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix m n K) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) K :=
  reindexL (Fintype.equivFin m) (Fintype.equivFin n) ∘ₗ g

theorem finrank_map_gFin_le (g : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix m n K)
    (h : dimL L g ≤ 3) : finrank K (L.map (gFin g)) ≤ 3 := by
  have h1 : finrank K (L.map g) ≤ 3 := by
    unfold NF.dimL at h
    rwa [Submodule.span_image, Submodule.span_eq] at h
  have e : L.map (gFin g) = (L.map g).map (reindexL (K := K) (Fintype.equivFin m) (Fintype.equivFin n)) := by
    rw [gFin, Submodule.map_comp]
  rw [e]
  exact (Submodule.finrank_map_le _ _).trans h1

theorem crkL_gFin (g : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix m n K) :
    sSup ((fun B => (gFin g B).rank) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = crkL L g := by
  unfold NF.crkL
  congr 1
  exact Set.image_congr fun B _ => Matrix.rank_reindex _ _ _

/-- **[Tom26c, Theorem 1.4(2)] for a family**: `2 ncrk(g) ≤ 3 crk(g)` if `dim g(L) ≤ 3`. -/
theorem transfer_ub [IsAlgClosed K] (g : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix m n K)
    (h : dimL L g ≤ 3) : 2 * NF.ncrkL L g ≤ 3 * crkL L g := by
  have h3 := KDV.dim3_ub_of (KDV.Dim2.h_dim2_of_kcf KDV.kcf) K _ _ (L.map (gFin g)) (finrank_map_gFin_le g h)
  rw [Submodule.map_coe, Set.image_image, crkL_gFin] at h3
  exact h3

/-- **[Tom26c, Theorem 1.4(3)] for a family**: `d^col(g), d^row(g) ≤ 3(2 crk(g) − ncrk(g))` if `dim g(L) ≤ 3`. -/
theorem transfer_span [IsAlgClosed K] (g : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix m n K)
    (h : dimL L g ≤ 3) :
    (dcolL L g : ℤ) ≤ 3 * (2 * (crkL L g : ℤ) - NF.ncrkL L g) ∧
      (drowL L g : ℤ) ≤ 3 * (2 * (crkL L g : ℤ) - NF.ncrkL L g) := by
  obtain ⟨hc, hr⟩ := KDV.Span3.h_span3_of_kcf KDV.kcf K _ _ (L.map (gFin g)) (finrank_map_gFin_le g h)
  rw [Submodule.map_coe, Set.image_image, crkL_gFin, Set.biUnion_image] at hc hr
  have ec : dcolL L g ≤ dcolL L (gFin g) := dcolL_le_reindex (Fintype.equivFin m) (Fintype.equivFin n) _
  have er : drowL L g ≤ drowL L (gFin g) := drowL_le_reindex (Fintype.equivFin m) (Fintype.equivFin n) _
  have e1 : ncrkOver K (⇑(gFin g) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) = NF.ncrkL L g := rfl
  have e2 : finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (gFin g B).mulVecLin)) = dcolL L (gFin g) := rfl
  have e3 : finrank K (Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
      Set.range (gFin g B)ᵀ.mulVecLin)) = drowL L (gFin g) := rfl
  rw [e1, e2] at hc
  rw [e1, e3] at hr
  constructor <;> omega

end Transfer

/-! ### `r_{Q_Q} ≤ m₁^{(1)} + z₀` -/

/-- From `(⊕ L_ε | 0)(x Q*₁ + y Q*₂) ≡ 0`: `crk(x Q*₁ + y Q*₂) ≤ m₁^{(1)} + z₀`. -/
theorem rQQ_le_aux {k z0 n : ℕ} {ε : Fin k → ℕ} (hε : ∀ i, 1 ≤ ε i)
    (QQ₁ QQ₂ : Matrix ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) (Fin n) K)
    (hLQ : ∀ x y : K, (x • Krylov.LpadX (K := K) ε z0 + y • Krylov.LpadY (K := K) ε z0) * (x • QQ₁ + y • QQ₂) = 0) :
    sSup (Set.range fun v : Fin 2 → K => (v 0 • QQ₁ + v 1 • QQ₂).rank) ≤ Fintype.card {i // ε i = 1} + z0 := by
  have h10 := hLQ 1 0
  have h01 := hLQ 0 1
  have h11 := hLQ 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at h10 h01 h11
  have h3 : Krylov.LpadX (K := K) ε z0 * QQ₂ + Krylov.LpadY (K := K) ε z0 * QQ₁ = 0 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h10, h01, zero_add, add_zero] at h11
    exact h11
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨v, rfl⟩
  exact StageE4.rank_QQ_le hε h10 h01 h3 (v 0) (v 1)

end L23C

namespace NF

/-- **Lemma 2.2(2)**, the block counts (`stmt_lem22_rQQ`). -/
theorem lem22_rQQ : stmt_lem22_rQQ := by
  constructor
  · intro K _ r c b L B₀ B₁ B₂ F
    rw [← F.crkQQ]
    exact L23C.rQQ_le_aux F.hε F.QQ₁ F.QQ₂ F.hLQ
  · intro K _ r c b L B₀ B₁ B₂ F kt c'' eW W B₀' B₁' B₂' G
    rw [← G.crkQQ]
    exact L23C.rQQ_le_aux G.hε G.QQ₁ G.QQ₂ G.hLQ

/-- **Lemma 2.3**, preamble (`stmt_lem23_rRp`). -/
theorem lem23_rRp : stmt_lem23_rRp := by
  intro K _ _ r c b L _hA _hrk B₀ B₁ B₂ _hB₀ _hB₁ _hB₂ _hspan F kt c'' eW W hW hW0 hkt _hdkt
  have := L23M.crk_R2bot_add hW hW0 hkt
  omega

end NF
end KDV
