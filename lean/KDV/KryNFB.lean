import KDV.KryNFA

/-!
# Lemma 2.2(2) for the second stage (`stmt_lem23_krylov_nf`)

The argument of `KryNFA` for a normal form `G` of Lemma 2.3: its terminal block is `Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁
G.QQ₂` with `crk = |XI G.ε G.z0|` (`G.crk22`), so the higher identity (`KryNF.gen_higher`) gives `𝒦_G ⊆ ker M'*`
(`krylov23_le_ker`), `dim ker M'* = s_R' − r_{1R}'` is `KryNF.kerdim`, and `r_{R_R}' = crk(Q'*_Q) ≤ dim 𝒦_G`
(`rRR_le`, from `G.crkQQ`).
-/

namespace KDV
namespace KryNF

open Matrix Module MLNC Krylov SyzGen NF

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K} {F : NF22 L B₀ B₁ B₂} {kt c'' : ℕ}
  {eW : Fin c ≃ Fin kt ⊕ Fin c''} {W : Matrix (Fin c) (Fin c) K}
  {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- **`𝒦_G ⊆ ker M'*`**. -/
theorem krylov23_le_ker [Infinite K] (G : NF23 L F eW W B₀' B₁' B₂') :
    krylovSpNF23 G ≤ LinearMap.ker (gen (LpadX (K := K) G.ε G.z0) (LpadY (K := K) G.ε G.z0)).mulVecLin := by
  have hrk : ∀ t x y : K, (Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂ t x y).rank ≤ Fintype.card (XI G.ε G.z0) := by
    intro t x y
    rw [← G.crk22]
    refine le_csSup ⟨Fintype.card (XI G.ε G.z0 ⊕ Fin G.n), ?_⟩ ⟨![t, x, y], rfl⟩
    rintro _ ⟨v, rfl⟩
    exact Matrix.rank_le_card_width _
  refine Submodule.span_le.mpr fun v hv => ?_
  obtain ⟨j, w, rfl⟩ := Set.mem_iUnion.1 hv
  show gen (LpadX (K := K) G.ε G.z0) (LpadY (K := K) G.ε G.z0) *ᵥ
    ((gen G.P₁ G.P₂ ^ j * gen G.QQ₁ G.QQ₂) *ᵥ w) = 0
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, gen_higher hrk j, Matrix.zero_mulVec]

/-- **`r_{R_R}' ≤ dim 𝒦_G`**. -/
theorem rRR_le (G : NF23 L F eW W B₀' B₁' B₂') : rRRNF F eW W B₀' ≤ finrank (GF K) (krylovSpNF23 G) := by
  have hrange : LinearMap.range (gen G.QQ₁ G.QQ₂).mulVecLin ≤ krylovSpNF23 G := by
    rintro _ ⟨w, rfl⟩
    refine Submodule.subset_span (Set.mem_iUnion.2 ⟨0, w, ?_⟩)
    show (gen G.P₁ G.P₂ ^ 0 * gen G.QQ₁ G.QQ₂) *ᵥ w = gen G.QQ₁ G.QQ₂ *ᵥ w
    rw [pow_zero, Matrix.one_mul]
  rw [← G.crkQQ]
  refine csSup_le ⟨_, ⟨![0, 0], rfl⟩⟩ fun _ ⟨v, hv⟩ => ?_
  rw [← hv]
  exact (rank_eval_le v G.QQ₁ G.QQ₂).trans (Submodule.finrank_mono hrange)

end KryNF

open KryNF in
/-- **Lemma 2.2(2) for the second stage**, for the terminal pencil of every normal form of Lemma 2.3. -/
theorem lem23_krylov_nf : NF.stmt_lem23_krylov_nf := by
  intro K _ _ r c b L B₀ B₁ B₂ F kt c'' eW W B₀' B₁' B₂' G
  exact ⟨kerdim G.ε G.z0, Submodule.finrank_mono (krylov23_le_ker G), rRR_le G⟩

end KDV
