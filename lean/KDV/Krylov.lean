import KDV.KrylovTerm

/-!
# Lemma 2.2(1)–(2): the Krylov loop

Let `Q'` have dimension `≤ 3`, all ranks `≤ r_Q`, and contain `A = diag(I_{r_Q}, 0)`. Lemma 3.1(1) gives `S = 0` and
`R P^j Q_Q = 0`. If `r_Q = 0`, then `Q' = 0` and `(K^{b'}, 0)` is a compression. Otherwise every member is
`t A + x B₁ + y B₂` (`exists_setup`) and, starting from the admissible `X = K^{r_Q}`, the loop shrinks admissible
subspaces while the stacked pencil has an injective part (`shrink`) and stops with a compression of size
`≤ 2 r_Q − r_{Q_Q}` (`terminal`); strong induction on `dim X` (`loop`).
-/

namespace KDV
namespace Krylov

open Matrix Module MLNC

variable {K : Type} [Field K] {rq c' b' : ℕ}

/-- **Every member is `t A + x B₁ + y B₂`** for suitable `B₁, B₂ ∈ Q'`. -/
theorem exists_setup {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}
    (hA : Aq K rq c' b' ∈ Q') (hA0 : Aq K rq c' b' ≠ 0) (hdim : finrank K Q' ≤ 3) : Nonempty (Setup Q') := by
  let a : Q' := ⟨_, hA⟩
  have ha0 : a ≠ 0 := fun h => hA0 (congrArg Subtype.val h)
  have hW : finrank K (Q' ⧸ (K ∙ a)) ≤ 2 := by
    have h1 := Submodule.finrank_quotient_add_finrank (K ∙ a)
    have h2 : finrank K (K ∙ a) = 1 := finrank_span_singleton ha0
    omega
  let bW := Module.finBasis K (Q' ⧸ (K ∙ a))
  choose lift hlift using Submodule.mkQ_surjective (K ∙ a)
  let w₁ : Q' ⧸ (K ∙ a) := if h : 0 < finrank K (Q' ⧸ (K ∙ a)) then bW ⟨0, h⟩ else 0
  let w₂ : Q' ⧸ (K ∙ a) := if h : 1 < finrank K (Q' ⧸ (K ∙ a)) then bW ⟨1, h⟩ else 0
  have hspan : ∀ q : Q' ⧸ (K ∙ a), q ∈ Submodule.span K {w₁, w₂} := by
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
  refine ⟨⟨(lift w₁ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K), lift w₂, (lift w₁).2, (lift w₂).2, ?_⟩⟩
  intro B hB
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp (hspan ((K ∙ a).mkQ ⟨B, hB⟩))
  have hmem : (⟨B, hB⟩ : Q') - x • lift w₁ - y • lift w₂ ∈ (K ∙ a) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have e : (K ∙ a).mkQ ((⟨B, hB⟩ : Q') - x • lift w₁ - y • lift w₂) = 0 := by
      rw [map_sub, map_sub, map_smul, map_smul, hlift, hlift, ← hxy]
      abel
    exact e
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨t, x, y, ?_⟩
  have e := congrArg Subtype.val ht
  simp only [SetLike.val_smul, Submodule.coe_sub] at e
  rw [show t • Aq K rq c' b' = B - x • (lift w₁ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) -
    y • (lift w₂ : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K) from e]
  abel

/-- **The Krylov loop**, by strong induction on the dimension of the admissible subspace. -/
theorem loop [IsAlgClosed K] (hK : H_KCF) {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)}
    (S : Setup Q') (hA : Aq K rq c' b' ∈ Q') (hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0)
    (hHI : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0) :
    ∀ (n : ℕ) (X : Submodule K (Fin rq → K)), finrank K X = n → Inv S X →
      ∃ (Uc : Submodule K (Fin rq ⊕ Fin b' → K)) (Vc : Submodule K (Fin rq ⊕ Fin c' → K)),
        (∀ Y ∈ Q', ∀ u ∈ Uc, Y *ᵥ u ∈ Vc) ∧
        finrank K Vc + 2 * (rq + b' - finrank K Uc) +
          sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' Q') ≤ 2 * rq := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hXn hX
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, h11, -, h21, h22, hV, -, hp⟩ := Residual.exists_adapted X
  rw [Fintype.card_fin] at hp
  obtain ⟨a, bb, zr, z0, k, ε, eR, eC, U, V, A₁, A₂, -, hU, hVd, h₁, h₂, x₀, y₀, hxy⟩ :=
    hK K (p' + c') (finrank K X) (pencil E₁ T₂ S.B₁) (pencil E₁ T₂ S.B₂)
  rcases Nat.eq_zero_or_pos bb with hb | hb
  · subst hb
    exact terminal S hA hS hHI hX hE h11 h21 h22 hV hp hU hVd h₁ h₂
  · refine ih _ ?_ _ rfl (shrink S hHI hX hE hV hVd h₁ h₂ hxy)
    have h1 : finrank K (Submodule.span K (Set.range fun y : (Σ i, Fin (ε i + 1)) ⊕ Fin z0 =>
        (E₁ * V) *ᵥ (Pi.single (eC.symm (Sum.inr y)) (1 : K) : Fin (finrank K X) → K))) ≤
        Fintype.card ((Σ i, Fin (ε i + 1)) ⊕ Fin z0) :=
      finrank_range_le_card _
    have h2 := Fintype.card_congr eC
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at h2
    omega

end Krylov

open Krylov Matrix Module MLNC in
/-- **Lemma 2.2(1)–(2)** (the Krylov loop), from the Kronecker canonical form: a space `Q'` with `dim Q' ≤ 3`, all
ranks `≤ r_Q` and `diag(I_{r_Q}, 0) ∈ Q'` has a compression `(p, q)` with `p + 2q ≤ 2 r_Q − r_{Q_Q}`. -/
theorem krylov_comp_of (hK : H_KCF) : stmt_krylov_comp := by
  intro K _ _ rq c' b' Q' hdim hA hrank
  have hHI := fun B (hB : B ∈ Q') => MLNC.lem_higher_id K rq c' b' Q' hA hrank B hB
  have hS : ∀ B ∈ Q', B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hHI' : ∀ B ∈ Q', ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0 :=
    fun B hB => (hHI B hB).2
  rcases Nat.eq_zero_or_pos rq with h0 | hpos
  · subst h0
    refine ⟨⊤, ⊥, ?_, ?_⟩
    · intro Y hY u _
      have hrk : finrank K (LinearMap.range Y.mulVecLin) = 0 := by
        have := hrank Y hY
        change finrank K (LinearMap.range Y.mulVecLin) ≤ 0 at this
        omega
      rw [Submodule.finrank_eq_zero] at hrk
      have hu : Y *ᵥ u ∈ LinearMap.range Y.mulVecLin := ⟨u, rfl⟩
      rwa [hrk] at hu
    · have hsup : sSup ((fun Y : Matrix (Fin 0 ⊕ Fin c') (Fin 0 ⊕ Fin b') K => Y.toBlocks₁₂.rank) ''
          (Q' : Set _)) = 0 := by
        refine Nat.le_zero.mp (csSup_le' ?_)
        rintro _ ⟨Y, -, rfl⟩
        have := Y.toBlocks₁₂.rank_le_height
        simpa using this
      rw [hsup, finrank_bot, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
      omega
  · have hA0 : Aq K rq c' b' ≠ 0 := by
      intro h
      have := congrFun (congrFun h (Sum.inl ⟨0, hpos⟩)) (Sum.inl ⟨0, hpos⟩)
      simp [Aq] at this
    obtain ⟨S⟩ := exists_setup hA hA0 hdim
    exact loop hK S hA hS hHI' rq ⊤ (by rw [finrank_top, Module.finrank_fin_fun]) (inv_top S)

end KDV
