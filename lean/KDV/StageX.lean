import KDV.Stage
import KDV.StageXB

/-!
# The explicit Krylov stage (`stmt_stage_explicit`)

The proof of `stage_of` (`KDV.Stage`) with, in addition, the block counts of the terminal configuration `T`:
`m₁ = T.k` blocks, `m₁⁽¹⁾ = #{i : ε_i = 1}`, so `s = r₁ + m₁ + z₀` (`card_X_eq`), `m₁⁽¹⁾ ≤ m₁`, and `m₁⁽¹⁾ = m₁`
forces `ε ≡ 1` and `r₁ = m₁`; `r_{Q_Q} ≤ m₁⁽¹⁾ + z₀` is the hypothesis `RQQBound` (the degree-`1` kernel vectors of
`L_ε` vanish for `ε ≥ 2`). When `z₀ = 0`, `ε ≡ 1`, `r₁ ≥ 1` and `k_t = r₁`, the spanning triple is a basis
(otherwise `w₂ = 0`, so `L_y = 0` and there is no block: `k_eq_zero_of_w₂`), `R₀ ΞY` has full column rank
(`StageF.stage_e`), and `Norm.explicit_of` gives the explicit data.
-/

namespace KDV

open Matrix Module MLNC Krylov StageN

/-- The bound `r_{Q_Q} ≤ m₁⁽¹⁾ + z₀` for every terminal configuration. -/
def RQQBound : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (rq c' b' : ℕ) (Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K))
    (S : Setup Q') (T : KrylovTerminal S), (∀ B ∈ Q', B.toBlocks₂₂ = 0) →
    sSup ((fun Y : Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K => Y.toBlocks₁₂.rank) '' (Q' : Set _)) ≤
      (Finset.univ.filter fun i => T.ε i = 1).card + T.z0

namespace StageN

variable {K : Type} [Field K]

section Counts

variable {rq c' b' : ℕ} {Q' : Submodule K (Matrix (Fin rq ⊕ Fin c') (Fin rq ⊕ Fin b') K)} {S : Setup Q'}
  (T : KrylovTerminal S)

theorem card_X_eq : Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0) =
    Fintype.card (Σ i, Fin (T.ε i)) + T.k + T.z0 := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_add_distrib]
  simp

theorem m1one_le : (Finset.univ.filter fun i => T.ε i = 1).card ≤ T.k := by
  have := Finset.card_filter_le (Finset.univ : Finset (Fin T.k)) (fun i => T.ε i = 1)
  simpa using this

theorem eps_one_of (h : (Finset.univ.filter fun i => T.ε i = 1).card = T.k) : ∀ i, T.ε i = 1 := by
  intro i
  have h' : (Finset.univ.filter fun i => T.ε i = 1).card = (Finset.univ : Finset (Fin T.k)).card := by
    rw [h, Finset.card_univ, Fintype.card_fin]
  exact Finset.filter_card_eq h' i (Finset.mem_univ i)

end Counts

namespace Norm

variable {ρ β γ : ℕ} {W : Submodule K (Pr K ρ β γ)} (N : Norm W) (T : KrylovTerminal N.setup)

/-- If the spanning triple ends with `0`, the pencil `L_y` vanishes and there is no block. -/
theorem k_eq_zero_of_w₂ (h : N.w₂ = 0) : T.k = 0 := by
  have hB : N.setup.B₂ = 0 := by rw [setup_B₂, h, map_zero]
  have hX := T.hX₂
  rw [hB] at hX
  have h0 : StageF.Xi T * Matrix.fromRows T.Pst₂ (LpadY (K := K) T.ε T.z0) = 0 := by
    have hz1 : (0 : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K).toBlocks₁₁ = 0 := rfl
    have hz2 : (0 : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K).toBlocks₂₁ = 0 := rfl
    rw [StageF.Xi, Matrix.fromCols_mul_fromRows, ← hX, hz1, hz2, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.fromRows_zero]
  have h1 : Matrix.fromRows T.Pst₂ (LpadY (K := K) T.ε T.z0) = 0 := by
    calc Matrix.fromRows T.Pst₂ (LpadY (K := K) T.ε T.z0) =
        T.Λ * StageF.Xi T * Matrix.fromRows T.Pst₂ (LpadY (K := K) T.ε T.z0) := by
          rw [show T.Λ * StageF.Xi T = 1 from T.hΛ, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
  have h3 : LpadY (K := K) T.ε T.z0 = 0 := by
    have e := congrArg Matrix.toRows₂ h1
    rw [Matrix.toRows₂_fromRows] at e
    rw [e]
    rfl
  by_contra hk
  have hk' : 0 < T.k := Nat.pos_of_ne_zero hk
  have e := congrFun (congrFun h3 ⟨⟨0, hk'⟩, ⟨0, by have := T.hε ⟨0, hk'⟩; omega⟩⟩)
    (Sum.inl ⟨⟨0, hk'⟩, ⟨1, by have := T.hε ⟨0, hk'⟩; omega⟩⟩)
  simp [LpadY, Matrix.fromCols_apply_inl, LBy] at e

end Norm

end StageN

open StageN in
/-- **The explicit Krylov stage**, from `[Tom26c, Theorem 1.4(1)]`, the Kronecker canonical form and the bound
`RQQBound`. -/
theorem stage_explicit_of (h2 : H_dim2) (hK : H_KCF) (hE4 : RQQBound) : Syz.stmt_stage_explicit := by
  intro K _ _ ρ β γ W hdim hRQ rQ
  have hbdd : BddAbove ((fun w : Pr K ρ β γ => w.1.rank) '' (W : Set (Pr K ρ β γ))) :=
    ⟨ρ, by rintro _ ⟨w, -, rfl⟩; simpa using w.1.rank_le_card_height⟩
  rcases Nat.eq_zero_or_pos rQ with h0 | hpos
  · -- `r_Q = 0`
    have hQ0 : ∀ w ∈ W, LinearMap.range w.1.mulVecLin = ⊥ := by
      intro w hw
      have h1 : w.1.rank ≤ rQ := le_csSup hbdd ⟨w, hw, rfl⟩
      have h1' : finrank K (LinearMap.range w.1.mulVecLin) = 0 := by
        change w.1.rank = 0
        omega
      exact Submodule.finrank_eq_zero.mp h1'
    have hmem : ∀ w ∈ W, ∀ u : Fin β → K, w.1 *ᵥ u ∈ (⊥ : Submodule K (Fin ρ → K)) := by
      intro w hw u
      have hu : w.1 *ᵥ u ∈ LinearMap.range w.1.mulVecLin := ⟨u, rfl⟩
      rwa [hQ0 w hw] at hu
    have hncrk : ncrkOver K ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1) ''
        (W : Set (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K))) = 0 := by
      apply Nat.le_zero.mp
      apply Popcount.ncrk_le_of_hasComp
      refine ⟨⊤, ⊥, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩ u -
        exact hmem w hw u
      · rw [finrank_bot, finrank_top, Module.finrank_fin_fun, Fintype.card_fin]
        omega
    refine ⟨0, 0, 0, 0, 0, 0, ⊤, ⊥, fun w hw u _ => hmem w hw u, by simp, ?_, by omega, Nat.zero_le _, ?_,
      by omega, ⟨0, W.zero_mem, Nat.zero_le _⟩, ?_, rfl, le_refl _, fun _ => rfl, le_refl _, ?_⟩
    · rw [finrank_top, Module.finrank_fin_fun]
      omega
    · rw [hncrk]
      exact Nat.zero_le _
    · intro w hw
      simp [Submodule.map_top, hQ0 w hw]
    · intro kt
      have hkt : kt = 0 := by
        apply Nat.le_zero.mp
        calc kt ≤ finrank K (⊥ : Submodule K (Fin γ → K)) := by
              apply Submodule.finrank_mono
              rw [Submodule.span_le]
              intro v hv
              simp only [Set.mem_iUnion] at hv
              obtain ⟨w, -, hv⟩ := hv
              rwa [Submodule.map_bot] at hv
          _ = 0 := finrank_bot K _
      refine ⟨by omega, ⟨0, W.zero_mem, by omega⟩, by omega, fun d E _ => by omega, fun _ _ h => ?_⟩
      omega
  · -- `r_Q ≥ 1`
    obtain ⟨N, hN⟩ := exists_norm hdim hpos
    have hHI := fun B (hB : B ∈ N.Qn) => MLNC.lem_higher_id K N.rq N.c' N.b' N.Qn N.Aq_mem N.rank_le B hB
    have hS : ∀ B ∈ N.Qn, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
    have hHI' : ∀ B ∈ N.Qn, ∀ j : ℕ, B.toBlocks₂₁ * B.toBlocks₁₁ ^ j * B.toBlocks₁₂ = 0 :=
      fun B hB => (hHI B hB).2
    obtain ⟨T, hKry⟩ := exists_terminal hK N.setup N.Aq_mem hHI'
    have hRt := N.hR hRQ
    obtain ⟨he1, he2, he3⟩ := StageF.stage_e N.setup T _ _ _ hRt
    have hg := StageF.stage_g N.setup T _ _ _ hRt
    obtain ⟨k, hk, hkf⟩ := StageF.stage_f h2 N.setup T hS _ _ _ hRt
    have hrQ : rQ = N.rq := hN.symm
    have hβ : β = N.rq + N.b' := by
      have := Fintype.card_congr N.eb
      simpa using this
    have hX := N.card_X_le T
    have hXe := card_X_eq T
    have hm1 := m1one_le T
    refine ⟨Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0), Fintype.card (Σ i, Fin (T.ε i)), T.z0,
      sSup ((fun Y : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K => Y.toBlocks₁₂.rank) ''
        (N.Qn : Set _)), T.k, (Finset.univ.filter fun i => T.ε i = 1).card,
      LinearMap.range (N.Fb T).mulVecLin, LinearMap.range (N.Fr T).mulVecLin,
      fun w hw u hu => N.comp_mem T hS hw hu, ?_, ?_, N.card_Y_add_le T, by omega, ?_, T.hrQQ, ?_, ?_, by omega,
      hm1, fun h => ?_, hE4 K N.rq N.c' N.b' N.Qn N.setup T hS, ?_⟩
    · have := (N.Fr T).rank_le_card_width
      rw [Fintype.card_sum] at this
      exact this
    · have h1 := N.rank_Fb T
      change β - (N.Fb T).rank ≤ rQ - _
      rw [h1]
      omega
    · rw [hrQ]
      exact N.ncrk_fst_le_QQ h2 hdim hS
    · refine ⟨N.w₀, N.hw₀, ?_⟩
      rw [N.map_eq_range T]
      exact N.le_rank_w₀ T
    · intro w hw
      rw [N.map_eq_range T]
      exact N.rank_le_s T hS hHI' hKry hw
    · rw [card_Y (eps_one_of T h)]
    · intro kt
      have hkt : kt = finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
          Set.range ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T).mulVecLin)) :=
        congrArg (fun S : Submodule K (Fin γ → K) => finrank K S) (N.kt_eq T)
      have hncrk : ncrkOver K ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1) ''
          (W : Set (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K))) ≤ k :=
        Popcount.ncrk_le_of_hasComp _ (N.hasComp_fst hk)
      refine ⟨by omega, ⟨N.w₀, N.hw₀, ?_⟩, by omega, ?_, ?_⟩
      · rw [range_map_mulVecLin]
        change kt ≤ (N.w₀.2 * N.Fr T).rank
        rw [N.snd_mul_Fr T]
        omega
      · intro d E hE
        have h1 := StageF.drow_le_of_range_le N.w₀.2 N.w₁.2 N.w₂.2 (N.Fr T) E hE.symm.le
        rw [N.drow_Fr T] at h1
        rw [N.drow_W E]
        omega
      · intro hz0 hm1e hr1 hkt1
        have hε1 := eps_one_of T hm1e
        have hrk : (N.Ψ N.w₀ * T.ΞY).rank = Fintype.card (Σ i, Fin (T.ε i)) := by
          have := (N.Ψ N.w₀ * T.ΞY).rank_le_card_width
          omega
        have hli3 : LinearIndependent K ![N.w₀, N.w₁, N.w₂] := by
          rcases N.hli with h | h
          · exact h
          · exfalso
            have hk0 := N.k_eq_zero_of_w₂ T h
            rw [card_Y hε1] at hr1
            omega
        exact N.explicit_of T hRQ hS hε1 hz0 hrk hli3

end KDV
