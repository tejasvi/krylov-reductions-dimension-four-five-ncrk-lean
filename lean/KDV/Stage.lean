import KDV.StageR

/-!
# One Krylov stage (`stmt_stage`)

For a pair space `W` (`dim W ≤ 3`, `R(w) Q(w) = 0`) over an algebraically closed field: if `r_Q = 0`, then `Q ≡ 0`
and `(K^β, 0)` with all parameters `0` works. Otherwise normalize `W` (`StageN.exists_norm`), run the Krylov loop
on `Q' = Φ(W)` to a terminal configuration `T` (`Krylov.exists_terminal`, from the Kronecker canonical form), and
take `s = |ιX|`, `r₁ = |ιY|`, `z₀ = T.z0`, `r_{Q_Q} = crk Q_Q(Q')`, `U = im F_b`, `V = im F_r`
((a)–(d): `Norm.comp_mem`, `Norm.ncrk_fst_le_QQ`, `Norm.le_rank_w₀`, `Norm.rank_le_s`); items (e)–(g) are
`StageF.stage_e`, `stage_f`, `stage_g` in the normalized coordinates, transported by `Norm.kt_eq`, `Norm.drow_Fr`,
`Norm.drow_W` and `Norm.hasComp_fst`.
-/

namespace KDV

open Matrix Module MLNC Krylov StageN

/-- **One Krylov stage** (Lemma 2.2(1)–(3) and Lemma 2.3(2)–(3)), from `[Tom26c, Theorem 1.4(1)]` and the
Kronecker canonical form. -/
theorem stage_of (h2 : H_dim2) (hK : H_KCF) : stmt_stage := by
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
    refine ⟨0, 0, 0, 0, ⊤, ⊥, fun w hw u _ => hmem w hw u, by simp, ?_, by omega, Nat.zero_le _, ?_,
      by omega, ⟨0, W.zero_mem, Nat.zero_le _⟩, ?_, ?_⟩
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
      refine ⟨by omega, ⟨0, W.zero_mem, by omega⟩, by omega, fun d E _ => by omega⟩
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
    refine ⟨Fintype.card ((Σ i, Fin (T.ε i + 1)) ⊕ Fin T.z0), Fintype.card (Σ i, Fin (T.ε i)), T.z0,
      sSup ((fun Y : Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K => Y.toBlocks₁₂.rank) ''
        (N.Qn : Set _)),
      LinearMap.range (N.Fb T).mulVecLin, LinearMap.range (N.Fr T).mulVecLin,
      fun w hw u hu => N.comp_mem T hS hw hu, ?_, ?_, N.card_Y_add_le T, by omega, ?_, T.hrQQ, ?_, ?_, ?_⟩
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
    · intro kt
      have hkt : kt = finrank K (Submodule.span K (⋃ (t : K) (x : K) (y : K),
          Set.range ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T).mulVecLin)) :=
        congrArg (fun S : Submodule K (Fin γ → K) => finrank K S) (N.kt_eq T)
      have hncrk : ncrkOver K ((fun w : Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K => w.1) ''
          (W : Set (Matrix (Fin ρ) (Fin β) K × Matrix (Fin γ) (Fin ρ) K))) ≤ k :=
        Popcount.ncrk_le_of_hasComp _ (N.hasComp_fst hk)
      refine ⟨by omega, ⟨N.w₀, N.hw₀, ?_⟩, by omega, ?_⟩
      · rw [range_map_mulVecLin]
        change kt ≤ (N.w₀.2 * N.Fr T).rank
        rw [N.snd_mul_Fr T]
        omega
      · intro d E hE
        have h1 := StageF.drow_le_of_range_le N.w₀.2 N.w₁.2 N.w₂.2 (N.Fr T) E hE.symm.le
        rw [N.drow_Fr T] at h1
        rw [N.drow_W E]
        omega

end KDV
