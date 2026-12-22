import KDV.P31NFC
import KDV.SpecP31NF
import KDV.L23MMain

/-!
# Proposition 3.1 in the coordinates of the normal forms of Lemmas 2.2 and 2.3 (`stmt_prop31_nf`)

With `k_Q = r_{1Q}` and `k_R' = r_{1R}'`:
* the explicit blocks (`P31NF.stage1`, `P31NF.stage2`): `R_{1,top} = R_b R°`, `Q_{2b,1L} = D° U_bᵀ`, `R° Q° ≡ 0`,
  `C° D° ≡ 0`; the coordinate change `g` (`P31NF.exists_g`) and `C° P_{2b,1} Q° ≡ 0` (`P31NF.cpq_zero`);
* the decomposition `P_{2b,1} = D° W₁' + A₁' R°` of `SyzGen.stmt_decomp_gen`, hence
  `P_{2b,1} = Q_{2b,1L} (U_bᵀ)⁻¹ W₁' + A₁' R_b⁻¹ R_{1,top}`;
* `ncrk(𝒩̃) ≤ k_Q + k_R'`: the row and column operations `(1 −A₁; 0 1)`, `(1 0; −W₁ 1)` bring `𝒩̃` to
  `(0 Q_{2b,1L}; R_{1,top} 0)` (`P31NF.hasComp_offdiag`); `ncrk(𝒩̃) ≥ k_Q + k_R'`: at `B₀`, `R°(1, 0, 0)` has full row rank
  and `D°(g e₀)` full column rank (Claim B), so `rank 𝒩̃(B₀) ≥ k_Q + k_R'`;
* `N ≤ ncrk(𝒩_BIG)` (Lemma 2.3(4)), `ncrk(𝒩_BIG) ≤ a + ncrk(𝒩̃)` (`L23M.ntilde_ncrk`) and `a = r − p_Q* − p_R'*`
  (`L23M.a_eq`).
-/

namespace KDV
namespace P31NF

open Matrix Module MLNC SyzGen NF

variable {K : Type} [Field K]

theorem cancel_mid {a b c d : Type} [Fintype b] [Fintype c] [DecidableEq b] (X : Matrix a b K) (U : Matrix b c K)
    (V : Matrix c b K) (Y : Matrix b d K) (h : U * V = 1) : X * U * (V * Y) = X * Y := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, h, Matrix.one_mul]

/-- `rank (X V) = rank X` when `V` has a right inverse. -/
theorem rank_mul_right_inv {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b] (X : Matrix a b K)
    (V : Matrix b c K) (V' : Matrix c b K) (h : V * V' = 1) : (X * V).rank = X.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left X V) ?_
  have e : X = X * V * V' := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  calc X.rank = (X * V * V').rank := by rw [← e]
    _ ≤ (X * V).rank := Matrix.rank_mul_le_left _ _

/-- `rank (U X) = rank X` when `U` has a left inverse. -/
theorem rank_mul_left_inv {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] (U : Matrix b a K)
    (U' : Matrix a b K) (X : Matrix a c K) (h : U' * U = 1) : (U * X).rank = X.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right U X) ?_
  have e : X = U' * (U * X) := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  calc X.rank = (U' * (U * X)).rank := by rw [← e]
    _ ≤ (U * X).rank := Matrix.rank_mul_le_right _ _

/-- **Proposition 3.1** in the coordinates of the normal forms, from the explicit-coordinate decomposition and
[Tom26c, Theorem 1.4(1)]. -/
theorem prop31_nf_of (hdec : stmt_decomp_gen) (h2 : H_dim2) : stmt_prop31_nf := by
  intro K _ _ r c b L hdim hA hrk N hN B₀ B₁ B₂ h₀ h₁ h₂ hspan F kt c'' eW W hW hW0 hRQ2 hcrk hdcol B₀' B₁' B₂'
    h₀' h₁' h₂' hspan' hmax hpos G hkt hkR
  have hM := NF.lem23_matrix K r c b L hA hrk B₀ B₁ B₂ h₀ h₁ h₂ hspan F kt c'' eW W hW hW0 hRQ2 hcrk hdcol
    B₀' B₁' B₂' h₀' h₁' h₂' hspan' hmax hpos G
  obtain ⟨ha, -, hNbig, -⟩ := hM
  -- the explicit blocks and the coordinate change
  obtain ⟨Rb, M, Bq₁, Bq₂, hMRb, -, hR1, hRQc⟩ := stage1 hA hrk h₀ h₁ h₂ hspan F eW W hW hW0 hdcol hkt
  obtain ⟨Ub, Nb, D₁, D₂, hNU, -, hQ2, hCD⟩ := stage2 F hRQ2 h₀' h₁' h₂' hspan' G hkR
  obtain ⟨g, hg, hgrel⟩ := exists_g h2 hdim hA hrk hN h₀ h₁ h₂ hspan hspan'
  have hmem : ∀ t x y : K, t • B₀ + x • B₁ + y • B₂ ∈ L := fun t x y =>
    L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂)
  have hlinP : ∀ s t x y : K, P2b1NF G (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
      t • B₀ + x • B₁ + y • B₂) = t • P2b1NF G B₀ + x • P2b1NF G B₁ + y • P2b1NF G B₂ := fun s t x y => by
    show L23M.P2b1L G _ = t • L23M.P2b1L G B₀ + x • L23M.P2b1L G B₁ + y • L23M.P2b1L G B₂
    simp only [map_add, map_smul]
    rw [show L23M.P2b1L G (Matrix.fromBlocks 1 0 0 0) = 0 from L23M.P2b1_A G, smul_zero, zero_add]
  have hlin3 : ∀ t x y : K, P2b1NF G (t • B₀ + x • B₁ + y • B₂) =
      t • P2b1NF G B₀ + x • P2b1NF G B₁ + y • P2b1NF G B₂ := fun t x y => by
    have e := hlinP 0 t x y
    rw [zero_smul, zero_add] at e
    exact e
  -- `Q_{2b,1L}` at a point of `L`, in the coordinates `g (t, x, y)`
  have hQB : ∀ s t x y : K, Q2b1LNF G (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
      t • B₀ + x • B₁ + y • B₂) = DcircG G.ε G.z0 D₁ D₂ (Syz.pc g t x y 0) (Syz.pc g t x y 1)
        (Syz.pc g t x y 2) * Ubᵀ := fun s t x y => by
    obtain ⟨s', hs'⟩ := hgrel t x y
    have e : s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂ =
        (s + s') • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
          Syz.pc g t x y 0 • B₀' + Syz.pc g t x y 1 • B₁' + Syz.pc g t x y 2 • B₂' := by
      have e0 : s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ +
          y • B₂ = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
            (t • B₀ + x • B₁ + y • B₂) := by abel
      rw [e0, hs']
      module
    rw [e, hQ2]
  -- the decomposition in explicit coordinates
  obtain ⟨W₁', A₁', hdc⟩ := hdec K F.m F.ε F.z0 G.m G.ε G.z0 F.hε G.hε F.P₁ F.P₂ Bq₁ Bq₂ hRQc g hg G.P₁ᵀ G.P₂ᵀ
    D₁ D₂ hCD (P2b1NF G B₀) (P2b1NF G B₁) (P2b1NF G B₂) (fun t x y => by
      obtain ⟨s, hs⟩ := hgrel t x y
      rw [← hlin3]
      exact cpq_zero hA hrk F hW0 G (hmem t x y) hs)
  have e1 : Ubᵀ * Nbᵀ = 1 := by rw [← Matrix.transpose_mul, hNU, Matrix.transpose_one]
  -- the decomposition for `L`
  have hdecL : ∀ B ∈ L, P2b1NF G B = Q2b1LNF G B * (Nbᵀ * W₁') + A₁' * M * R1topNF F eW W B := by
    intro B hB
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    rw [hlinP, hdc t x y, hQB, hR1, cancel_mid _ _ _ _ e1, cancel_mid _ _ _ _ hMRb]
  refine ⟨⟨Nbᵀ * W₁', A₁' * M, hdecL⟩, ?_⟩
  -- `ncrk(𝒩̃) = k_Q + k_R'`
  have hup : NF.ncrkL L (NTildeNF G) ≤ kt + G.kR := by
    have hc : Popcount.HasComp ((NTildeNF G) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))
        (Fintype.card (Fin kt) + Fintype.card (Fin G.kR)) := by
      refine Popcount.HasComp.of_mul (Matrix.fromBlocks 1 (-(A₁' * M)) 0 1) (Matrix.fromBlocks 1 0 (-(Nbᵀ * W₁')) 1)
        (Matrix.fromBlocks 1 (A₁' * M) 0 1) (Matrix.fromBlocks 1 0 (Nbᵀ * W₁') 1) ?_ ?_
        (S' := {X | ∃ (Qx : Matrix (XI G.ε G.z0 ⊕ YI G.ε) (Fin G.kR) K) (Rx : Matrix (Fin kt) (XI F.ε F.z0 ⊕ YI F.ε) K),
          X = Matrix.fromBlocks 0 Qx Rx 0}) ?_ (hasComp_offdiag _ fun X hX => hX)
      · rw [Matrix.fromBlocks_multiply]
        simp
      · rw [Matrix.fromBlocks_multiply]
        simp
      · rintro _ ⟨B, hB, rfl⟩
        refine ⟨Q2b1LNF G B, R1topNF F eW W B, ?_⟩
        rw [NTildeNF, hdecL B hB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp
    rw [Fintype.card_fin, Fintype.card_fin] at hc
    exact L23M.ncrkL_le L (NTildeNF G) hc
  have hlow : kt + G.kR ≤ NF.ncrkL L (NTildeNF G) := by
    have hB₀ : (0 : K) • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + (1 : K) • B₀ +
        (0 : K) • B₁ + (0 : K) • B₂ = B₀ := by simp
    -- `rank R_{1,top}(B₀) = k_Q`
    have hR0 : (R1topNF F eW W B₀).rank = kt := by
      have e := hR1 0 1 0 0
      rw [hB₀] at e
      rw [e, rank_mul_left_inv Rb M _ hMRb]
      refine (L23C6.rank_eq_of_vecMul_inj _ (L23C6.vecMul_inj_of _ fun u hu => ?_)).trans hkt.symm
      rw [RcircG, Matrix.vecMul_fromCols] at hu
      funext j
      have h' := congrFun hu (Sum.inr j)
      simpa using h'
    -- `rank Q_{2b,1L}(B₀) = k_R'`
    have hQ0 : (Q2b1LNF G B₀).rank = G.kR := by
      have e := hQB 0 1 0 0
      rw [hB₀] at e
      have hne : Syz.pc g 1 0 0 0 ≠ 0 ∨ Syz.pc g 1 0 0 1 ≠ 0 ∨ Syz.pc g 1 0 0 2 ≠ 0 := by
        by_contra hz
        simp only [not_or, not_not] at hz
        have hz' : g *ᵥ ![1, 0, 0] = 0 := by
          ext i
          fin_cases i
          · exact hz.1
          · exact hz.2.1
          · exact hz.2.2
        have h0 := congrFun (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det g).mpr hg)
          (hz'.trans (Matrix.mulVec_zero g).symm)) 0
        simp at h0
      have hinj := ClaimBG.claimB_gen K G.m G.ε G.z0 G.hε D₁ D₂ _ _ _ hne
      rw [e, rank_mul_right_inv _ Ubᵀ Nbᵀ e1, ← Matrix.rank_transpose, hkR]
      refine L23C6.rank_eq_of_vecMul_inj _ fun u v huv => hinj ?_
      simpa [Matrix.vecMul_transpose] using huv
    have hoff := rank_offdiag_ge (P2b1NF G B₀) (Q2b1LNF G B₀) (R1topNF F eW W B₀)
    have hle := rank_le_ncrkL L (NTildeNF G) h₀
    have hN0 : (NTildeNF G B₀).rank = (Matrix.fromBlocks (P2b1NF G B₀) (Q2b1LNF G B₀) (R1topNF F eW W B₀) 0).rank :=
      rfl
    omega
  have hnt : NF.ncrkL L (NTildeNF G) = kt + G.kR := le_antisymm hup hlow
  have hbig := L23M.ntilde_ncrk G
  refine ⟨hnt, hNbig, by omega, ?_⟩
  push_cast
  linarith

end P31NF
end KDV
