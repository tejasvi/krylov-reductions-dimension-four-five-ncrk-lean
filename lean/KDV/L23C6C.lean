import KDV.L23C6B
import KDV.L23MF
import KDV.L23ME
import KDV.L23BWrap

/-!
# The `z₀`-elimination bound of the first stage: `N ≤ r_Q + s_Q − z_{0Q} − k_Q`

In the coordinates of a normal form `F` (Lemma 2.2(1)) and a row form `W` (Lemma 2.2(3)):

* `R_{1,top}(t B₀ + x B₁ + y B₂) Q₁₂(t, x, y) ≡ 0` (`L23M.R1top_Q12`) and `d^col(R_{1,top}) = k_t`
  (`L23B.dcolL_R1top`), so the family `R_{1,top}` has no common left kernel (`eq_zero_of_dcol`);
* `Q(L)` in the coordinates of `F` therefore has a compression of size `q* + s* + (s* − z₀* − k_t)` (`hasComp_z0`),
  hence so does `Q(L)` (`Popcount.HasComp.of_mul`);
* `N ≤ ncrk(Q)` (Lemma 3.1(2)) and `q* + s* = rank Q(B₀) ≤ r_Q`.
-/

namespace KDV
namespace L23C6

open Matrix Module MLNC SyzGen NF

variable {K : Type} [Field K]

/-- A family whose column spaces span `F^κ` has no common left kernel. -/
theorem eq_zero_of_dcol {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)} {κ μ : Type}
    [Fintype κ] [DecidableEq κ] [Fintype μ] (M : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K → Matrix κ μ K)
    (hd : Fintype.card κ ≤ dcolL L M) (u : κ → K) (hu : ∀ B ∈ L, u ᵥ* M B = 0) : u = 0 := by
  let Sp := Submodule.span K (⋃ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)),
    Set.range (M B).mulVecLin)
  have htop : Sp = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_le Sp
    rw [Module.finrank_fintype_fun_eq_card] at h1 ⊢
    exact le_antisymm h1 hd
  let φ : (κ → K) →ₗ[K] K :=
    { toFun := fun v => u ⬝ᵥ v
      map_add' := fun v w => dotProduct_add u v w
      map_smul' := fun a v => dotProduct_smul a u v }
  have hle : Sp ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr fun v hv => ?_
    simp only [Set.mem_iUnion] at hv
    obtain ⟨B, hB, w, rfl⟩ := hv
    show u ⬝ᵥ (M B *ᵥ w) = 0
    rw [Matrix.dotProduct_mulVec, hu B hB, zero_dotProduct]
  funext i
  have hi : Pi.single i 1 ∈ LinearMap.ker φ := hle (htop ▸ Submodule.mem_top)
  have e : φ (Pi.single i 1) = u i := by
    show u ⬝ᵥ Pi.single i 1 = u i
    rw [dotProduct_single, mul_one]
  rw [← e]
  exact hi

theorem reindex_sandwich {l m n o p q : Type} [Fintype m] [Fintype n] (A : Matrix l m K) (X : Matrix m n K)
    (C : Matrix n o K) (e₁ : l ≃ p) (e₃ : o ≃ q) :
    (A * X * C).reindex e₁ e₃ = A.reindex e₁ (Equiv.refl _) * X * C.reindex (Equiv.refl _) e₃ := by
  ext i j
  simp [Matrix.mul_apply]

variable {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- **The first-stage `z₀`-elimination bound** `N ≤ r_Q + s_Q − z_{0Q} − k_Q`. -/
theorem z0_stage1 [IsAlgClosed K] (h2 : H_dim2)
    (hA : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) ∈ L) (hrk : ∀ B ∈ L, B.rank ≤ r)
    (h₀ : B₀ ∈ L) (h₁ : B₁ ∈ L) (h₂ : B₂ ∈ L)
    (hspan : ∀ B ∈ L, ∃ s t x y : K,
      B = s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) + t • B₀ + x • B₁ + y • B₂)
    (F : NF22 L B₀ B₁ B₂) {kt c'' : ℕ} (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (hW : IsUnit W.det) (hW0 : ∀ B ∈ L, ((W * B.toBlocks₂₁ * F.S⁻¹).reindex eW F.eR).toBlocks₂₁ = 0)
    (hdcol : dcolL L (R1NF F) = kt) :
    (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) : ℤ) - r ≤
      (crkL L (fun B => B.toBlocks₁₂) : ℤ) + Fintype.card (XI F.ε F.z0) - F.z0 - kt := by
  -- the row block `R_{1,top}`, linear in `(t, x, y)`
  have hlin3 : ∀ t x y : K, R1topNF F eW W (t • B₀ + x • B₁ + y • B₂) =
      t • R1topNF F eW W B₀ + x • R1topNF F eW W B₁ + y • R1topNF F eW W B₂ := fun t x y => by
    show L23M.R1topL F eW W (t • B₀ + x • B₁ + y • B₂) =
      t • L23M.R1topL F eW W B₀ + x • L23M.R1topL F eW W B₁ + y • L23M.R1topL F eW W B₂
    rw [map_add, map_add, map_smul, map_smul, map_smul]
  have hmem : ∀ t x y : K, t • B₀ + x • B₁ + y • B₂ ∈ L := fun t x y =>
    L.add_mem (L.add_mem (L.smul_mem t h₀) (L.smul_mem x h₁)) (L.smul_mem y h₂)
  have hRQ : ∀ t x y : K, (t • R1topNF F eW W B₀ + x • R1topNF F eW W B₁ + y • R1topNF F eW W B₂) *
      Q12NF F.ε F.z0 F.n F.P₁ F.P₂ F.QQ₁ F.QQ₂ t x y = 0 := fun t x y => by
    have e := L23M.R1top_Q12 hA hrk hspan hW0 (hmem t x y)
    rw [hlin3, L23M.QNF, F.form t x y, Matrix.toBlocks_fromBlocks₁₂] at e
    exact e
  -- no common left kernel
  have hfull : ∀ u : Fin kt → K, u ᵥ* R1topNF F eW W B₀ = 0 → u ᵥ* R1topNF F eW W B₁ = 0 →
      u ᵥ* R1topNF F eW W B₂ = 0 → u = 0 := by
    intro u hu0 hu1 hu2
    refine eq_zero_of_dcol (L := L) (R1topNF F eW W)
      (by rw [Fintype.card_fin, L23B.dcolL_R1top F eW W hW hW0 hdcol]) u fun B hB => ?_
    obtain ⟨s, t, x, y, rfl⟩ := hspan B hB
    have e : R1topNF F eW W (s • (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) +
        t • B₀ + x • B₁ + y • B₂) = s • R1topNF F eW W (Matrix.fromBlocks 1 0 0 0) +
          (t • R1topNF F eW W B₀ + x • R1topNF F eW W B₁ + y • R1topNF F eW W B₂) := by
      show L23M.R1topL F eW W _ = s • L23M.R1topL F eW W _ +
        (t • L23M.R1topL F eW W B₀ + x • L23M.R1topL F eW W B₁ + y • L23M.R1topL F eW W B₂)
      simp only [map_add, map_smul]
      abel
    rw [e, L23M.R1top_A, smul_zero, zero_add, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul,
      Matrix.vecMul_smul, Matrix.vecMul_smul, hu0, hu1, hu2]
    simp
  -- the compression of `Q(L)` in the coordinates of `F`
  have hc := hasComp_z0 h2 F.hε hRQ hfull ((L23M.QNF F) '' (L : Set _)) (by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨t, x, y, e⟩ := L23M.QNF_form F hspan hB
    exact ⟨_, _, t, x, y, e⟩)
  rw [Fintype.card_fin] at hc
  have hQ : Popcount.HasComp ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) '' (L : Set _))
      (F.q + Fintype.card (XI F.ε F.z0) + (Fintype.card (Σ i, Fin (F.ε i + 1)) - kt)) := by
    refine Popcount.HasComp.of_mul (F.S.reindex F.eR (Equiv.refl _)) (F.T.reindex (Equiv.refl _) F.eC)
      (F.S⁻¹.reindex (Equiv.refl _) F.eR) (F.T⁻¹.reindex F.eC (Equiv.refl _)) ?_ ?_ ?_ hc
    · rw [L23M.reindex_mul_reindex, Matrix.nonsing_inv_mul _ F.hS, Matrix.reindex_refl_refl]
    · rw [L23M.reindex_mul_reindex, Matrix.mul_nonsing_inv _ F.hT, Matrix.reindex_refl_refl]
    · rintro _ ⟨B, hB, rfl⟩
      exact ⟨B, hB, reindex_sandwich _ _ _ _ _⟩
  have hn := Popcount.ncrk_le_of_hasComp _ hQ
  have hHI := (MLNC.lem_higher_id_2 K r c b L hA hrk).2
  have hmin := min_le_left (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₁₂) ''
    (L : Set _))) (ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) '' (L : Set _)))
  -- `q* + s* = rank Q(B₀) ≤ r_Q`
  have hq := F.hq
  have hcrk : B₀.toBlocks₁₂.rank ≤ crkL L (fun B => B.toBlocks₁₂) := by
    refine le_csSup ⟨b, ?_⟩ ⟨B₀, h₀, rfl⟩
    rintro _ ⟨B, -, rfl⟩
    exact (Matrix.rank_le_card_width _).trans (by simp)
  have hcard : Fintype.card (XI F.ε F.z0) = Fintype.card (Σ i, Fin (F.ε i + 1)) + F.z0 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hkt2 : kt ≤ Fintype.card (Σ i, Fin (F.ε i + 1)) := by
    have := rank_Hpen_add_le F.hε hRQ 0 0
    rw [rank_Rb_eq F.hε hRQ hfull, Fintype.card_fin] at this
    omega
  omega

end L23C6
end KDV
