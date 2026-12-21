import KDV.SpecP31N
import KDV.P31EB
import KDV.L23ME

/-!
# Proposition 3.1: `ncrk(𝒩_BIG) ≤ a + r_{1Q} + r_{1R}'` (`stmt_prop31_nbig_le`)

Moving the `a` columns `S_{2a}` of `𝒩_BIG(B)` to the front (`L23M.colE2`), the remaining columns form `Ñ(B)`
(`ResTilde.resT_eq`, as `S(B) = 0` on `L` by Lemma 3.1(1)). A compression of `Ñ(L)` of size `k` therefore gives one
of `𝒩_BIG(L)` of size `a + k` (`L23M.hasComp_of_toCols₂`), and `ncrk Ñ(L) = r_{1Q} + r_{1R}'`
(`prop31_ncrk_eq_of`).
-/

namespace KDV
namespace SyzGen

open Matrix Module MLNC

/-- **Proposition 3.1**, the bound on `𝒩_BIG`, from the decomposition `P = D W₁ + A₁ R°` and
`[Tom26c, Theorem 1.4(1)]`. -/
theorem prop31_nbig_le_of (hdec : stmt_decomp_gen) (h2 : H_dim2) : stmt_prop31_nbig_le := by
  intro K _ _ r c b L hdim hA hrk N hN m ε z0 m' ε' z0' U V D₁ DC U₂ V₂ hQ hE1 hQ₂ hE2 Pm hPr hPi a Ka _hKa _hKi _ha
  have heq := prop31_ncrk_eq_of hdec h2 K r c b L hdim hA hrk hN m ε z0 m' ε' z0' U V D₁ DC U₂ V₂ hQ hE1 hQ₂ hE2
    Pm hPr hPi
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (MLNC.lem_higher_id K r c b L hA hrk B hB).1
  -- a compression of `Ñ(L)`
  have hcar : (ResTilde.resTF D₁ Pm L : Set (Matrix (Fin (Fintype.card (XI ε' z0' ⊕ YI ε') + c))
      (Fin (finrank K V + D₁.q)) K)) = (Matrix.reindex finSumFinEquiv finSumFinEquiv) ''
        ((ResTilde.resT D₁ Pm) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))) := by
    simp only [ResTilde.resTF, ResTilde.resTSpace, Submodule.map_coe]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, ncrkOver K (ResTilde.resTF D₁ Pm L : Set (Matrix (Fin (Fintype.card (XI ε' z0' ⊕ YI ε') + c))
      (Fin (finrank K V + D₁.q)) K)) = k := ⟨_, rfl⟩
  have h0 : Popcount.HasComp (ResTilde.resTF D₁ Pm L : Set (Matrix (Fin (Fintype.card (XI ε' z0' ⊕ YI ε') + c))
      (Fin (finrank K V + D₁.q)) K)) k := hk ▸ Popcount.hasComp_ncrk _
  rw [hk] at heq
  rw [hcar] at h0
  have h1 := Residual.hasComp_of_reindex finSumFinEquiv finSumFinEquiv _ h0
  -- deleting the columns `S_{2a}` of `𝒩_BIG` leaves `Ñ`
  have hset : (fun X : Matrix (Fin (Fintype.card (XI ε' z0' ⊕ YI ε')) ⊕ Fin c)
      (Fin a ⊕ (Fin (finrank K V) ⊕ Fin D₁.q)) K => X.toCols₂) ''
      ((Matrix.reindex (Equiv.refl _) L23M.colE2) '' ((NBigT D₁ Pm Ka) ''
        (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)))) =
      (ResTilde.resT D₁ Pm) '' (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun B hB => ?_
    rw [ResTilde.resT_eq D₁ Pm (hS B hB)]
    ext (i | i) (j | j) <;> rfl
  rw [← hset] at h1
  have h2' := L23M.hasComp_of_toCols₂ _ h1
  have h3 := Residual.hasComp_of_reindex (Equiv.refl _) L23M.colE2 _ h2'
  rw [Fintype.card_fin] at h3
  have h4 := L23M.ncrkL_le L (NBigT D₁ Pm Ka) h3
  omega

end SyzGen
end KDV
