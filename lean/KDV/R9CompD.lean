import KDV.R9CompB
import KDV.R9CompC

/-!
# The compressions at `r = 9`

Each branch of `BranchCert` gives a compression of size `13` of `L` (`hasComp67`, `hasComp85`, `hasComp76`,
`hasComp58`): the certificate turns into the vanishing of the transformed entries on the uncovered block (through
the frame shape of `blk G * M * blk Gi` for the conjugated data), and `hasComp_branch` transfers the cover back to
`L`. Hence `ncrk(L) ≤ 13` (`r9_comp`).
-/

namespace KDV
namespace R9Comp

open Matrix MLNC R9

variable {K : Type} [Field K]

section branches

variable {c b : ℕ} {L : Submodule K (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)} (F : R9Frame L)
  (G Gi : Matrix (Fin 3) (Fin 3) K)

/-- **The cover `(6, 7)`** (branches `cover67Lin` and `cover67Rank1`). -/
theorem hasComp67 (a : K) (hGi : Gi * G = 1) (hv : ∀ t x y : K, (G * Syz.SEP.lin3 F.d.v5 t x y) 0 0 = 0)
    (hP : ∀ (t x y : K) (k : S3), (G * Syz.SEP.lin3 F.d.P21 t x y) 0 k = a * F.d.Ro t x y 0 k) :
    Popcount.HasComp (L : Set (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)) 13 := by
  have h := hasComp_branch F G Gi hGi (Sum.inr (Sum.inl 0)) (c67 a) (Sum.inr (Sum.inl 0)) 0 rfl rfl
    (R67 F.c₂) (C67 F.b₂) fun t x y Z hs => by
      have hs' := hs
      obtain ⟨-, h2, -, -, h5, -, -, h8, -, -, -, -, -⟩ := hs'
      exact core67 a Z hs (fun k => by rw [h2, lin3_conj_P21, hP t x y k, h8, conj_Ro])
        (by rw [h5, lin3_conj_v5, hv t x y])
  rwa [card67] at h

/-- **The cover `(8, 5)`** (branch `cover85`). -/
theorem hasComp85 (bv : Fin 3 → K) (cv : S3 → K) (hGi : Gi * G = 1)
    (hP : ∀ (t x y : K) (i : S3) (j : Fin 3), j ≠ 0 →
      (Syz.SEP.lin3 F.d.P32 t x y * Gi) i j = F.d.Dp t x y i 0 * bv j + cv i * (Syz.SEP.lin3 F.d.rt t x y * Gi) 0 j) :
    Popcount.HasComp (L : Set (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)) 13 := by
  have h := hasComp_branch F G Gi hGi (Sum.inr (Sum.inr (Sum.inl 0))) (c85r cv) (Sum.inr (Sum.inl 0)) (c85c bv)
    rfl rfl (R85 F.c₂) (C85 F.b₂) fun t x y Z hs => by
      have hs' := hs
      obtain ⟨-, -, h3, h4, -, -, -, -, -, h10, -, -, -⟩ := hs'
      exact core85 bv cv Z hs fun s j hj => by
        rw [h3, lin3_conj_P32, hP t x y s j hj, h4, h10, lin3_conj_rt, conj_Dp]
  rwa [card85] at h

/-- **The cover `(7, 6)`** (branch `cover76`). -/
theorem hasComp76 (b₀ : K) (hGi : Gi * G = 1) (hr : ∀ t x y : K, (Syz.SEP.lin3 F.d.rt t x y * Gi) 0 0 = 0)
    (hP : ∀ (t x y : K) (i : S3), (Syz.SEP.lin3 F.d.P32 t x y * Gi) i 0 = F.d.Dp t x y i 0 * b₀) :
    Popcount.HasComp (L : Set (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)) 13 := by
  have h := hasComp_branch F G Gi hGi (Sum.inr (Sum.inl 0)) 0 (Sum.inr (Sum.inl 0)) (c76 b₀) rfl rfl
    (R76 F.c₂) (C76 F.b₂) fun t x y Z hs => by
      have hs' := hs
      obtain ⟨-, -, h3, h4, -, -, -, -, -, h10, -, -, -⟩ := hs'
      exact core76 b₀ Z hs (by rw [h10, lin3_conj_rt, hr t x y])
        fun s => by rw [h3, lin3_conj_P32, hP t x y s, h4, conj_Dp]
  rwa [card76] at h

/-- **The cover `(5, 8)`** (branch `cover58`). -/
theorem hasComp58 (av : Fin 3 → K) (cv : S3 → K) (hGi : Gi * G = 1)
    (hP : ∀ (t x y : K) (j : Fin 3) (k : S3), j ≠ 0 →
      (G * Syz.SEP.lin3 F.d.P21 t x y) j k = av j * F.d.Ro t x y 0 k - (G * Syz.SEP.lin3 F.d.v5 t x y) j 0 * cv k) :
    Popcount.HasComp (L : Set (Matrix (Fin 9 ⊕ Fin c) (Fin 9 ⊕ Fin b) K)) 13 := by
  have h := hasComp_branch F G Gi hGi (Sum.inr (Sum.inl 0)) (c58r av) (Sum.inr (Sum.inr (Sum.inl 0))) (c58c cv)
    rfl rfl (R58 F.c₂) (C58 F.b₂) fun t x y Z hs => by
      have hs' := hs
      obtain ⟨-, h2, -, -, h5, -, -, h8, -, -, -, -, -⟩ := hs'
      exact core58 av cv Z hs fun j k hj => by
        rw [h2, lin3_conj_P21, hP t x y j k hj, h8, conj_Ro, h5, lin3_conj_v5]
  rwa [card58] at h

end branches

/-- **Theorem 1.1(2) at `r = 9`, the compressions**: for a space `L` with a frame, every branch of the case
analysis gives `ncrk(L) ≤ 13`. -/
theorem r9_comp : stmt_r9_comp := by
  intro K _ c b L F hcert
  apply ncrkB_le_of_hasComp
  rcases hcert with ⟨G, Gi, a, -, hGi, hv, hP⟩ | ⟨G, Gi, bv, cv, -, hGi, hP⟩ | ⟨G, Gi, b₀, -, hGi, hr, hP⟩ |
    ⟨G, Gi, av, cv, -, hGi, hP⟩ | ⟨G, Gi, a, -, hGi, hv, hP⟩
  · exact hasComp67 F G Gi a hGi hv hP
  · exact hasComp85 F G Gi bv cv hGi hP
  · exact hasComp76 F G Gi b₀ hGi hr hP
  · exact hasComp58 F G Gi av cv hGi hP
  · exact hasComp67 F G Gi a hGi hv hP

end R9Comp
end KDV
