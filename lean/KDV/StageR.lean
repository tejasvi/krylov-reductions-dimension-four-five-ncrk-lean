import KDV.StageQ
import KDV.StageF

/-!
# The `R`-side of a Krylov stage, in the original coordinates

For a normalization `N` of the pair space `W` and a terminal configuration `T` of `Q' = Φ(W)`: every member of
`W` is `t w₀ + x w₁ + y w₂` (`iUnion_W`), `Ψ(w) Φ(w) = 0` gives `R(t, x, y) Q'(t, x, y) = 0` for
`R = t Ψ(w₀) + x Ψ(w₁) + y Ψ(w₂)` (`hR`), and `R(w) F_r = Ψ(w) Ξ` (`snd_mul_Fr`). Hence the column span of
`R|_V` (`V = im F_r`) and the row spans of `R(w) F_r` are those of `R Ξ` in the normalized coordinates (`kt_eq`,
`drow_Fr`, `drow_W`), and compressions of `Q'` pull back to `Q(W)` (`hasComp_fst`).
-/

namespace KDV
namespace StageN

open Matrix Module MLNC Krylov

variable {K : Type} [Field K] {ρ β γ : ℕ} {W : Submodule K (Pr K ρ β γ)}

theorem range_map_mulVecLin {l m n : Type} [Fintype m] [Fintype n] (A : Matrix m n K) (B : Matrix l m K) :
    (LinearMap.range A.mulVecLin).map B.mulVecLin = LinearMap.range (B * A).mulVecLin := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

namespace Norm

variable (N : Norm W)

theorem mem_lin (t x y : K) : t • N.w₀ + x • N.w₁ + y • N.w₂ ∈ W :=
  W.add_mem (W.add_mem (W.smul_mem t N.hw₀) (W.smul_mem x N.hw₁)) (W.smul_mem y N.hw₂)

theorem iUnion_W {α : Type} (f : Pr K ρ β γ → Set α) :
    (⋃ w ∈ (W : Set (Pr K ρ β γ)), f w) = ⋃ (t : K) (x : K) (y : K), f (t • N.w₀ + x • N.w₁ + y • N.w₂) := by
  ext v
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨w, hw, hv⟩
    obtain ⟨t, x, y, rfl⟩ := N.hspan w hw
    exact ⟨t, x, y, hv⟩
  · rintro ⟨t, x, y, hv⟩
    exact ⟨_, N.mem_lin t x y, hv⟩

theorem Ψ_lin (t x y : K) :
    N.Ψ (t • N.w₀ + x • N.w₁ + y • N.w₂) = t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂ := by
  rw [map_add, map_add, map_smul, map_smul, map_smul]

/-- `R(t, x, y) Q'(t, x, y) = 0`. -/
theorem hR (hRQ : ∀ w ∈ W, w.2 * w.1 = 0) (t x y : K) :
    (t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) *
      (t • Aq K N.rq N.c' N.b' + x • N.setup.B₁ + y • N.setup.B₂) = 0 := by
  rw [← Ψ_lin, ← Φ_lin]
  exact N.Ψ_mul_Φ (hRQ _ (N.mem_lin t x y))

theorem snd_lin (t x y : K) : t • N.w₀.2 + x • N.w₁.2 + y • N.w₂.2 = (t • N.w₀ + x • N.w₁ + y • N.w₂).2 := by
  simp

/-- Compressions of `Q'` pull back to `Q(W)`. -/
theorem hasComp_fst {k : ℕ}
    (h : Popcount.HasComp (N.Qn : Set (Matrix (Fin N.rq ⊕ Fin N.c') (Fin N.rq ⊕ Fin N.b') K)) k) :
    Popcount.HasComp ((fun w : Pr K ρ β γ => w.1) '' (W : Set (Pr K ρ β γ))) k := by
  refine Popcount.HasComp.of_mul (N.U₁.submatrix N.er.symm id) (N.V₁.submatrix id N.eb.symm)
    (N.U₁⁻¹.submatrix id N.er.symm) (N.V₁⁻¹.submatrix N.eb.symm id) ?_ ?_ ?_ h
  · rw [Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ N.hU₁, Matrix.submatrix_id_id]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ N.hV₁, Matrix.submatrix_id_id]
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [← Popcount.submatrix_mul_mul]
    rfl

variable (T : KrylovTerminal N.setup)

/-- `R(w) F_r = Ψ(w) Ξ`. -/
theorem snd_mul_Fr (w : Pr K ρ β γ) : w.2 * N.Fr T = N.Ψ w * StageF.Xi T := by
  have e : StageF.Xi T = ((Ξ T).submatrix N.er id).submatrix N.er.symm id := by
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm]
    rfl
  rw [Fr, Ψ_apply, ← Matrix.mul_assoc, e, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- The column span of `R|_V` is that of `R Ξ`. -/
theorem kt_eq :
    Submodule.span K (⋃ w ∈ (W : Set (Pr K ρ β γ)),
      ((LinearMap.range (N.Fr T).mulVecLin).map w.2.mulVecLin : Set (Fin γ → K))) =
    Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T).mulVecLin) := by
  rw [N.iUnion_W]
  congr 1
  refine Set.iUnion_congr fun t => Set.iUnion_congr fun x => Set.iUnion_congr fun y => ?_
  rw [range_map_mulVecLin, LinearMap.coe_range, snd_mul_Fr, Ψ_lin]

/-- The row spans of `R F_r` are those of `R Ξ`. -/
theorem drow_Fr :
    Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range ((t • N.w₀.2 + x • N.w₁.2 + y • N.w₂.2) * N.Fr T)ᵀ.mulVecLin) =
    Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range ((t • N.Ψ N.w₀ + x • N.Ψ N.w₁ + y • N.Ψ N.w₂) * StageF.Xi T)ᵀ.mulVecLin) := by
  congr 1
  refine Set.iUnion_congr fun t => Set.iUnion_congr fun x => Set.iUnion_congr fun y => ?_
  rw [snd_lin, snd_mul_Fr, Ψ_lin]

theorem drow_W {d : ℕ} (E : Matrix (Fin ρ) (Fin d) K) :
    Submodule.span K (⋃ w ∈ (W : Set (Pr K ρ β γ)), Set.range (w.2 * E)ᵀ.mulVecLin) =
    Submodule.span K (⋃ (t : K) (x : K) (y : K),
      Set.range ((t • N.w₀.2 + x • N.w₁.2 + y • N.w₂.2) * E)ᵀ.mulVecLin) := by
  rw [N.iUnion_W]
  congr 1

end Norm

end StageN
end KDV
