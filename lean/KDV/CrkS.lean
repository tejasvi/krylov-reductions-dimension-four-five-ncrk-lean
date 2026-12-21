import KDV.ResidualLA

/-!
# `crk(Q₁₂) ≤ s`: the Laurent-series step of Lemma 2.2(1), without Laurent series

Let `P ∈ Mat_s(K)`, `QQ ∈ Mat_{s × b'}(K)`, `Rr ∈ Mat_{m × s}(K)` with `Rr P^k QQ = 0` for every `k ≥ 0`. The Krylov
space `𝒦 = Σ_k im(P^k QQ)` is `P`-invariant, contains `im QQ` and lies in `ker Rr` (`krylov`). For every `t`, the
matrix `M = (t·1 + P  QQ; Rr  0)` maps the subspace `U₀ = {(v, w) : v ∈ 𝒦}` (of dimension `dim 𝒦 + b'`) into
`𝒦 ⊕ 0`, so `rank M ≤ dim 𝒦 + (s + b' − dim U₀) = s` (`rank_block_le`, via the compression bound `rank_le_of_maps`).
No invertibility of `t·1 + P`, no perturbation and no assumption on `K` are needed.

`crk_le` is the statement for the pencils `P(x, y) = x P₁ + y P₂`, `QQ(x, y)`, `Rr(x, y)`.
-/

namespace KDV.CrkS

open Matrix Module

variable {K : Type} [Field K]

/-- **A compression bounds the rank**: if `M` maps `U₀` into `Y`, then `rank M + dim U₀ ≤ dim Y + n`. -/
theorem rank_le_of_maps {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n K) (U₀ : Submodule K (n → K))
    (Y : Submodule K (m → K)) (h : ∀ u ∈ U₀, M *ᵥ u ∈ Y) :
    M.rank + finrank K U₀ ≤ finrank K Y + Fintype.card n := by
  have h1 := Residual.finrank_comap_le M.mulVecLin Y
  have h2 : U₀ ≤ Y.comap M.mulVecLin := fun u hu => h u hu
  have h3 := Submodule.finrank_mono h2
  have h4 := Submodule.finrank_mono (inf_le_left : Y ⊓ LinearMap.range M.mulVecLin ≤ Y)
  have h5 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h5
  have e : M.rank = finrank K (LinearMap.range M.mulVecLin) := rfl
  omega

variable {s b' m : ℕ}

/-- The Krylov space `𝒦 = Σ_k im(P^k QQ)`. -/
noncomputable def krylov (P : Matrix (Fin s) (Fin s) K) (QQ : Matrix (Fin s) (Fin b') K) : Submodule K (Fin s → K) :=
  ⨆ k : ℕ, LinearMap.range (P ^ k * QQ).mulVecLin

theorem le_krylov (P : Matrix (Fin s) (Fin s) K) (QQ : Matrix (Fin s) (Fin b') K) (k : ℕ) :
    LinearMap.range (P ^ k * QQ).mulVecLin ≤ krylov P QQ :=
  le_iSup (fun k : ℕ => LinearMap.range (P ^ k * QQ).mulVecLin) k

/-- `𝒦` is `P`-invariant. -/
theorem map_P_le (P : Matrix (Fin s) (Fin s) K) (QQ : Matrix (Fin s) (Fin b') K) :
    (krylov P QQ).map P.mulVecLin ≤ krylov P QQ := by
  unfold krylov
  rw [Submodule.map_iSup]
  refine iSup_le fun k => ?_
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  have hmem : (P ^ (k + 1) * QQ) *ᵥ w ∈ LinearMap.range (P ^ (k + 1) * QQ).mulVecLin := ⟨w, rfl⟩
  have e : (P ^ (k + 1) * QQ) *ᵥ w = P *ᵥ ((P ^ k * QQ) *ᵥ w) := by
    rw [pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [e] at hmem
  exact le_iSup (fun k : ℕ => LinearMap.range (P ^ k * QQ).mulVecLin) (k + 1) hmem

/-- `𝒦 ⊆ ker Rr` when `Rr P^k QQ = 0` for all `k`. -/
theorem krylov_le_ker {P : Matrix (Fin s) (Fin s) K} {QQ : Matrix (Fin s) (Fin b') K}
    {Rr : Matrix (Fin m) (Fin s) K} (h : ∀ k : ℕ, Rr * P ^ k * QQ = 0) :
    krylov P QQ ≤ LinearMap.ker Rr.mulVecLin := by
  unfold krylov
  refine iSup_le fun k => ?_
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  show Rr *ᵥ ((P ^ k * QQ) *ᵥ w) = 0
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h k, Matrix.zero_mulVec]

/-- **`rank (t·1 + P  QQ; Rr  0) ≤ s`** when `Rr P^k QQ = 0` for every `k`. -/
theorem rank_block_le (P : Matrix (Fin s) (Fin s) K) (QQ : Matrix (Fin s) (Fin b') K) (Rr : Matrix (Fin m) (Fin s) K)
    (h : ∀ k : ℕ, Rr * P ^ k * QQ = 0) (t : K) :
    (Matrix.fromBlocks (t • 1 + P) QQ Rr 0 : Matrix (Fin s ⊕ Fin m) (Fin s ⊕ Fin b') K).rank ≤ s := by
  set 𝒦 := krylov P QQ
  let g : (Fin s ⊕ Fin b' → K) →ₗ[K] (Fin s → K) := LinearMap.funLeft K K Sum.inl
  -- `M` maps `U₀ = 𝒦.comap g` into `𝒦 ⊕ 0`
  have hmaps : ∀ u ∈ 𝒦.comap g,
      (Matrix.fromBlocks (t • 1 + P) QQ Rr 0 : Matrix (Fin s ⊕ Fin m) (Fin s ⊕ Fin b') K) *ᵥ u ∈
        𝒦.map (Matrix.fromRows (1 : Matrix (Fin s) (Fin s) K) (0 : Matrix (Fin m) (Fin s) K)).mulVecLin := by
    intro u hu
    have hv : u ∘ Sum.inl ∈ 𝒦 := hu
    have hR : Rr *ᵥ (u ∘ Sum.inl) = 0 := LinearMap.mem_ker.mp (krylov_le_ker h hv)
    have hPv : P *ᵥ (u ∘ Sum.inl) ∈ 𝒦 := map_P_le P QQ (Submodule.mem_map_of_mem hv)
    have hQw : QQ *ᵥ (u ∘ Sum.inr) ∈ 𝒦 := by
      have hmem : (P ^ 0 * QQ) *ᵥ (u ∘ Sum.inr) ∈ krylov P QQ := le_krylov P QQ 0 ⟨u ∘ Sum.inr, rfl⟩
      rwa [pow_zero, Matrix.one_mul] at hmem
    refine ⟨(t • 1 + P) *ᵥ (u ∘ Sum.inl) + QQ *ᵥ (u ∘ Sum.inr), ?_, ?_⟩
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact add_mem (add_mem (Submodule.smul_mem _ t hv) hPv) hQw
    · show Matrix.fromRows (1 : Matrix (Fin s) (Fin s) K) (0 : Matrix (Fin m) (Fin s) K) *ᵥ
          ((t • 1 + P) *ᵥ (u ∘ Sum.inl) + QQ *ᵥ (u ∘ Sum.inr)) = Matrix.fromBlocks (t • 1 + P) QQ Rr 0 *ᵥ u
      rw [Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
        Matrix.zero_mulVec, add_zero, hR]
  -- `dim U₀ ≥ dim 𝒦 + b'`
  have hg : Function.Surjective g := fun v => ⟨Sum.elim v 0, rfl⟩
  have hker : finrank K (LinearMap.ker g) = b' := by
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  have hU₀ : finrank K 𝒦 + b' ≤ finrank K (𝒦.comap g) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict (𝒦.comap g))
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hg] at h1
    have hle : LinearMap.ker g ≤ (LinearMap.ker (g.domRestrict (𝒦.comap g))).map (𝒦.comap g).subtype := by
      intro x hx
      have hxU : x ∈ 𝒦.comap g := by
        show g x ∈ 𝒦
        rw [LinearMap.mem_ker.mp hx]
        exact zero_mem _
      exact ⟨⟨x, hxU⟩, by simpa [LinearMap.mem_ker] using hx, rfl⟩
    have h2 := Submodule.finrank_mono hle
    have h3 := Submodule.finrank_map_le (𝒦.comap g).subtype (LinearMap.ker (g.domRestrict (𝒦.comap g)))
    omega
  have hY := Submodule.finrank_map_le
    (Matrix.fromRows (1 : Matrix (Fin s) (Fin s) K) (0 : Matrix (Fin m) (Fin s) K)).mulVecLin 𝒦
  have hb := rank_le_of_maps _ (𝒦.comap g) _ hmaps
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hb
  omega

/-- **Stage item (d)**, `crk(Q₁₂) ≤ s`: for pencils `P(x, y) = x P₁ + y P₂`, `QQ(x, y) = x Q₁ + y Q₂`,
`Rr(x, y) = x R₁ + y R₂` with `Rr(x, y) P(x, y)^k QQ(x, y) = 0` for all `x, y, k`, every
`(t·1 + P(x, y)  QQ(x, y); Rr(x, y)  0)` has rank `≤ s`. -/
theorem crk_le (P₁ P₂ : Matrix (Fin s) (Fin s) K) (Q₁ Q₂ : Matrix (Fin s) (Fin b') K)
    (R₁ R₂ : Matrix (Fin m) (Fin s) K)
    (h : ∀ x y : K, ∀ k : ℕ, (x • R₁ + y • R₂) * (x • P₁ + y • P₂) ^ k * (x • Q₁ + y • Q₂) = 0) :
    ∀ t x y : K, (Matrix.fromBlocks (t • 1 + (x • P₁ + y • P₂)) (x • Q₁ + y • Q₂) (x • R₁ + y • R₂) 0 :
      Matrix (Fin s ⊕ Fin m) (Fin s ⊕ Fin b') K).rank ≤ s :=
  fun t x y => rank_block_le _ _ _ (h x y) t

end KDV.CrkS
