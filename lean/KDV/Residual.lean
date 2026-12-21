import KDV.ResidualLA

/-!
# Lemma 2.1: the residual compression bound

Let `L` be a space of `(r + c) × (r + b)` matrices over an algebraically closed field, all of rank `≤ r`, with
`A = diag(I_r, 0) ∈ L`; write `B = (P Q; R S)`, so `S = 0`, `R Q = 0` and `R P Q = 0` (Lemma 3.1 of the MLNC
library). Fix a compression `(U, V)` of `Q(L)`, `p = dim V`, `q = b − dim U`.

*Adapted coordinates* (`Coords`): `K^r = V ⊕ V'` with embeddings `E₁, E₂` and coordinate maps `T₁, T₂`, and
`K^b = U ⊕ U'` with embeddings `G₁, G₂` and coordinate maps `H₁, H₂`. In these coordinates
`Q = (Q₁₁ Q₁₂; Q₂₁ 0)` with `Q₁₂ = T₁ Q G₁` (`T₂ Q G₁ = 0`), and the *residual matrix* is
`𝓜(B) = (P₂₁ Q₂₁; R₁ 0)` with `P₂₁ = T₂ P E₁`, `Q₂₁ = T₂ Q G₂`, `R₁ = R E₁` (`resM`, `resM_eq`).

* `𝓜(A) = 0`, so `dim 𝓜(L) ≤ dim L − 1` (`finrank_res`).
* A compression `(U_𝓜, V_𝓜)` of `𝓜(L)` gives the compression `(J U_𝓜 + (0 ⊕ U), Π⁻¹ V_𝓜)` of `L`, of size at
  most `r` more (`ncrk_le_of_res`), so `ncrk(𝓜) ≥ ncrk(L) − r`.
* The row spaces of `𝓜(B)` contain those of `R₁(B) = R(B) E₁` (`rowSpan_res`), so `d_row(𝓜) ≥ d_R − (r − p)`.
* Pointwise, `rank 𝓜(B) + rank R(B) + rank Q₁₂(B) ≤ r + rank R₁(B)` (`rank_resM_le`, by `rank_residual_le`),
  hence `rank 𝓜(B) + rank R(B) + 2 rank Q(B) ≤ r + p + 2q` (`rank_resM_le'`). At a common generic point
  (`exists_generic3`), `crk(𝓜) ≤ r − r_R − 2 r_Q + p + 2q`.

`residual_explicit` collects these properties of the explicit `𝓜`; `lem_residual` is Lemma 2.1.
-/

namespace KDV
namespace Residual

open Matrix Module MLNC

variable {K : Type} [Field K]

/-- Adapted coordinates for a compression `(U, V)`. -/
structure Coords (r b : ℕ) (U : Submodule K (Fin b → K)) (V : Submodule K (Fin r → K)) where
  /-- `dim V' = r − p`. -/
  p' : ℕ
  /-- `q = b − dim U`. -/
  q : ℕ
  E₁ : Matrix (Fin r) (Fin (finrank K V)) K
  E₂ : Matrix (Fin r) (Fin p') K
  T₁ : Matrix (Fin (finrank K V)) (Fin r) K
  T₂ : Matrix (Fin p') (Fin r) K
  G₁ : Matrix (Fin b) (Fin (finrank K U)) K
  G₂ : Matrix (Fin b) (Fin q) K
  H₁ : Matrix (Fin (finrank K U)) (Fin b) K
  H₂ : Matrix (Fin q) (Fin b) K
  hE : E₁ * T₁ + E₂ * T₂ = 1
  hT₁E₁ : T₁ * E₁ = 1
  hT₁E₂ : T₁ * E₂ = 0
  hT₂E₁ : T₂ * E₁ = 0
  hT₂E₂ : T₂ * E₂ = 1
  hV : ∀ v ∈ V, T₂ *ᵥ v = 0
  hG : G₁ * H₁ + G₂ * H₂ = 1
  hH₁G₁ : H₁ * G₁ = 1
  hH₁G₂ : H₁ * G₂ = 0
  hH₂G₁ : H₂ * G₁ = 0
  hH₂G₂ : H₂ * G₂ = 1
  hU : ∀ α, G₁ *ᵥ α ∈ U
  hp : finrank K V + p' = r
  hq : finrank K U + q = b

theorem exists_coords {r b : ℕ} (U : Submodule K (Fin b → K)) (V : Submodule K (Fin r → K)) :
    Nonempty (Coords r b U V) := by
  obtain ⟨p', E₁, E₂, T₁, T₂, hE, h11, h12, h21, h22, hV, -, hp⟩ := exists_adapted V
  obtain ⟨q, G₁, G₂, H₁, H₂, hG, g11, g12, g21, g22, -, hU, hq⟩ := exists_adapted U
  rw [Fintype.card_fin] at hp hq
  exact ⟨⟨p', q, E₁, E₂, T₁, T₂, G₁, G₂, H₁, H₂, hE, h11, h12, h21, h22, hV, hG, g11, g12, g21, g22, hU, hp, hq⟩⟩

variable {r c b : ℕ} {U : Submodule K (Fin b → K)} {V : Submodule K (Fin r → K)}

/-! ### The residual matrix -/

/-- The residual matrix `𝓜(B) = Π B J` in adapted coordinates. -/
noncomputable def resM (D : Coords r b U V) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K :=
  Matrix.fromBlocks D.T₂ 0 0 1 * B * Matrix.fromBlocks D.E₁ 0 0 D.G₂

/-- **`𝓜(B) = (T₂ P E₁  T₂ Q G₂; R E₁  S G₂)`.** -/
theorem resM_eq (D : Coords r b U V) (B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) :
    resM D B = Matrix.fromBlocks (D.T₂ * B.toBlocks₁₁ * D.E₁) (D.T₂ * B.toBlocks₁₂ * D.G₂)
      (B.toBlocks₂₁ * D.E₁) (B.toBlocks₂₂ * D.G₂) := by
  unfold resM
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul]

/-- `B ↦ 𝓜(B)` as a linear map. -/
noncomputable def resLin (D : Coords r b U V) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K where
  toFun := resM D
  map_add' A B := by simp only [resM, Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp only [resM, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The residual space `𝓜(L)`. -/
noncomputable def resSpace (D : Coords r b U V) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)) :
    Submodule K (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K) :=
  L.map (resLin D)

/-! ### Identities in adapted coordinates -/

theorem T₂_mul_G₁ (D : Coords r b U V) {Q : Matrix (Fin r) (Fin b) K} (hQ : ∀ u ∈ U, Q *ᵥ u ∈ V) :
    D.T₂ * (Q * D.G₁) = 0 := by
  have h : ∀ w, (D.T₂ * (Q * D.G₁)) *ᵥ w = 0 := fun w => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact D.hV _ (hQ _ (D.hU w))
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem split_E {n : Type} [Fintype n] (D : Coords r b U V) {Y : Matrix (Fin r) n K} (hY : D.T₂ * Y = 0) :
    D.E₁ * (D.T₁ * Y) = Y := by
  calc D.E₁ * (D.T₁ * Y) = D.E₁ * (D.T₁ * Y) + D.E₂ * (D.T₂ * Y) := by rw [hY, Matrix.mul_zero, add_zero]
    _ = (D.E₁ * D.T₁ + D.E₂ * D.T₂) * Y := by rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Y := by rw [D.hE, Matrix.one_mul]

theorem split_R {m n : Type} [Fintype n] (D : Coords r b U V) (R : Matrix m (Fin r) K) (Y : Matrix (Fin r) n K) :
    R * Y = R * (D.E₁ * (D.T₁ * Y)) + R * (D.E₂ * (D.T₂ * Y)) := by
  rw [← Matrix.mul_add, ← Matrix.mul_assoc D.E₁, ← Matrix.mul_assoc D.E₂, ← Matrix.add_mul, D.hE, Matrix.one_mul]

/-! ### The pointwise rank bound -/

/-- **`rank 𝓜(B) + rank R(B) + rank Q₁₂(B) ≤ r + rank R₁(B)`.** -/
theorem rank_resM_le (D : Coords r b U V) {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (hS : B.toBlocks₂₂ = 0) (hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0)
    (hRPQ : B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0) (hQ : ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) :
    (resM D B).rank + B.toBlocks₂₁.rank + (D.T₁ * B.toBlocks₁₂ * D.G₁).rank ≤ r + (B.toBlocks₂₁ * D.E₁).rank := by
  have hY := T₂_mul_G₁ D hQ
  have hEY := split_E D hY
  have h1 : B.toBlocks₂₁ * D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁) = 0 := by
    have h := split_R D B.toBlocks₂₁ (B.toBlocks₁₂ * D.G₁)
    rw [hY, Matrix.mul_zero, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc, hRQ, Matrix.zero_mul] at h
    simp only [Matrix.mul_assoc]
    exact h.symm
  have h2 : B.toBlocks₂₁ * D.E₁ * (D.T₁ * B.toBlocks₁₁ * D.E₁) * (D.T₁ * B.toBlocks₁₂ * D.G₁) +
      B.toBlocks₂₁ * D.E₂ * (D.T₂ * B.toBlocks₁₁ * D.E₁) * (D.T₁ * B.toBlocks₁₂ * D.G₁) = 0 := by
    have h := split_R D B.toBlocks₂₁ (B.toBlocks₁₁ * (B.toBlocks₁₂ * D.G₁))
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRPQ, Matrix.zero_mul] at h
    rw [← hEY] at h
    simp only [Matrix.mul_assoc] at h ⊢
    exact h.symm
  have h3 : B.toBlocks₂₁ * D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₂) +
      B.toBlocks₂₁ * D.E₂ * (D.T₂ * B.toBlocks₁₂ * D.G₂) = 0 := by
    have h := split_R D B.toBlocks₂₁ (B.toBlocks₁₂ * D.G₂)
    rw [← Matrix.mul_assoc, hRQ, Matrix.zero_mul] at h
    simp only [Matrix.mul_assoc] at h ⊢
    exact h.symm
  have hmain := rank_residual_le (D.T₁ * B.toBlocks₁₁ * D.E₁) (D.T₂ * B.toBlocks₁₁ * D.E₁)
    (D.T₁ * B.toBlocks₁₂ * D.G₂) (D.T₂ * B.toBlocks₁₂ * D.G₂) (D.T₁ * B.toBlocks₁₂ * D.G₁)
    (B.toBlocks₂₁ * D.E₁) (B.toBlocks₂₁ * D.E₂) h1 h2 h3
  have hres : resM D B = Matrix.fromBlocks (D.T₂ * B.toBlocks₁₁ * D.E₁) (D.T₂ * B.toBlocks₁₂ * D.G₂)
      (B.toBlocks₂₁ * D.E₁) (0 : Matrix (Fin c) (Fin D.q) K) := by
    rw [resM_eq, hS, Matrix.zero_mul]
  have hR : B.toBlocks₂₁.rank ≤ (Matrix.fromCols (B.toBlocks₂₁ * D.E₁) (B.toBlocks₂₁ * D.E₂)).rank := by
    have e : Matrix.fromCols (B.toBlocks₂₁ * D.E₁) (B.toBlocks₂₁ * D.E₂) * Matrix.fromRows D.T₁ D.T₂ =
        B.toBlocks₂₁ := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, D.hE,
        Matrix.mul_one]
    calc B.toBlocks₂₁.rank = _ := by rw [e]
      _ ≤ _ := Matrix.rank_mul_le_left _ _
  rw [hres]
  have hp := D.hp
  omega

/-- **`rank 𝓜(B) + rank R(B) + 2 rank Q(B) ≤ r + p + 2q`.** -/
theorem rank_resM_le' (D : Coords r b U V) {B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (hS : B.toBlocks₂₂ = 0) (hRQ : B.toBlocks₂₁ * B.toBlocks₁₂ = 0)
    (hRPQ : B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0) (hQ : ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) :
    (resM D B).rank + B.toBlocks₂₁.rank + 2 * B.toBlocks₁₂.rank ≤ r + finrank K V + 2 * D.q := by
  have h := rank_resM_le D hS hRQ hRPQ hQ
  have hY := T₂_mul_G₁ D hQ
  have hEY := split_E D hY
  -- `R₁ Q₁₂ = 0`
  have h1 : B.toBlocks₂₁ * D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁) = 0 := by
    have h' := split_R D B.toBlocks₂₁ (B.toBlocks₁₂ * D.G₁)
    rw [hY, Matrix.mul_zero, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc, hRQ, Matrix.zero_mul] at h'
    simp only [Matrix.mul_assoc]
    exact h'.symm
  have hsyl := Matrix.rank_mul_ge (B.toBlocks₂₁ * D.E₁) (D.T₁ * B.toBlocks₁₂ * D.G₁)
  rw [h1, Matrix.rank_zero, Fintype.card_fin] at hsyl
  -- `rank Q ≤ rank Q₁₂ + q`
  have hQ12 : B.toBlocks₁₂.rank ≤ (D.T₁ * B.toBlocks₁₂ * D.G₁).rank + D.q := by
    have e : B.toBlocks₁₂ = B.toBlocks₁₂ * D.G₁ * D.H₁ + B.toBlocks₁₂ * D.G₂ * D.H₂ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, D.hG, Matrix.mul_one]
    have e1 : (B.toBlocks₁₂ * D.G₁ * D.H₁).rank ≤ (D.T₁ * B.toBlocks₁₂ * D.G₁).rank := by
      calc (B.toBlocks₁₂ * D.G₁ * D.H₁).rank ≤ (B.toBlocks₁₂ * D.G₁).rank := Matrix.rank_mul_le_left _ _
        _ = (D.E₁ * (D.T₁ * B.toBlocks₁₂ * D.G₁)).rank := by rw [Matrix.mul_assoc D.T₁, hEY]
        _ ≤ _ := Matrix.rank_mul_le_right _ _
    have e2 : (B.toBlocks₁₂ * D.G₂ * D.H₂).rank ≤ D.q := by
      calc (B.toBlocks₁₂ * D.G₂ * D.H₂).rank ≤ (B.toBlocks₁₂ * D.G₂).rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin D.q) := Matrix.rank_le_card_width _
        _ = D.q := Fintype.card_fin _
    calc B.toBlocks₁₂.rank = _ := by rw [← e]
      _ ≤ _ := rank_add_le_res _ _
      _ ≤ _ := by omega
  omega

/-! ### Dimension, compressions and row spaces -/

theorem resM_A (D : Coords r b U V) :
    resM D (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) = 0 := by
  rw [resM_eq]
  simp [D.hT₂E₁]

/-- **`dim 𝓜(L) ≤ dim L − 1`.** -/
theorem finrank_res (D : Coords r b U V) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : 1 ≤ r) : finrank K (resSpace D L) + 1 ≤ finrank K L := by
  have h := LinearMap.finrank_range_add_finrank_ker ((resLin D).domRestrict L)
  rw [LinearMap.range_domRestrict] at h
  have hpos : 0 < finrank K (LinearMap.ker ((resLin D).domRestrict L)) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    have hmem : (⟨_, hA⟩ : L) ∈ LinearMap.ker ((resLin D).domRestrict L) := by
      rw [LinearMap.mem_ker]
      exact resM_A D
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrArg (fun x : L =>
      (x : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (Sum.inl ⟨0, hr⟩) (Sum.inl ⟨0, hr⟩)) hmem
    simp at this
  unfold resSpace
  omega

/-- **A compression of `𝓜(L)` of size `k` gives `ncrk(L) ≤ r + k`.** -/
theorem ncrk_le_of_res (D : Coords r b U V) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) {k : ℕ}
    (h : Popcount.HasComp (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) k) :
    ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) ≤ r + k := by
  obtain ⟨UM, VM, hUVM, hk⟩ := h
  let Pb : Matrix (Fin D.p' ⊕ Fin c) (Fin r ⊕ Fin c) K := Matrix.fromBlocks D.T₂ 0 0 1
  let Jb : Matrix (Fin r ⊕ Fin b) (Fin (finrank K V) ⊕ Fin D.q) K := Matrix.fromBlocks D.E₁ 0 0 D.G₂
  let J0 : Matrix (Fin r ⊕ Fin b) (Fin (finrank K U)) K := Matrix.fromRows 0 D.G₁
  let G := Jb.mulVecLin.coprod J0.mulVecLin
  -- `G` is injective
  let Lf : Matrix (Fin (finrank K V) ⊕ Fin D.q) (Fin r ⊕ Fin b) K := Matrix.fromBlocks D.T₁ 0 0 D.H₂
  let L0 : Matrix (Fin (finrank K U)) (Fin r ⊕ Fin b) K := Matrix.fromCols 0 D.H₁
  have hLJ : Lf * Jb = 1 := by
    simp only [Lf, Jb, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, D.hT₁E₁,
      D.hH₂G₂, Matrix.fromBlocks_one]
  have hLJ0 : Lf * J0 = 0 := by
    simp only [Lf, J0, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero, D.hH₂G₁,
      Matrix.fromRows_zero]
  have hL0J : L0 * Jb = 0 := by
    simp only [L0, Jb, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.zero_mul, add_zero, D.hH₁G₂,
      Matrix.fromCols_zero]
  have hL0J0 : L0 * J0 = 1 := by
    simp only [L0, J0, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add, D.hH₁G₁]
  have hG : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, z⟩ hyz
    have e : Jb *ᵥ y + J0 *ᵥ z = 0 := hyz
    have ey := congrArg (Lf *ᵥ ·) e
    have ez := congrArg (L0 *ᵥ ·) e
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hLJ, hLJ0, hL0J, hL0J0, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, Matrix.mulVec_zero] at ey ez
    rw [ey, ez]
    rfl
  let UL := (UM.prod (⊤ : Submodule K (Fin (finrank K U) → K))).map G
  let VL := VM.comap Pb.mulVecLin
  have hUV : ∀ B ∈ (L : Set (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)), ∀ x ∈ UL, B *ᵥ x ∈ VL := by
    intro B hB x hx
    obtain ⟨⟨y, z⟩, hyz, rfl⟩ := Submodule.mem_map.mp hx
    have hy : y ∈ UM := (Submodule.mem_prod.mp hyz).1
    have hPBJ0 : Pb * B * J0 = 0 := by
      have hY := T₂_mul_G₁ D (hQ B hB)
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
      simp only [Pb, J0, Matrix.fromBlocks_multiply, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, hS B hB]
      rw [Matrix.mul_assoc, hY, Matrix.fromRows_zero]
    show Pb *ᵥ (B *ᵥ (Jb *ᵥ y + J0 *ᵥ z)) ∈ VM
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hPBJ0, Matrix.zero_mulVec, add_zero]
    exact hUVM (resM D B) ⟨B, hB, rfl⟩ y hy
  have h1 := HigherId2.ncrk_reindex_le (L : Set _) UL VL hUV
  have h2 : finrank K UL = finrank K UM + finrank K U := by
    rw [← (Submodule.equivMapOfInjective G hG _).finrank_eq, HigherId2.finrank_prod', finrank_top,
      Module.finrank_fin_fun]
  have h3 : finrank K VL ≤ finrank K VM + finrank K V := by
    change finrank K (VM.comap Pb.mulVecLin) ≤ _
    have k1 := finrank_comap_le Pb.mulVecLin VM
    have k2 := Submodule.finrank_mono (inf_le_left : VM ⊓ LinearMap.range Pb.mulVecLin ≤ VM)
    have k3 := LinearMap.finrank_range_add_finrank_ker Pb.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at k3
    have k4 : D.p' + c ≤ Pb.rank := by
      have e : Pb * Matrix.fromBlocks D.E₂ 0 0 (1 : Matrix (Fin c) (Fin c) K) = 1 := by
        simp only [Pb, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          Matrix.mul_one, D.hT₂E₂, Matrix.fromBlocks_one]
      have e1 := Matrix.rank_mul_le_left Pb (Matrix.fromBlocks D.E₂ 0 0 (1 : Matrix (Fin c) (Fin c) K))
      rw [e, Matrix.rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at e1
      exact e1
    have e2 : Pb.rank = finrank K (LinearMap.range Pb.mulVecLin) := rfl
    have hp := D.hp
    omega
  have h4 := Submodule.finrank_le UM
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h4
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hk
  have hp := D.hp
  have hq := D.hq
  omega

/-- **The row spaces of `𝓜(L)` contain `E₁ᵀ` of those of `R(L)`**: `d_R ≤ d_row(𝓜) + (r − p)`. -/
theorem rowSpan_res (D : Coords r b U V) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0) :
    finrank K (Submodule.span K (⋃ X ∈ ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) ''
      (L : Set _)), Set.range Xᵀ.mulVecLin)) ≤
      finrank K (rowSpan (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K))) +
        D.p' := by
  let ιp : (Fin (finrank K V) → K) →ₗ[K] (Fin (finrank K V) ⊕ Fin D.q → K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  have hιp : ∀ v, ιp v = Sum.elim v 0 := fun v => by
    funext i
    rcases i with i | i <;> rfl
  let f := ιp ∘ₗ D.E₁ᵀ.mulVecLin
  have hle : (Submodule.span K (⋃ X ∈ ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) ''
      (L : Set _)), Set.range Xᵀ.mulVecLin)).map f ≤
      rowSpan (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨X, ⟨B, hB, rfl⟩, w, rfl⟩ := hx
    apply Submodule.subset_span
    simp only [Set.mem_iUnion]
    refine ⟨resM D B, ⟨B, hB, rfl⟩, Sum.elim 0 w, ?_⟩
    show (resM D B)ᵀ *ᵥ Sum.elim 0 w = ιp (D.E₁ᵀ *ᵥ (B.toBlocks₂₁ᵀ *ᵥ w))
    rw [hιp, resM_eq, hS B hB, Matrix.zero_mul, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
    simp [Matrix.transpose_mul, Matrix.mulVec_mulVec]
  have h1 := finrank_le_map_add f (Submodule.span K (⋃ X ∈ ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
    B.toBlocks₂₁) '' (L : Set _)), Set.range Xᵀ.mulVecLin))
  have h2 := Submodule.finrank_mono hle
  have h3 : finrank K (LinearMap.ker f) ≤ D.p' := by
    have hker : LinearMap.ker f = LinearMap.ker D.E₁ᵀ.mulVecLin := by
      rw [LinearMap.ker_comp]
      have : LinearMap.ker ιp = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro v hv
        rw [hιp] at hv
        funext i
        exact congrFun hv (Sum.inl i)
      rw [this, Submodule.comap_bot]
    rw [hker]
    have k1 := LinearMap.finrank_range_add_finrank_ker D.E₁ᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at k1
    have k2 : finrank K V ≤ D.E₁ᵀ.rank := by
      have e : D.E₁ᵀ * D.T₁ᵀ = 1 := by rw [← Matrix.transpose_mul, D.hT₁E₁, Matrix.transpose_one]
      have e1 := Matrix.rank_mul_le_left D.E₁ᵀ D.T₁ᵀ
      rw [e, Matrix.rank_one, Fintype.card_fin] at e1
      exact e1
    have e2 : D.E₁ᵀ.rank = finrank K (LinearMap.range D.E₁ᵀ.mulVecLin) := rfl
    have hp := D.hp
    omega
  omega

/-! ### The explicit residual -/

/-- **The explicit residual `𝓜(L)`** in adapted coordinates `D` for a compression `(U, V)` of `Q(L)`:
`𝓜(B) = (P₂₁ Q₂₁; R₁ 0)`; `dim 𝓜(L) ≤ dim L − 1`; compressions of `𝓜(L)` of size `k` give `ncrk(L) ≤ r + k`;
`d_R ≤ d_row(𝓜) + (r − p)`; and for every `B ∈ L`, `rank 𝓜(B) + rank R(B) + rank Q₁₂(B) ≤ r + rank R₁(B)` and
`rank 𝓜(B) + rank R(B) + 2 rank Q(B) ≤ r + p + 2q`. -/
theorem residual_explicit (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hr : 1 ≤ r) (hS : ∀ B ∈ L, B.toBlocks₂₂ = 0)
    (hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0)
    (hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0)
    (hQ : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V) (D : Coords r b U V) :
    (∀ B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K, resM D B = Matrix.fromBlocks (D.T₂ * B.toBlocks₁₁ * D.E₁)
      (D.T₂ * B.toBlocks₁₂ * D.G₂) (B.toBlocks₂₁ * D.E₁) (B.toBlocks₂₂ * D.G₂)) ∧
    finrank K (resSpace D L) + 1 ≤ finrank K L ∧
    (∀ k, Popcount.HasComp (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K)) k →
      ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) ≤ r + k) ∧
    finrank K (Submodule.span K (⋃ X ∈ ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K => B.toBlocks₂₁) ''
      (L : Set _)), Set.range Xᵀ.mulVecLin)) ≤
      finrank K (rowSpan (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K))) +
        D.p' ∧
    (∀ B ∈ L, (resM D B).rank + B.toBlocks₂₁.rank + (D.T₁ * B.toBlocks₁₂ * D.G₁).rank ≤
      r + (B.toBlocks₂₁ * D.E₁).rank) ∧
    (∀ B ∈ L, (resM D B).rank + B.toBlocks₂₁.rank + 2 * B.toBlocks₁₂.rank ≤ r + finrank K V + 2 * D.q) :=
  ⟨resM_eq D, finrank_res D L hA hr, fun _ h => ncrk_le_of_res D L hS hQ h, rowSpan_res D L hS,
    fun B hB => rank_resM_le D (hS B hB) (hRQ B hB) (hRPQ B hB) (hQ B hB),
    fun B hB => rank_resM_le' D (hS B hB) (hRQ B hB) (hRPQ B hB) (hQ B hB)⟩

/-! ### Lemma 2.1 -/

/-- `B ↦ R(B)` as a linear map. -/
def blk₂₁ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin c) (Fin r) K where
  toFun B := B.toBlocks₂₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `B ↦ Q(B)` as a linear map. -/
def blk₁₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K →ₗ[K] Matrix (Fin r) (Fin b) K where
  toFun B := B.toBlocks₁₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Residual

open Residual Matrix Module MLNC in
/-- **Lemma 2.1** (`lem:m-comp-gen`), the residual compression bound. -/
theorem lem_residual : stmt_lem_residual := by
  intro K _ _ m r c b L hdim hA hrank ncrkLK hN LQ LR rQ rR dR U V hQ
  have hHI := fun B (hB : B ∈ L) => MLNC.lem_higher_id K r c b L hA hrank B hB
  have hS : ∀ B ∈ L, B.toBlocks₂₂ = 0 := fun B hB => (hHI B hB).1
  have hRQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 0
  have hRPQ : ∀ B ∈ L, B.toBlocks₂₁ * B.toBlocks₁₁ * B.toBlocks₁₂ = 0 := fun B hB => by
    simpa using (hHI B hB).2 1
  have hQ' : ∀ B ∈ L, ∀ u ∈ U, B.toBlocks₁₂ *ᵥ u ∈ V := fun B hB u hu => hQ _ ⟨B, hB, rfl⟩ u hu
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have h := HigherId2.ncrk_reindex_le (L : Set _) (⊤ : Submodule K (Fin r ⊕ Fin b → K))
      (⊥ : Submodule K (Fin r ⊕ Fin c → K)) (by
      intro B hB u _
      have hrk : finrank K (LinearMap.range B.mulVecLin) = 0 := by
        have := hrank B hB
        change finrank K (LinearMap.range B.mulVecLin) ≤ r at this
        omega
      rw [Submodule.finrank_eq_zero] at hrk
      have hu : B *ᵥ u ∈ LinearMap.range B.mulVecLin := ⟨u, rfl⟩
      rwa [hrk] at hu)
    rw [finrank_bot, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin] at h
    have hN' : r + 1 ≤ ncrkOver K ((fun B : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L : Set _)) := hN
    omega
  obtain ⟨D⟩ := exists_coords (K := K) U V
  let 𝓜 := (resSpace D L).map (Matrix.reindexLinearEquiv K K finSumFinEquiv finSumFinEquiv).toLinearMap
  have hcar : (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv) '' (resSpace D L : Set _) := by
    simp only [𝓜, Submodule.map_coe]
    rfl
  obtain ⟨-, hdimM, hcomp, hrow, -, hpt⟩ := residual_explicit L hA hr hS hRQ hRPQ hQ' D
  refine ⟨D.p' + c, finrank K V + D.q, 𝓜, ?_, ?_, ?_, ?_⟩
  · have h2 : finrank K 𝓜 = finrank K (resSpace D L) := LinearEquiv.finrank_map_eq _ _
    omega
  · have hc := Popcount.hasComp_ncrk (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K))
    rw [hcar] at hc
    have h := hcomp _ (hasComp_of_reindex finSumFinEquiv finSumFinEquiv _ hc)
    rw [← hcar] at h
    have hN' : r + 1 ≤ ncrkLK := hN
    change ncrkLK ≤ r + _ at h
    omega
  · have h1 : finrank K (rowSpan (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c)
        (Fin (finrank K V) ⊕ Fin D.q) K))) ≤
        finrank K (rowSpan (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K))) := by
      rw [hcar]
      exact finrank_rowSpan_le_reindex _ _ _
    have h2 : dR ≤ finrank K (rowSpan (resSpace D L : Set (Matrix (Fin D.p' ⊕ Fin c)
      (Fin (finrank K V) ⊕ Fin D.q) K))) + D.p' := hrow
    have hp := D.hp
    change (dR : ℤ) + finrank K V - r ≤
      finrank K (rowSpan (𝓜 : Set (Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K)))
    omega
  · -- the commutative rank of `𝓜`
    have hsup : sSup ((fun X : Matrix (Fin (D.p' + c)) (Fin (finrank K V + D.q)) K => X.rank) ''
        (𝓜 : Set _)) = sSup ((fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) ''
        (resSpace D L : Set _)) := by
      rw [hcar]
      exact sSup_rank_reindex _ _ _
    -- the three maxima are attained
    obtain ⟨_, ⟨B₁, hB₁, rfl⟩, hk₁⟩ := Nat.sSup_mem
      (s := (fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) ''
        (resSpace D L : Set _))
      ⟨0, 0, zero_mem _, Matrix.rank_zero⟩
      ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
    obtain ⟨_, ⟨B₂, hB₂, rfl⟩, hk₂⟩ := Nat.sSup_mem
      (s := (fun X : Matrix (Fin c) (Fin r) K => X.rank) '' LR)
      ⟨_, _, ⟨_, hA, rfl⟩, rfl⟩
      ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
    obtain ⟨_, ⟨B₃, hB₃, rfl⟩, hk₃⟩ := Nat.sSup_mem
      (s := (fun X : Matrix (Fin r) (Fin b) K => X.rank) '' LQ)
      ⟨_, _, ⟨_, hA, rfl⟩, rfl⟩
      ⟨_, by rintro _ ⟨X, -, rfl⟩; exact X.rank_le_card_width⟩
    obtain ⟨B₀, hB₀, g1, g2, g3⟩ := exists_generic3 L (resLin D) blk₂₁ blk₁₂ hB₁ hB₂ hB₃ hk₁.symm.le
      (show rR ≤ (blk₂₁ B₂).rank from hk₂.symm.le) (show rQ ≤ (blk₁₂ B₃).rank from hk₃.symm.le)
    have hB := hpt B₀ hB₀
    change sSup ((fun X : Matrix (Fin D.p' ⊕ Fin c) (Fin (finrank K V) ⊕ Fin D.q) K => X.rank) ''
      (resSpace D L : Set _)) ≤ (resM D B₀).rank at g1
    change rR ≤ B₀.toBlocks₂₁.rank at g2
    change rQ ≤ B₀.toBlocks₁₂.rank at g3
    rw [hsup]
    have hq := D.hq
    omega

end KDV
