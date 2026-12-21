import KDV.Cons
import KDV.LP
import MLNC.Popcount
import MLNC.PopcountF
import MLNC.FieldInv
import MLNC.PrReduce
import MLNC.PrConvAux

/-!
# The dimension recursion for `α_F(m)`

* `alpha_base_change`: `α_F(m) ≤ α_{F̄}(m)`. A linear matrix over `F` and its base change to `F̄` have the same
  commutative rank (`commRank_bc`) and the same `ncrk` (`ncrkL_bc`, by field invariance over `F̄`).
* `alpha_step`: for algebraically closed `K` and `m ≥ 2`, `α_K(m) ≤ 1 + α_K(m − 1)/2`. Let `L = span{A_j}`, all ranks
  `≤ r = crk(L)`, and put an element of maximal rank `ρ ≤ r` into the form `diag(I_ρ, 0)`. By Lemma 3.1(2),
  `ncrk(L) ≤ ρ + min(ncrk Q(L), ncrk R(L))` with `r_Q + r_R ≤ ρ`; since `diag(I_ρ, 0) ↦ 0`, the spaces `Q(L)`, `R(L)`
  have dimension `≤ m − 1`, so `ncrk Q(L) ≤ α_K(m − 1) r_Q` and `ncrk R(L) ≤ α_K(m − 1) r_R`, and the minimum is at most
  `α_K(m − 1) ρ / 2`.
* `alpha_upper_of`: with Theorem 1.4(1), induction from `m = 5` gives `α_F(m) ≤ 2 − 743/(3564 · 2^{m−5})`.
-/

namespace KDV.Rec

open MLNC Matrix Module

/-! ### Elementary facts about `α_F(m)` -/

theorem alpha_nonneg (F : Type) [Field F] (m : ℕ) : 0 ≤ alphaF F m :=
  Real.sSup_nonneg (by rintro x ⟨n, c, b, M, -, -, rfl⟩; positivity)

theorem alpha_bddAbove (F : Type) [Field F] (m : ℕ) :
    BddAbove {x | ∃ (n : Fin 1 → ℕ) (c b : ℕ) (M : MdMatrix F n (Fin c) (Fin b)),
      n 0 ≤ m ∧ 0 < commRank M ∧ x = (ncrkL M : ℝ) / commRank M} :=
  ⟨2, fun x hx => Cons.alpha_bdd (ncrk_popcount_of ncrk_popcount_inf) F m x hx⟩

theorem le_alpha {F : Type} [Field F] {m : ℕ} {n : Fin 1 → ℕ} {c b : ℕ} (M : MdMatrix F n (Fin c) (Fin b))
    (hn : n 0 ≤ m) (hpos : 0 < commRank M) : (ncrkL M : ℝ) / commRank M ≤ alphaF F m :=
  le_csSup (alpha_bddAbove F m) ⟨n, c, b, M, hn, hpos, rfl⟩

/-! ### Base change -/

section BaseChange

variable {K : Type} [Field K] (E : Type) [Field E] [Algebra K E] {d : ℕ} {n : Fin d → ℕ}

/-- The base change of an `ℳ_d`-matrix along `K → E`. -/
def bc {α β : Type} (M : MdMatrix K n α β) : MdMatrix E n α β := fun a b' j => algebraMap K E (M a b' j)

/-- The commutative rank is invariant under field extension. -/
theorem commRank_bc {α β : Type} [Fintype α] [Fintype β] (M : MdMatrix K n α β) :
    commRank (bc E M) = commRank M := by
  let φ : MvPolynomial ((i : Fin d) × Fin (n i)) K →+* FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) E) :=
    (algebraMap _ _).comp (MvPolynomial.map (algebraMap K E))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ (algebraMap K E).injective)
  have h1 : generic (bc E M) = (PrUb.mpoly M).map φ := by
    ext a b'
    simp [generic, PrUb.mpoly, bc, φ]
  have h2 : commRank M = ((PrUb.mpoly M).map (algebraMap _ (FractionRing _))).rank := rfl
  show (generic (bc E M)).rank = _
  rw [h1, h2]
  exact PrUb.rank_map_injective φ hφ _

/-- Compressions over `E` of a set of matrices over `K` are those of its image in matrices over `E`. -/
theorem ncrk_range_map {c b : ℕ} {ι : Type} (A : ι → Matrix (Fin c) (Fin b) K) :
    ncrkOver E (Set.range fun j => (A j).map (algebraMap K E)) = ncrkOver E (Set.range A) := by
  unfold ncrkOver
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, FieldInv.map_alg_id]

end BaseChange

theorem ncrkL_bc {F : Type} [Field F] {n : Fin 1 → ℕ} {c b : ℕ} (M : MdMatrix F n (Fin c) (Fin b)) :
    ncrkL (bc (AlgebraicClosure F) M) = ncrkL M := by
  obtain ⟨-, h⟩ := lem_field_invariance (AlgebraicClosure F) n c b (bc (AlgebraicClosure F) M)
  have h' : ncrkOver (AlgebraicClosure F) (Set.range (coeffMats (bc (AlgebraicClosure F) M))) =
      ncrkOver (AlgebraicClosure (AlgebraicClosure F)) (Set.range (coeffMats (bc (AlgebraicClosure F) M))) := h
  unfold ncrkL
  rw [← h']
  exact ncrk_range_map (AlgebraicClosure F) (coeffMats M)

/-- `α_F(m) ≤ α_{F̄}(m)`. -/
theorem alpha_base_change (F : Type) [Field F] (m : ℕ) : alphaF F m ≤ alphaF (AlgebraicClosure F) m := by
  refine Real.sSup_le ?_ (alpha_nonneg _ m)
  rintro x ⟨n, c, b, M, hn, hpos, rfl⟩
  have h := le_alpha (bc (AlgebraicClosure F) M) hn (by rwa [commRank_bc])
  rwa [commRank_bc, ncrkL_bc] at h

/-! ### Linear matrices over an infinite field -/

section Inf

variable {K : Type} [Field K] {c b : ℕ}

/-- The monomials of an `ℳ_1`-matrix: `Fin (n 0) ≃ ∏_{i : Fin 1} Fin (n i)`. -/
def idx1 (n : Fin 1 → ℕ) : Fin (n 0) ≃ ((i : Fin 1) → Fin (n i)) where
  toFun k := fun i => Fin.cases k (fun k' => k'.elim0) i
  invFun j := j 0
  left_inv _ := rfl
  right_inv j := by
    funext i
    fin_cases i
    rfl

/-- `∑_j p_j A_j` is the evaluation at `p`. -/
theorem sum_coeffMats {n : Fin 1 → ℕ} (M : MdMatrix K n (Fin c) (Fin b)) (p : (i : Fin 1) → Fin (n i) → K) :
    ∑ k, p 0 k • coeffMats M k = evalAt M p := by
  ext a b'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, evalAt, Fin.prod_univ_one]
  exact Fintype.sum_equiv (idx1 n) _ _ fun k => mul_comm _ _

/-- The members of `span{A_j}` are the evaluations. -/
theorem mem_span_coeffMats {n : Fin 1 → ℕ} (M : MdMatrix K n (Fin c) (Fin b)) (B : Matrix (Fin c) (Fin b) K) :
    B ∈ Submodule.span K (Set.range (coeffMats M)) ↔ ∃ p : (i : Fin 1) → Fin (n i) → K, evalAt M p = B := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i => Fin.cases x (fun k => k.elim0) i, (sum_coeffMats M _).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p 0, sum_coeffMats M p⟩

theorem rank_le_commRank {n : Fin 1 → ℕ} (M : MdMatrix K n (Fin c) (Fin b)) {B : Matrix (Fin c) (Fin b) K}
    (hB : B ∈ Submodule.span K (Set.range (coeffMats M))) : B.rank ≤ commRank M := by
  obtain ⟨p, rfl⟩ := (mem_span_coeffMats M B).mp hB
  exact PrUb.rank_evalAt_le M p

/-- Compressions of a set of matrices are those of its span. -/
theorem ncrk_span {ι : Type} (A : ι → Matrix (Fin c) (Fin b) K) :
    ncrkOver K ((Submodule.span K (Set.range A) : Submodule K _) : Set (Matrix (Fin c) (Fin b) K)) =
      ncrkOver K (Set.range A) := by
  unfold ncrkOver
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, FieldInv.map_alg_id]
  constructor
  · rintro ⟨U, V, h, hs⟩
    exact ⟨U, V, fun B hB u hu => h B (Submodule.subset_span hB) u hu, hs⟩
  · rintro ⟨U, V, h, hs⟩
    refine ⟨U, V, fun B hB u hu => ?_, hs⟩
    have hB' : B ∈ Submodule.span K (Set.range A) := hB
    clear hB
    induction hB' using Submodule.span_induction with
    | mem x hx => exact h x hx u hu
    | zero =>
      rw [Matrix.zero_mulVec]
      exact V.zero_mem
    | add x y _ _ hx hy =>
      rw [Matrix.add_mulVec]
      exact V.add_mem hx hy
    | smul a x _ hx =>
      rw [Matrix.smul_mulVec]
      exact V.smul_mem a hx

theorem ncrkL_eq {n : Fin 1 → ℕ} (M : MdMatrix K n (Fin c) (Fin b)) :
    ncrkL M = ncrkOver K (Set.range (coeffMats M)) := by
  obtain ⟨-, h⟩ := lem_field_invariance K n c b M
  exact h.symm

/-- The linear matrix with coefficient matrices `A_0, …, A_{k−1}`. -/
def mk {k : ℕ} (A : Fin k → Matrix (Fin c) (Fin b) K) : MdMatrix K (fun _ : Fin 1 => k) (Fin c) (Fin b) :=
  fun a b' j => A (j 0) a b'

/-- Over an infinite field, a space of dimension `≤ m'` with all ranks `≤ s` has `ncrk ≤ α_K(m') s`. -/
theorem ncrk_le_alpha [Infinite K] {p q m' s : ℕ} (L' : Submodule K (Matrix (Fin p) (Fin q) K))
    (hdim : finrank K L' ≤ m') (hrk : ∀ B ∈ L', B.rank ≤ s) :
    (ncrkOver K (L' : Set (Matrix (Fin p) (Fin q) K)) : ℝ) ≤ alphaF K m' * s := by
  let bs := Module.finBasis K L'
  let A : Fin (finrank K L') → Matrix (Fin p) (Fin q) K := fun j => (bs j : Matrix (Fin p) (Fin q) K)
  have hspan : Submodule.span K (Set.range A) = L' := by
    have h : Set.range A = L'.subtype '' Set.range bs := by
      rw [← Set.range_comp]
      rfl
    rw [h, ← Submodule.map_span, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hc : coeffMats (mk A) = A := rfl
  have hncrk : ncrkL (mk A) = ncrkOver K (L' : Set (Matrix (Fin p) (Fin q) K)) := by
    rw [ncrkL_eq, hc, ← ncrk_span, hspan]
  have hcr : commRank (mk A) ≤ s := by
    obtain ⟨x, hx⟩ := PrUb.exists_point (mk A) (Or.inl inferInstance)
    have hmem : evalAt (mk A) x ∈ Submodule.span K (Set.range (coeffMats (mk A))) :=
      (mem_span_coeffMats (mk A) _).mpr ⟨x, rfl⟩
    rw [hc, hspan] at hmem
    rw [← hx]
    exact hrk _ hmem
  have ha := alpha_nonneg K m'
  rw [← hncrk]
  rcases Nat.eq_zero_or_pos (commRank (mk A)) with h0 | hpos
  · have hp := ncrk_popcount_of ncrk_popcount_inf K _ p q (mk A)
    rw [h0] at hp
    have h00 : ncrkL (mk A) = 0 := by
      unfold ncrkL
      omega
    rw [h00, Nat.cast_zero]
    exact mul_nonneg ha (Nat.cast_nonneg s)
  · have h1 := le_alpha (mk A) (m := m') hdim hpos
    rw [div_le_iff₀ (by exact_mod_cast hpos)] at h1
    calc (ncrkL (mk A) : ℝ) ≤ alphaF K m' * commRank (mk A) := h1
      _ ≤ alphaF K m' * s := mul_le_mul_of_nonneg_left (by exact_mod_cast hcr) ha

/-- A linear map killing a nonzero member of `L` lowers the dimension. -/
theorem finrank_map_lt {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W]
    [Module K W] (T : V →ₗ[K] W) (L : Submodule K V) {x : V} (hx : x ∈ L) (hx0 : x ≠ 0) (hTx : T x = 0) :
    finrank K (L.map T) + 1 ≤ finrank K L := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (T.domRestrict L)
  rw [LinearMap.range_domRestrict] at h1
  have h2 : 0 < finrank K (LinearMap.ker (T.domRestrict L)) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    have hmem : (⟨x, hx⟩ : L) ∈ LinearMap.ker (T.domRestrict L) := by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      exact hTx
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx0 (congrArg Subtype.val hmem)
  omega

/-- **The recursion step**: over an infinite field, if every space of dimension `≤ m − 1` with ranks `≤ s` has
`ncrk ≤ a s`, then a space of dimension `≤ m` with ranks `≤ r` has a compression of size `≤ r + a r / 2`. -/
theorem step_hasComp [Infinite K] {a : ℝ} (ha : 0 ≤ a) {m : ℕ}
    (hyp : ∀ {p q : ℕ} (L' : Submodule K (Matrix (Fin p) (Fin q) K)) (s : ℕ), finrank K L' + 1 ≤ m →
      (∀ B ∈ L', B.rank ≤ s) → (ncrkOver K (L' : Set (Matrix (Fin p) (Fin q) K)) : ℝ) ≤ a * s)
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (L : Submodule K (Matrix α β K))
    (r : ℕ) (hdim : finrank K L ≤ m) (hrk : ∀ B ∈ L, B.rank ≤ r) :
    ∃ k : ℕ, Popcount.HasComp (L : Set (Matrix α β K)) k ∧ (k : ℝ) ≤ r + a * r / 2 := by
  have hne : ((fun B : Matrix α β K => B.rank) '' (L : Set _)).Nonempty := ⟨_, 0, L.zero_mem, rfl⟩
  have hbd : BddAbove ((fun B : Matrix α β K => B.rank) '' (L : Set _)) :=
    ⟨Fintype.card α, by rintro _ ⟨B, -, rfl⟩; exact rank_le_card_height B⟩
  obtain ⟨A, hA, hAρ⟩ := Nat.sSup_mem hne hbd
  have hmax : ∀ B ∈ L, B.rank ≤ A.rank := by
    intro B hB
    have h := le_csSup hbd ⟨B, hB, rfl⟩
    rw [← hAρ] at h
    exact h
  have hAr : A.rank ≤ r := hrk A hA
  obtain ⟨ρ, c', P, Q, Pl, Qr, hρ, hPl, hQr, hPAQ⟩ := Popcount.normal_form A
  have hρr : ρ ≤ r := by omega
  let Φ : Matrix α β K →ₗ[K] Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K :=
    { toFun := fun M => P * M * Q
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a M => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let L₂ := L.map Φ
  have hA₂ : Matrix.fromBlocks 1 0 0 0 ∈ L₂ := Submodule.mem_map.mpr ⟨A, hA, hPAQ⟩
  have hrank₂ : ∀ M ∈ L₂, M.rank ≤ ρ := by
    intro M' hM'
    obtain ⟨M, hM, rfl⟩ := Submodule.mem_map.mp hM'
    have h1 : (P * M * Q).rank ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    have h2 := hmax M hM
    show (P * M * Q).rank ≤ ρ
    omega
  have H := lem_higher_id_2 K ρ c' c' L₂ hA₂ hrank₂
  have H1 : sSup ((fun X : Matrix (Fin ρ) (Fin c') K => X.rank) ''
        ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))) +
      sSup ((fun X : Matrix (Fin c') (Fin ρ) K => X.rank) ''
        ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) ≤ ρ := H.1
  have H2 : ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _)) ≤
      ρ + min (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _)))
        (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) := H.2
  set sQ := sSup ((fun X : Matrix (Fin ρ) (Fin c') K => X.rank) ''
    ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))) with hsQ
  set sR := sSup ((fun X : Matrix (Fin c') (Fin ρ) K => X.rank) ''
    ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) with hsR
  set nQ := ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))
    with hnQ
  set nR := ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))
    with hnR
  let TQ : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K →ₗ[K] Matrix (Fin ρ) (Fin c') K :=
    { toFun := fun B => B.toBlocks₁₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let TR : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K →ₗ[K] Matrix (Fin c') (Fin ρ) K :=
    { toFun := fun B => B.toBlocks₂₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hbQ : BddAbove ((fun X : Matrix (Fin ρ) (Fin c') K => X.rank) ''
      ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _))) :=
    ⟨ρ, by rintro _ ⟨X, -, rfl⟩; exact rank_le_height X⟩
  have hbR : BddAbove ((fun X : Matrix (Fin c') (Fin ρ) K => X.rank) ''
      ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₂₁) '' (L₂ : Set _))) :=
    ⟨ρ, by rintro _ ⟨X, -, rfl⟩; exact rank_le_width X⟩
  have hQrk : ∀ X ∈ L₂.map TQ, X.rank ≤ sQ := fun X hX => le_csSup hbQ ⟨X, hX, rfl⟩
  have hRrk : ∀ X ∈ L₂.map TR, X.rank ≤ sR := fun X hX => le_csSup hbR ⟨X, hX, rfl⟩
  have hmin : min (nQ : ℝ) (nR : ℝ) ≤ a * ρ / 2 := by
    rcases Nat.eq_zero_or_pos ρ with h0 | hρpos
    · have h1 : nQ ≤ ρ := by
        have := Popcount.ncrk_le_of_hasComp _ (Popcount.hasComp_rows
          ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K => B.toBlocks₁₂) '' (L₂ : Set _)))
        rwa [Fintype.card_fin] at this
      have h2 : (nQ : ℝ) ≤ 0 := by exact_mod_cast h1.trans h0.le
      rw [h0, Nat.cast_zero, mul_zero, zero_div]
      exact (min_le_left _ _).trans h2
    · have hne0 : (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K) ≠ 0 := by
        intro h
        have := congrFun (congrFun h (Sum.inl ⟨0, hρpos⟩)) (Sum.inl ⟨0, hρpos⟩)
        rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, Matrix.zero_apply] at this
        exact one_ne_zero this
      have hL₂ : finrank K L₂ ≤ finrank K L := Submodule.finrank_map_le Φ L
      have hdQ : finrank K (L₂.map TQ) + 1 ≤ m :=
        ((finrank_map_lt TQ L₂ hA₂ hne0 (Matrix.toBlocks_fromBlocks₁₂ _ _ _ _)).trans hL₂).trans hdim
      have hdR : finrank K (L₂.map TR) + 1 ≤ m :=
        ((finrank_map_lt TR L₂ hA₂ hne0 (Matrix.toBlocks_fromBlocks₂₁ _ _ _ _)).trans hL₂).trans hdim
      have hQ : (nQ : ℝ) ≤ a * sQ := hyp (L₂.map TQ) sQ hdQ hQrk
      have hR : (nR : ℝ) ≤ a * sR := hyp (L₂.map TR) sR hdR hRrk
      have hs : (sQ : ℝ) + sR ≤ ρ := by exact_mod_cast H1
      have hmid : min (nQ : ℝ) (nR : ℝ) ≤ ((nQ : ℝ) + nR) / 2 := by
        rcases le_total (nQ : ℝ) nR with h | h
        · rw [min_eq_left h]
          linarith
        · rw [min_eq_right h]
          linarith
      have hs' := mul_le_mul_of_nonneg_left hs ha
      calc min (nQ : ℝ) (nR : ℝ) ≤ ((nQ : ℝ) + nR) / 2 := hmid
        _ ≤ (a * sQ + a * sR) / 2 := by linarith
        _ = a * (sQ + sR) / 2 := by ring
        _ ≤ a * ρ / 2 := by linarith
  have hfin : (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _)) : ℝ) ≤ r + a * r / 2 := by
    have h1 : (ncrkOver K ((fun B : Matrix (Fin ρ ⊕ Fin c') (Fin ρ ⊕ Fin c') K =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv B) '' (L₂ : Set _)) : ℝ) ≤ ρ + min (nQ : ℝ) (nR : ℝ) := by
      exact_mod_cast H2
    have hρr' : (ρ : ℝ) ≤ r := by exact_mod_cast hρr
    have h2 := mul_le_mul_of_nonneg_left hρr' ha
    linarith
  refine ⟨_, Popcount.HasComp.of_mul (P.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id)
    (Q.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
    (Pl.submatrix id (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm)
    (Qr.submatrix (finSumFinEquiv : Fin ρ ⊕ Fin c' ≃ Fin (ρ + c')).symm id) ?_ ?_ ?_
    (Popcount.hasComp_ncrk _), hfin⟩
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hPl]
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hQr]
  · intro M hM
    refine ⟨P * M * Q, Submodule.mem_map.mpr ⟨M, hM, rfl⟩, ?_⟩
    show Matrix.reindex finSumFinEquiv finSumFinEquiv (P * M * Q) = _
    rw [Matrix.reindex_apply, Popcount.submatrix_mul_mul]

end Inf

/-! ### The recursion -/

/-- **[Tom26c, Lemma 3.1(2)] as a recursion**: `α_K(m) ≤ 1 + α_K(m − 1)/2` for algebraically closed `K`, `m ≥ 2`. -/
theorem alpha_step (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (hm : 2 ≤ m) :
    alphaF K m ≤ 1 + alphaF K (m - 1) / 2 := by
  have ha := alpha_nonneg K (m - 1)
  refine Real.sSup_le ?_ (by linarith)
  rintro x ⟨n, c, b, M, hn, hpos, rfl⟩
  have hdim : finrank K (Submodule.span K (Set.range (coeffMats M))) ≤ m :=
    (finrank_range_le_card (R := K) (coeffMats M)).trans (by rw [Fintype.card_fin]; exact hn)
  obtain ⟨k, hk, hkr⟩ := step_hasComp ha (m := m) (fun L' s h1 h2 => ncrk_le_alpha L' (by omega) h2)
    (Submodule.span K (Set.range (coeffMats M))) (commRank M) hdim (fun B hB => rank_le_commRank M hB)
  have h1 := Popcount.ncrk_le_of_hasComp _ hk
  have h2 : ncrkL M = ncrkOver K ((Submodule.span K (Set.range (coeffMats M)) : Submodule K _) :
      Set (Matrix (Fin c) (Fin b) K)) := by
    rw [ncrkL_eq, ncrk_span]
  have hpos' : (0 : ℝ) < commRank M := by exact_mod_cast hpos
  rw [div_le_iff₀ hpos']
  have h3 : (ncrkL M : ℝ) ≤ k := by
    rw [h2]
    exact_mod_cast h1
  calc (ncrkL M : ℝ) ≤ k := h3
    _ ≤ commRank M + alphaF K (m - 1) * commRank M / 2 := hkr
    _ = (1 + alphaF K (m - 1) / 2) * commRank M := by ring

/-- **Theorem 1.4, upper bound for `m ≥ 5`**, from Theorem 1.4(1): `α_F(m) ≤ 2 − 743/(3564 · 2^{m−5})`. -/
theorem alpha_upper_of (h5 : stmt_thm_alpha5) (F : Type) [Field F] (m : ℕ) (hm : 5 ≤ m) :
    alphaF F m ≤ 2 - 743 / (3564 * 2 ^ (m - 5)) :=
  (alpha_base_change F m).trans (LP.alpha_rec (alphaF (AlgebraicClosure F)) (Cons.alpha5_ub h5 _)
    (fun m' hm' => alpha_step (AlgebraicClosure F) m' (by omega)) m hm)

end KDV.Rec
