import KDV.SpecR9

/-!
# The four covers at `r = 9`, entrywise

For `Z` in the frame shape (after the change of basis of `B₂`), each branch adds `cR i` times one row `sR`
(`R1` or `R2`) to the rows `i` and `cC j` times one column `sC` (`col4` or `col5`) to the columns `j`; the entry
`(i, j)` of the result is `tr Z sR cR sC cC i j`. The transformed matrix vanishes outside the covered rows `R*` and
the covered columns `C*`, and `|R*| + |C*| = 13`:

* `(6, 7)`: rows `B₂ j` minus `a` times `R1`; uncovered rows `B₂ 0, B₃, R2`, rest of `R`; columns `S₁, col5`,
  rest of `Q`;
* `(8, 5)`: columns `B₂ j` minus `b j` times `col4`, rows `B₃ s` minus `c s` times `R2`; uncovered rows
  `B₃`, rest of `R`; columns `S₁, B₂ 1, B₂ 2, col5`, rest of `Q`;
* `(7, 6)`: columns `B₂ j` minus `b₀` times `col4`; uncovered rows `B₃, R2`, rest of `R`; columns `S₁, B₂ 0, col5`,
  rest of `Q`;
* `(5, 8)`: rows `B₂ j` minus `a j` times `R1`, columns `S₁ k` plus `c k` times `col5`; uncovered rows
  `B₂ 1, B₂ 2, B₃, R2`, rest of `R`; columns `S₁`, rest of `Q`.
-/

namespace KDV
namespace R9Comp

open R9

variable {K : Type} [Field K]

/-- The entry `(i, j)` after adding `cR i` times row `sR` to row `i` and `cC j` times column `sC` to column `j`. -/
def tr {m n : Type} (Z : Matrix m n K) (sR : m) (cR : m → K) (sC : n) (cC : n → K) (i : m) (j : n) : K :=
  Z i j + Z i sC * cC j + cR i * (Z sR j + Z sR sC * cC j)

/-! ### The cover `(6, 7)` -/

/-- Rows covered by `(6, 7)`: `S₁`, `B₂ 1`, `B₂ 2` and `R1`. -/
def R67 (c₂ : ℕ) : Finset (RB ⊕ RR c₂) :=
  Finset.disjSum (Finset.disjSum Finset.univ (Finset.disjSum (Finset.univ.erase 0) ∅))
    (Finset.disjSum Finset.univ (Finset.disjSum ∅ ∅))

/-- Columns covered by `(6, 7)`: `B₂`, `B₃` and `col4`. -/
def C67 (b₂ : ℕ) : Finset (RB ⊕ QC b₂) :=
  Finset.disjSum (Finset.disjSum ∅ (Finset.disjSum Finset.univ Finset.univ))
    (Finset.disjSum Finset.univ (Finset.disjSum ∅ ∅))

/-- Rows `B₂ j` minus `a` times row `R1` (only `B₂ 0` is left uncovered). -/
def c67 {c₂ : ℕ} (a : K) : RB ⊕ RR c₂ → K :=
  Sum.elim (Sum.elim 0 (Sum.elim (fun _ => -a) 0)) 0

theorem card67 (c₂ b₂ : ℕ) : (R67 c₂).card + (C67 b₂).card = 13 := by
  simp [R67, C67]

theorem core67 {d : R9Data K} {c₂ b₂ : ℕ} {t x y : K} (a : K) (Z : Matrix (RB ⊕ RR c₂) (RB ⊕ QC b₂) K)
    (hs : IsR9Shape d t x y Z)
    (hA : ∀ k : S3, Z (Sum.inl (Sum.inr (Sum.inl 0))) (Sum.inl (Sum.inl k)) =
      a * Z (Sum.inr (Sum.inl 0)) (Sum.inl (Sum.inl k)))
    (hv : Z (Sum.inl (Sum.inr (Sum.inl 0))) (Sum.inr (Sum.inr (Sum.inl 0))) = 0) :
    ∀ i ∉ R67 c₂, ∀ j ∉ C67 b₂, tr Z (Sum.inr (Sum.inl 0)) (c67 a) (Sum.inr (Sum.inl 0)) 0 i j = 0 := by
  obtain ⟨h1, -, -, -, -, h6, h7, -, h9, -, h11, -, h13⟩ := hs
  intro i hi j hj
  rcases i with ((s | a' | s) | u | u | k)
  all_goals try obtain rfl := Fin.fin_one_eq_zero u
  · simp [R67] at hi
  · obtain rfl : a' = 0 := by simpa [R67] using hi
    rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u')
    · simp only [tr, c67, Sum.elim_inl, Sum.elim_inr, hA, Pi.zero_apply]
      ring
    · simp [C67] at hj
    · simp [C67] at hj
    · simp [C67] at hj
    · simp [tr, c67, hv, h13]
    · simp [tr, c67, h7, h13]
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u') <;>
      simp [C67, tr, c67, h1, h6, h7] at hj ⊢
  · simp [R67] at hi
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u') <;>
      simp [C67, tr, c67, h9, h13] at hj ⊢
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u') <;>
      simp [C67, tr, c67, h11, h13] at hj ⊢

/-! ### The cover `(8, 5)` -/

/-- Rows covered by `(8, 5)`: `S₁`, `B₂`, `R1` and `R2`. -/
def R85 (c₂ : ℕ) : Finset (RB ⊕ RR c₂) :=
  Finset.disjSum (Finset.disjSum Finset.univ (Finset.disjSum Finset.univ ∅))
    (Finset.disjSum Finset.univ (Finset.disjSum Finset.univ ∅))

/-- Columns covered by `(8, 5)`: `B₂ 0`, `B₃` and `col4`. -/
def C85 (b₂ : ℕ) : Finset (RB ⊕ QC b₂) :=
  Finset.disjSum (Finset.disjSum ∅ (Finset.disjSum {0} Finset.univ)) (Finset.disjSum Finset.univ (Finset.disjSum ∅ ∅))

/-- Rows `B₃ s` minus `c s` times row `R2`. -/
def c85r {c₂ : ℕ} (c : S3 → K) : RB ⊕ RR c₂ → K :=
  Sum.elim (Sum.elim 0 (Sum.elim 0 fun s => -c s)) 0

/-- Columns `B₂ j` minus `b j` times column `col4` (only `B₂ 1`, `B₂ 2` are left uncovered). -/
def c85c {b₂ : ℕ} (b : Fin 3 → K) : RB ⊕ QC b₂ → K :=
  Sum.elim (Sum.elim 0 (Sum.elim (fun j => -b j) 0)) 0

theorem card85 (c₂ b₂ : ℕ) : (R85 c₂).card + (C85 b₂).card = 13 := by
  simp [R85, C85]

theorem core85 {d : R9Data K} {c₂ b₂ : ℕ} {t x y : K} (b : Fin 3 → K) (c : S3 → K)
    (Z : Matrix (RB ⊕ RR c₂) (RB ⊕ QC b₂) K) (hs : IsR9Shape d t x y Z)
    (hB : ∀ (s : S3) (j : Fin 3), j ≠ 0 → Z (Sum.inl (Sum.inr (Sum.inr s))) (Sum.inl (Sum.inr (Sum.inl j))) =
      Z (Sum.inl (Sum.inr (Sum.inr s))) (Sum.inr (Sum.inl 0)) * b j +
        c s * Z (Sum.inr (Sum.inr (Sum.inl 0))) (Sum.inl (Sum.inr (Sum.inl j)))) :
    ∀ i ∉ R85 c₂, ∀ j ∉ C85 b₂,
      tr Z (Sum.inr (Sum.inr (Sum.inl 0))) (c85r c) (Sum.inr (Sum.inl 0)) (c85c b) i j = 0 := by
  obtain ⟨h1, -, -, -, -, h6, h7, -, h9, -, h11, h12, h13⟩ := hs
  intro i hi j hj
  rcases i with ((s | a' | s) | u | u | k)
  all_goals try obtain rfl := Fin.fin_one_eq_zero u
  · simp [R85] at hi
  · simp [R85] at hi
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u')
    · simp [tr, c85r, c85c, h1, h9]
    · have hb : b' ≠ 0 := by simpa [C85] using hj
      simp only [tr, c85r, c85c, Sum.elim_inl, Sum.elim_inr, h13, hB s b' hb]
      ring
    · simp [C85] at hj
    · simp [C85] at hj
    · simp [tr, c85r, c85c, h6, h13]
    · simp [tr, c85r, c85c, h7, h13]
  · simp [R85] at hi
  · simp [R85] at hi
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u') <;>
      simp [C85, tr, c85r, c85c, h11, h12, h13] at hj ⊢

/-! ### The cover `(7, 6)` -/

/-- Rows covered by `(7, 6)`: `S₁`, `B₂` and `R1`. -/
def R76 (c₂ : ℕ) : Finset (RB ⊕ RR c₂) :=
  Finset.disjSum (Finset.disjSum Finset.univ (Finset.disjSum Finset.univ ∅))
    (Finset.disjSum Finset.univ (Finset.disjSum ∅ ∅))

/-- Columns covered by `(7, 6)`: `B₂ 1`, `B₂ 2`, `B₃` and `col4`. -/
def C76 (b₂ : ℕ) : Finset (RB ⊕ QC b₂) :=
  Finset.disjSum (Finset.disjSum ∅ (Finset.disjSum (Finset.univ.erase 0) Finset.univ))
    (Finset.disjSum Finset.univ (Finset.disjSum ∅ ∅))

/-- Columns `B₂ j` minus `b₀` times column `col4` (only `B₂ 0` is left uncovered). -/
def c76 {b₂ : ℕ} (b₀ : K) : RB ⊕ QC b₂ → K :=
  Sum.elim (Sum.elim 0 (Sum.elim (fun _ => -b₀) 0)) 0

theorem card76 (c₂ b₂ : ℕ) : (R76 c₂).card + (C76 b₂).card = 13 := by
  simp [R76, C76]

theorem core76 {d : R9Data K} {c₂ b₂ : ℕ} {t x y : K} (b₀ : K) (Z : Matrix (RB ⊕ RR c₂) (RB ⊕ QC b₂) K)
    (hs : IsR9Shape d t x y Z) (hr : Z (Sum.inr (Sum.inr (Sum.inl 0))) (Sum.inl (Sum.inr (Sum.inl 0))) = 0)
    (hB : ∀ s : S3, Z (Sum.inl (Sum.inr (Sum.inr s))) (Sum.inl (Sum.inr (Sum.inl 0))) =
      Z (Sum.inl (Sum.inr (Sum.inr s))) (Sum.inr (Sum.inl 0)) * b₀) :
    ∀ i ∉ R76 c₂, ∀ j ∉ C76 b₂, tr Z (Sum.inr (Sum.inl 0)) 0 (Sum.inr (Sum.inl 0)) (c76 b₀) i j = 0 := by
  obtain ⟨h1, -, -, -, -, h6, h7, -, h9, -, h11, h12, h13⟩ := hs
  intro i hi j hj
  rcases i with ((s | a' | s) | u | u | k)
  all_goals try obtain rfl := Fin.fin_one_eq_zero u
  · simp [R76] at hi
  · simp [R76] at hi
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u')
    · simp [tr, c76, h1]
    · obtain rfl : b' = 0 := by simpa [C76] using hj
      simp only [tr, c76, Sum.elim_inl, Sum.elim_inr, hB, Pi.zero_apply]
      ring
    · simp [C76] at hj
    · simp [C76] at hj
    · simp [tr, c76, h6]
    · simp [tr, c76, h7]
  · simp [R76] at hi
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u')
    · simp [tr, c76, h9]
    · obtain rfl : b' = 0 := by simpa [C76] using hj
      simp [tr, c76, hr, h13]
    · simp [C76] at hj
    · simp [C76] at hj
    · simp [tr, c76, h13]
    · simp [tr, c76, h13]
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u') <;>
      simp [C76, tr, c76, h11, h12, h13] at hj ⊢

/-! ### The cover `(5, 8)` -/

/-- Rows covered by `(5, 8)`: `S₁`, `B₂ 0` and `R1`. -/
def R58 (c₂ : ℕ) : Finset (RB ⊕ RR c₂) :=
  Finset.disjSum (Finset.disjSum Finset.univ (Finset.disjSum {0} ∅)) (Finset.disjSum Finset.univ (Finset.disjSum ∅ ∅))

/-- Columns covered by `(5, 8)`: `B₂`, `B₃`, `col4` and `col5`. -/
def C58 (b₂ : ℕ) : Finset (RB ⊕ QC b₂) :=
  Finset.disjSum (Finset.disjSum ∅ (Finset.disjSum Finset.univ Finset.univ))
    (Finset.disjSum Finset.univ (Finset.disjSum Finset.univ ∅))

/-- Rows `B₂ j` minus `a j` times row `R1` (only `B₂ 1`, `B₂ 2` are left uncovered). -/
def c58r {c₂ : ℕ} (a : Fin 3 → K) : RB ⊕ RR c₂ → K :=
  Sum.elim (Sum.elim 0 (Sum.elim (fun j => -a j) 0)) 0

/-- Columns `S₁ k` plus `c k` times column `col5`. -/
def c58c {b₂ : ℕ} (c : S3 → K) : RB ⊕ QC b₂ → K :=
  Sum.elim (Sum.elim c 0) 0

theorem card58 (c₂ b₂ : ℕ) : (R58 c₂).card + (C58 b₂).card = 13 := by
  simp [R58, C58]

theorem core58 {d : R9Data K} {c₂ b₂ : ℕ} {t x y : K} (a : Fin 3 → K) (c : S3 → K)
    (Z : Matrix (RB ⊕ RR c₂) (RB ⊕ QC b₂) K) (hs : IsR9Shape d t x y Z)
    (hA : ∀ (j : Fin 3) (k : S3), j ≠ 0 → Z (Sum.inl (Sum.inr (Sum.inl j))) (Sum.inl (Sum.inl k)) =
      a j * Z (Sum.inr (Sum.inl 0)) (Sum.inl (Sum.inl k)) -
        Z (Sum.inl (Sum.inr (Sum.inl j))) (Sum.inr (Sum.inr (Sum.inl 0))) * c k) :
    ∀ i ∉ R58 c₂, ∀ j ∉ C58 b₂,
      tr Z (Sum.inr (Sum.inl 0)) (c58r a) (Sum.inr (Sum.inr (Sum.inl 0))) (c58c c) i j = 0 := by
  obtain ⟨h1, -, -, -, -, h6, h7, -, h9, -, h11, -, h13⟩ := hs
  intro i hi j hj
  rcases i with ((s | a' | s) | u | u | k)
  all_goals try obtain rfl := Fin.fin_one_eq_zero u
  · simp [R58] at hi
  · have ha : a' ≠ 0 := by simpa [R58] using hi
    rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u')
    · simp only [tr, c58r, c58c, Sum.elim_inl, Sum.elim_inr, h13, hA a' s' ha]
      ring
    · simp [C58] at hj
    · simp [C58] at hj
    · simp [C58] at hj
    · simp [C58] at hj
    · simp [tr, c58r, c58c, h7, h13]
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u') <;>
      simp [C58, tr, c58r, c58c, h1, h6, h7] at hj ⊢
  · simp [R58] at hi
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u') <;>
      simp [C58, tr, c58r, c58c, h9, h13] at hj ⊢
  · rcases j with ((s' | b' | s') | u' | u' | k') <;> (try obtain rfl := Fin.fin_one_eq_zero u') <;>
      simp [C58, tr, c58r, c58c, h11, h13] at hj ⊢

end R9Comp
end KDV
