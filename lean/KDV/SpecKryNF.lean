import KDV.SpecNF23

/-!
# Lean statements: the Krylov-space chain of Lemma 2.2(2) for the pencil of every normal form, both stages

Let `F : NF22 L B₀ B₁ B₂` be a normal form of Lemma 2.2(1) (`KDV.NF.SpecNF`): in the coordinates `S`, `T` of `F`,
`S Q T = (Q₁₁ Q₁₂; Q₂₁ 0)` with rows `XI ε z₀ ⊕ YI ε ⊕ F^{p'}`, columns `F^q ⊕ XI ε z₀ ⊕ F^n`, and
`Q₁₂(t, x, y) = (t I + P*(x, y) | Q*_Q(x, y); (L̃(x, y) | 0) | 0)`, `P* = x P₁ + y P₂`, `Q*_Q = x QQ₁ + y QQ₂`
(`s* = |XI ε z₀|`, `r₁* = |YI ε|`). Its terminal stacked pencil is `M*(x, y) = (L̃(x, y) | 0) = x LpadX + y LpadY` (the
right-singular blocks `L_{ε_i}` and `z₀*` zero columns). Over `K(x, y)` (`Krylov.GF K`, with the generic pencil
`x M₁ + y M₂` written `Krylov.gen M₁ M₂`):

* `krylovSpNF F`: the Krylov space `𝒦_F = Σ_{j ≥ 0} im(P*(x, y)^j Q*_Q(x, y)) ⊆ K(x, y)^{s*}` in the coordinates of
  `F`.

**`𝒦_F` and the paper's `𝒦`.** The paper's Krylov space is `𝒦 = Σ_{j ≥ 0} im(P_Q(x, y)^j Q_Q(x, y)) ⊆ K(x, y)^{r_Q}`,
in coordinates in which `Q(B₀) = diag(I_{r_Q}, 0)` and `Q = (t I + P_Q, Q_Q; R_Q, 0)`. For every normal form `F`:
* `crk(Q₁₂) = s*` gives `(L̃ | 0)(P*)^j Q*_Q ≡ 0` for all `j`, so `𝒦_F ⊆ ker M*`;
* the normal form forces `r_Q = q + s*` and `ker Q(B₀) = F^n`, and row operations normalize `Q(B₀)` to `diag(I, 0)` on
  the columns `F^q ⊕ XI ε z₀`;
* in these coordinates `Q_Q = (Q*_Q; 0)`, and `P_Q` acts as `P*` on vectors `(v; 0)` with `(L̃ | 0) v = 0`, so
  `P_Q^j Q_Q = ((P*)^j Q*_Q; 0)` and `𝒦 = 𝒦_F ⊕ 0`;
* changing the normalization changes `𝒦` only by a conjugation of `K(x, y)^{r_Q}` (`R_Q P_Q^j Q_Q ≡ 0` and
  `im Q_Q ⊆ 𝒦`), so `dim 𝒦 = dim 𝒦_F`.

* `stmt_lem22_krylov_nf` (**Lemma 2.2(2)**, the chain `dim ker(M*) ≥ dim 𝒦 ≥ r_{Q_Q}`, for the terminal pencil of every
  normal form): `dim ker M* = s* − r₁*`, `dim ker M* ≥ dim 𝒦_F` and `dim 𝒦_F ≥ r_{Q_Q}`, all over `K(x, y)`.

**The second stage.** Lemma 2.3 applies Lemma 2.2(1)–(2) to `Q' = R_{2,bot}ᵀ`. A normal form `G : NF23` of Lemma 2.3
(`KDV.NF.SpecNF23`) has the terminal block `R_{2b,bot,2}ᵀ = Q12NF G.ε G.z0 G.n G.P₁ G.P₂ G.QQ₁ G.QQ₂` with
`crk = s_R' = |XI G.ε G.z0|` (`G.crk22`) and `crk(Q'*_Q) = r_{R_R}'` (`G.crkQQ`); its terminal pencil is
`M'* = x LpadX + y LpadY` for `G.ε`, `G.z0`, and `𝒦_G` (`krylovSpNF23 G`) is built from `G.P₁`, `G.P₂`, `G.QQ₁`,
`G.QQ₂` as `𝒦_F` is from `F`. The identification of `𝒦_G` with the paper's `𝒦′` is the same as above.

* `stmt_lem23_krylov_nf` (**Lemma 2.2(2) for the second stage**): for every normal form `G` of Lemma 2.3,
  `dim ker M'* = s_R' − r_{1R}'`, `dim ker M'* ≥ dim 𝒦_G` and `dim 𝒦_G ≥ r_{R_R}'`, over `K(x, y)`.

Each normal form carries what is needed (`crk(Q₁₂) = s*` and `crk(Q*_Q) = r_{Q_Q}`, resp. their second-stage
versions); the field is only assumed infinite.
-/

namespace KDV
namespace NF

open Matrix Module

variable {K : Type} [Field K] {r c b : ℕ} {L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K)}
  {B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}

/-- The Krylov space `𝒦_F = Σ_{j ≥ 0} im(P*(x, y)^j Q*_Q(x, y)) ⊆ K(x, y)^{s*}` of a normal form `F`. -/
noncomputable def krylovSpNF (F : NF22 L B₀ B₁ B₂) : Submodule (Krylov.GF K) (SyzGen.XI F.ε F.z0 → Krylov.GF K) :=
  Submodule.span (Krylov.GF K) (⋃ j : ℕ, Set.range
    ((Krylov.gen F.P₁ F.P₂ ^ j * Krylov.gen F.QQ₁ F.QQ₂).mulVecLin))

/-- The Krylov space `𝒦_G = Σ_{j ≥ 0} im(P'*(x, y)^j Q'*_Q(x, y)) ⊆ K(x, y)^{s_R'}` of a normal form `G` of
Lemma 2.3. -/
noncomputable def krylovSpNF23 {F : NF22 L B₀ B₁ B₂} {kt c'' : ℕ} {eW : Fin c ≃ Fin kt ⊕ Fin c''}
    {W : Matrix (Fin c) (Fin c) K} {B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K}
    (G : NF23 L F eW W B₀' B₁' B₂') : Submodule (Krylov.GF K) (SyzGen.XI G.ε G.z0 → Krylov.GF K) :=
  Submodule.span (Krylov.GF K) (⋃ j : ℕ, Set.range
    ((Krylov.gen G.P₁ G.P₂ ^ j * Krylov.gen G.QQ₁ G.QQ₂).mulVecLin))

/-- **Lemma 2.2(2)** for the terminal pencil `M* = x LpadX + y LpadY` of every normal form `F` of Lemma 2.2(1):
over `K(x, y)`, `dim ker M* = s* − r₁*`, `dim ker M* ≥ dim 𝒦_F` and `dim 𝒦_F ≥ r_{Q_Q}`. -/
def stmt_lem22_krylov_nf : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (F : NF22 L B₀ B₁ B₂),
    -- `dim ker M* = s* − r₁*`
    finrank (Krylov.GF K) (LinearMap.ker (Krylov.gen (Krylov.LpadX (K := K) F.ε F.z0)
        (Krylov.LpadY (K := K) F.ε F.z0)).mulVecLin) + Fintype.card (SyzGen.YI F.ε) =
      Fintype.card (SyzGen.XI F.ε F.z0) ∧
    -- `dim ker M* ≥ dim 𝒦_F`
    finrank (Krylov.GF K) (krylovSpNF F) ≤
      finrank (Krylov.GF K) (LinearMap.ker (Krylov.gen (Krylov.LpadX (K := K) F.ε F.z0)
        (Krylov.LpadY (K := K) F.ε F.z0)).mulVecLin) ∧
    -- `dim 𝒦_F ≥ r_{Q_Q}`
    rQQ L B₀ ≤ finrank (Krylov.GF K) (krylovSpNF F)

/-- **Lemma 2.2(2) for the second stage**, for the terminal pencil `M'* = x LpadX + y LpadY` of every normal form `G`
of Lemma 2.3: over `K(x, y)`, `dim ker M'* = s_R' − r_{1R}'`, `dim ker M'* ≥ dim 𝒦_G` and `dim 𝒦_G ≥ r_{R_R}'`. -/
def stmt_lem23_krylov_nf : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (r c b : ℕ) (L : Submodule K (Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K))
    (B₀ B₁ B₂ : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (F : NF22 L B₀ B₁ B₂) (kt c'' : ℕ)
    (eW : Fin c ≃ Fin kt ⊕ Fin c'') (W : Matrix (Fin c) (Fin c) K)
    (B₀' B₁' B₂' : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin b) K) (G : NF23 L F eW W B₀' B₁' B₂'),
    -- `dim ker M'* = s_R' − r_{1R}'`
    finrank (Krylov.GF K) (LinearMap.ker (Krylov.gen (Krylov.LpadX (K := K) G.ε G.z0)
        (Krylov.LpadY (K := K) G.ε G.z0)).mulVecLin) + Fintype.card (SyzGen.YI G.ε) =
      Fintype.card (SyzGen.XI G.ε G.z0) ∧
    -- `dim ker M'* ≥ dim 𝒦_G`
    finrank (Krylov.GF K) (krylovSpNF23 G) ≤
      finrank (Krylov.GF K) (LinearMap.ker (Krylov.gen (Krylov.LpadX (K := K) G.ε G.z0)
        (Krylov.LpadY (K := K) G.ε G.z0)).mulVecLin) ∧
    -- `dim 𝒦_G ≥ r_{R_R}'`
    rRRNF F eW W B₀' ≤ finrank (Krylov.GF K) (krylovSpNF23 G)

end NF
end KDV
