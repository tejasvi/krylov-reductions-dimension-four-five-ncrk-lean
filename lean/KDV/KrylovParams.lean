import KDV.Stage
import KDV.Params

/-!
# The parameters of the two-stage Krylov reduction

`stmt_krylov_params` from `[Tom26c, Theorem 1.4(1)]` (`H_dim2`), `[Tom26c, Theorem 1.4(3)]` (`H_span3`) and the
Kronecker canonical form of `2`-dimensional pencils (`H_KCF`): each Krylov stage is `stage_of`, and the assembly of
the inequalities is `Params.krylov_params_of_stage`.
-/

namespace KDV

/-- **The Krylov parameters** (Lemmas 2.2 and 2.3 with Lemma 2.1 and `[Tom26c, Theorem 1.4(1)–(3)]`). -/
theorem krylov_params_of (h2 : H_dim2) (h3 : H_span3) (hK : H_KCF) : stmt_krylov_params :=
  Params.krylov_params_of_stage (stage_of h2 hK) h2 h3

end KDV
