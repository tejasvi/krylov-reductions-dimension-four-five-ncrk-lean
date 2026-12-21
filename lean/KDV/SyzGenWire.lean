import KDV.Prop31GenL
import KDV.StageXGen
import KDV.ParamsExtGen
import KDV.StageE4B

/-!
# Wiring for Proposition 3.1 in general form

* `stage_explicit_gen`: `stmt_stage_explicit_gen` from `[Tom26c, Theorem 1.4(1)]` and the Kronecker canonical form
  (`stage_explicit_gen_of` with the bound `RQQBound`, `rqq_bound`).
* `krylov_params_ext_gen_of_decomp`: the extended Krylov parameters with E5 for general blocks, from the
  decomposition `P = D W₁ + A₁ R°` (`stmt_decomp_gen`), `[Tom26c, Theorem 1.4(1)]`, `[Tom26c, Theorem 1.4(3)]` and
  the Kronecker canonical form.
-/

namespace KDV
namespace SyzGen

/-- **The explicit Krylov stage** for general blocks. -/
theorem stage_explicit_gen (h2 : H_dim2) (hK : H_KCF) : stmt_stage_explicit_gen :=
  stage_explicit_gen_of h2 hK rqq_bound

/-- **The extended Krylov parameters** for general blocks, from the decomposition. -/
theorem krylov_params_ext_gen_of_decomp (hdec : stmt_decomp_gen) (h2 : H_dim2) (hK : H_KCF) (h3 : H_span3) :
    stmt_krylov_params_ext_gen :=
  ParamsExt.krylov_params_ext_gen_of (stage_explicit_gen h2 hK) (prop31_gen_of hdec h2) h2 h3

end SyzGen
end KDV
