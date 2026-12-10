import SubflagHirsch.Core
import SubflagHirsch.Question94
import SubflagHirsch.Checks

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The answer to Question 9.4 (first
alternative) is `SubflagHirsch.question94` in `SubflagHirsch/Question94.lean`; the graph lemma
behind it is `SubflagHirsch.core` in `SubflagHirsch/Core.lean`; the tightness example and the
checks of the definitions are in `SubflagHirsch/Checks.lean`.
-/

section AxiomAudit

open Lean Elab Command in
/-- Fails unless `id` depends only on `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload id
  let axs ← liftCoreM <| collectAxioms n
  for a in axs do
    unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
      throwError "{n} depends on {a}, which is not one of propext, Classical.choice, Quot.sound"
  logInfo m!"{n} depends on: {axs.toList}"

end AxiomAudit

#assert_standard_axioms SubflagHirsch.extract
#assert_standard_axioms SubflagHirsch.P_all
#assert_standard_axioms SubflagHirsch.Q_all
#assert_standard_axioms SubflagHirsch.core
#assert_standard_axioms SubflagHirsch.lv_of_conn
#assert_standard_axioms SubflagHirsch.facet_iff
#assert_standard_axioms SubflagHirsch.conn_of_normal
#assert_standard_axioms SubflagHirsch.fw_walk
#assert_standard_axioms SubflagHirsch.hirsch_walk
#assert_standard_axioms SubflagHirsch.hirsch_diam_add
#assert_standard_axioms SubflagHirsch.question94
#assert_standard_axioms SubflagHirsch.Δ₀_not_subflag
#assert_standard_axioms SubflagHirsch.ΔT_complex
#assert_standard_axioms SubflagHirsch.ΔT_pure
#assert_standard_axioms SubflagHirsch.ΔT_vertices
#assert_standard_axioms SubflagHirsch.ΔT_subflag
#assert_standard_axioms SubflagHirsch.ΔT_not_flag
#assert_standard_axioms SubflagHirsch.ΔT_not_isFlag
#assert_standard_axioms SubflagHirsch.ΔT_normal
#assert_standard_axioms SubflagHirsch.ΔT_diam
#assert_standard_axioms SubflagHirsch.bound_sharp
#assert_standard_axioms SubflagHirsch.question94_iff
#assert_standard_axioms SubflagHirsch.dualGraph_adj
