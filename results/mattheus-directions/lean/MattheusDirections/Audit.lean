import MattheusDirections.Main

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The bound `p + 2` is
`MattheusDirections.directions_ge_p_add_two` and the conjectured bound `p + 1` is
`MattheusDirections.mattheus_conjecture`, both in `MattheusDirections/Main.lean`.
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

#assert_standard_axioms MattheusDirections.plane_dvd
#assert_standard_axioms MattheusDirections.exists_moment
#assert_standard_axioms MattheusDirections.weak_form
#assert_standard_axioms MattheusDirections.koszul
#assert_standard_axioms MattheusDirections.det_form
#assert_standard_axioms MattheusDirections.interp
#assert_standard_axioms MattheusDirections.moment_deriv
#assert_standard_axioms MattheusDirections.radial
#assert_standard_axioms MattheusDirections.nonplanar_dot
#assert_standard_axioms MattheusDirections.exists_dirs
#assert_standard_axioms MattheusDirections.vanish
#assert_standard_axioms MattheusDirections.directions_ge_p_add_two
#assert_standard_axioms MattheusDirections.mattheus_conjecture
