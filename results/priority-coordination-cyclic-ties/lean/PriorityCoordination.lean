import PriorityCoordination.Statement
import PriorityCoordination.Hodge
import PriorityCoordination.Witness
import PriorityCoordination.Triangle
import PriorityCoordination.Audit

/-!
# Theorem 2 of arXiv:2610.05832v1 does not extend to cyclic tie orientations

Root module. `PriorityCoordination/Statement.lean` builds the priority game of Sections II-A to
II-C on the complete conflict graph `K_N` (levels, a tie orientation, the conflict position of
Eq. (5), the game graph, flow and gradient, and `ℰ_pot`, `ℰ_harm` and `ρ_pot` from Mathlib's
orthogonal projection onto `im δ`) and states our universal reading of the open question of
Section VIII as `UniversalCyclicExtension`.

`PriorityCoordination/Hodge.lean` proves the projection facts and the reduction of the norms to
integer sums. `PriorityCoordination/Witness.lean` refutes the bound at `N = 4`, `K = 3`
(`not_universalCyclicExtension`) and computes `ρ_pot = 8640811/11515176` there (`rhoPot_o4`).
`PriorityCoordination/Triangle.lean` refutes the equality case on the directed triangle at
`N = 3`, `K = 3` (`not_universalCyclicExtension_equality`).

`PriorityCoordination/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
