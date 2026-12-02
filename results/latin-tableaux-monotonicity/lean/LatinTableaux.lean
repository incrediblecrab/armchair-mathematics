import LatinTableaux.Main
import LatinTableaux.Audit

/-!
# Lean disproof of Conjecture 6.1 of Daugherty, Fahnestock, Huxtable, Larson, Al Munayes and Peacock (arXiv:2610.29291v1)

Root module. `LatinTableaux/Main.lean` states Conjecture 6.1 and proves it false; `LatinTableaux/Audit.lean` fails the build if any of the main theorems depends on
`sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
