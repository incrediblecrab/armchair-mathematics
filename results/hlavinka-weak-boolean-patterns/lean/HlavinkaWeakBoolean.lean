import HlavinkaWeakBoolean.Main
import HlavinkaWeakBoolean.Audit

/-!
# Lean disproof of Conjecture 5.5 of Hlavinka (arXiv:2611.12751v1) for k = 3

Root module. `HlavinkaWeakBoolean/Main.lean` states Conjecture 5.5 and proves it false for k = 3; `HlavinkaWeakBoolean/Audit.lean` fails the build if any of the main theorems depends on
`sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
