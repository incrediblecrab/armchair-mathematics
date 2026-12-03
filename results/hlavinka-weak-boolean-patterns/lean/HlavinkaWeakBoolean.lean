import HlavinkaWeakBoolean.Main
import HlavinkaWeakBoolean.Family
import HlavinkaWeakBoolean.Audit

/-!
# Lean disproof of Conjecture 5.5 of Hlavinka (arXiv:2611.12751v1) for every k ≥ 3

Root module. `HlavinkaWeakBoolean/Main.lean` states Conjecture 5.5 and proves it false for k = 3 with an explicit witness; `HlavinkaWeakBoolean/Family.lean` proves that weak k-booleanness is not a pattern avoidance condition for any k ≥ 3; `HlavinkaWeakBoolean/Audit.lean` fails the build if any of the main theorems depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
