import TwistedRS.General
import TwistedRS.Q7

/-!
# Fang–Xu–Zhu, Conjecture 2 (arXiv:2403.11436) is false at k = 2

Headline theorems, all proved in the imported modules (definitions in `TwistedRS/Defs.lean`):

* `TRSConj2.General.conjecture2_false_k2` (`TwistedRS/General.lean`): for every finite field `F` with `6 ≤ Fintype.card F` (so q ≥ 7) and every `θ ≠ 0`, there is a word `u : F → F` with `IsDeepHole 2 θ u ∧ ¬ IsStandard 2 θ u`. The word is `x ^ 2` with its values at `0` and `-θ⁻¹` swapped (`TRSConj2.General.w`); it is a deep hole (`w_deepHole`) and not standard (`w_not_standard`).
* `conjecture2_false'` (`TwistedRS/General.lean`): `¬ Conjecture2`, from the theorem above at `ZMod 7`, `θ = 1`.
* `conjecture2_false` (`TwistedRS/Q7.lean`): `¬ Conjecture2` again, from the explicit word `(0, 0, 6, 3, 1, 3, 1)` at `ZMod 7`, `k = 2`, `θ = 1` (`TRSConj2.Q7.u_deepHole`, `TRSConj2.Q7.u_not_standard`), checked by kernel evaluation.

`TwistedRS/Audit.lean` fails the build if any of these depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
