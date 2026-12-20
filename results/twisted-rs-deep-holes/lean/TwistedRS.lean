import TwistedRS.Main
import TwistedRS.Audit

/-!
# Fang–Xu–Zhu, Conjecture 2 on deep holes of twisted Reed–Solomon codes is false at k = 2

Root module. `TwistedRS/Defs.lean` states the conjecture of W. Fang, J. Xu and R. Zhu, arXiv:2403.11436, Section 5, for every finite field. `TwistedRS/General.lean` proves `TRSConj2.General.conjecture2_false_k2`: for every finite field with at least 6 (hence at least 7) elements and every θ ≠ 0, the full-length code TRS_2(F_q, θ) has a deep hole that is not standard. `TwistedRS/Q7.lean` gives an explicit word at q = 7. `TwistedRS/Main.lean` lists the headline theorems.

`TwistedRS/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
