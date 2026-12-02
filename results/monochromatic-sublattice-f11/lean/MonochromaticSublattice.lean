import MonochromaticSublattice.Main
import MonochromaticSublattice.Audit

/-!
# Lean proof that f(11) >= 7, answering the second question of Question 9.3 of Bhattacharjee, Mandal and Bhattacharya (arXiv:2610.02833v1) in the negative

Root module. `MonochromaticSublattice/Main.lean` proves f(11) ≥ 7 and refutes the second question of Question 9.3; `MonochromaticSublattice/Audit.lean` fails the build if any of the main theorems depends on
`sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
