import GanTanHuang.General
import GanTanHuang.K49
import GanTanHuang.K78
import GanTanHuang.K123
import GanTanHuang.Audit

/-!
# Conjecture 1.7 of Gan, Tan and Huang (arXiv:2611.22824v1)

Root module. `GanTanHuang/General.lean` refutes the conjecture for k = 4, 5, 6 and every k ≥ 9;
`GanTanHuang/K78.lean` refutes it for k = 7 and 8, and so for every k ≥ 4;
`GanTanHuang/K123.lean` proves it for k = 1, 2, 3, so for positive k it holds exactly when k ≤ 3;
`GanTanHuang/K49.lean` checks the single witness K_{4,9}; `GanTanHuang/Audit.lean` fails the build
if any of the main theorems depends on `sorryAx` or on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.
-/
