import BallGrowth.Question69
import BallGrowth.Audit

/-!
# Question 6.9 of Gournay (arXiv:2610.16834v1)

Root module. `BallGrowth/Question69.lean` states Question 6.9 (in its "in other words" form,
n ↦ ln |B_{2n}|) as a `Prop` and proves `BallGrowth.not_question69` with the free product
Z/3 * Z/5; `BallGrowth/Audit.lean` fails the build if that theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
