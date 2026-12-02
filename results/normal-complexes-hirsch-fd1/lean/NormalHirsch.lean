import NormalHirsch.Question93
import NormalHirsch.Audit

/-!
# Question 9.3 of Benedetti and Menara (arXiv:2611.08071v1)

Root module. `NormalHirsch/Question93.lean` states Question 9.3 as a `Prop` from the paper's
definitions and proves `NormalHirsch.not_question93`; `NormalHirsch/Audit.lean` fails the build if
that theorem depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.
-/
