import NormalHirsch.Question93
import NormalHirsch.Beyond105
import NormalHirsch.Audit

/-!
# Question 9.3 of Benedetti and Menara (arXiv:2611.08071v1)

Root module. `NormalHirsch/Question93.lean` states Question 9.3 as a `Prop` from the paper's
definitions and proves `NormalHirsch.not_question93`; `NormalHirsch/Audit.lean` fails the build if
that theorem depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`. `NormalHirsch/Beyond105.lean` proves `NormalHirsch.beyond105`: a pure normal
complex (five copies of the witness in a chain, 27 vertices, fd = 1) whose dual graph has diameter
larger than 1.05 n, the existence question on page 2 of the paper; the audit covers it too.
-/
