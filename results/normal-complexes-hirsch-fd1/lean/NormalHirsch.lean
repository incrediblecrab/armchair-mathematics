import NormalHirsch.Question93
import NormalHirsch.Beyond105
import NormalHirsch.Dim3
import NormalHirsch.HighDim
import NormalHirsch.Dim4
import NormalHirsch.Dim5
import NormalHirsch.Dim6
import NormalHirsch.Audit

/-!
# Question 9.3 of Benedetti and Menara (arXiv:2611.08071v1)

Root module. `NormalHirsch/Question93.lean` states Question 9.3 as a `Prop` from the paper's
definitions and proves `NormalHirsch.not_question93` with a 2-dimensional complex;
`NormalHirsch/Dim3.lean` states it for 3-dimensional complexes (d = 4), the case the sentence after
the question discusses, and proves `NormalHirsch.not_question93_dim3` with a 3-dimensional complex
on 10 vertices. `NormalHirsch/HighDim.lean` states it for each fixed facet size d
(`NormalHirsch.Question93At`) and turns finite checks on a list of facets into a refutation, with a
flagness check that works in every dimension; `NormalHirsch/Dim4.lean`, `Dim5.lean` and `Dim6.lean`
apply it in dimensions 4, 5 and 6 (d = 5, 6, 7, on 13, 16 and 19 vertices).
`NormalHirsch/Beyond105.lean` proves `NormalHirsch.beyond105`: a pure normal complex (five copies of
the 2-dimensional witness in a chain, 27 vertices, fd = 1) whose dual graph has diameter larger than
1.05 n, the existence question on page 2 of the paper. `NormalHirsch/Audit.lean` fails the build if
any of these theorems depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice`
and `Quot.sound`.
-/
