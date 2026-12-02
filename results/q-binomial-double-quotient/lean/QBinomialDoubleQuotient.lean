import QBinomialDoubleQuotient.Main
import QBinomialDoubleQuotient.Audit

/-!
# Problem 7.2 of Mirzavaziri and Yaqubi (arXiv:2610.19249v1), the "in particular" question

Root module. `QBinomialDoubleQuotient/Main.lean` states the question as `QBinomial72.Question72`
and proves `QBinomial72.not_question72` with the witness (N, k, a, b) = (30, 3, 7, 10);
`QBinomialDoubleQuotient/Audit.lean` fails the build if that theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
