import LearnerMistakeMean.Main
import LearnerMistakeMean.Audit

/-!
# Daga and Ramu (arXiv:2611.28727v1), Section 11.1, problem (4), refuted at m = 24

Root module. `LearnerMistakeMean/Main.lean` states the problem as `LearnerMean.Problem4At` (Int_m,
Ldim by Fact 7, deterministic learners as functions of the history, the worst-case bound over every
target and duplicate-free stream, the mean over targets and permutations, and the natural learner of
page 21) and proves `LearnerMean.not_problem4At_24` and `LearnerMean.not_problem4`.
`LearnerMistakeMean/Audit.lean` fails the build if either depends on `sorryAx` or on an axiom other
than `propext`, `Classical.choice` and `Quot.sound`.
-/
