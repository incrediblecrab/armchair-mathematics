import LearnerMistakeMean.Main
import LearnerMistakeMean.Randomised
import LearnerMistakeMean.RandomisedRL
import LearnerMistakeMean.Audit

/-!
# Daga and Ramu (arXiv:2611.28727v1), Section 11.1, problem (4), refuted at m = 24

Root module. `LearnerMistakeMean/Main.lean` states the problem as `LearnerMean.Problem4At` (Int_m,
Ldim by Fact 7, deterministic learners as functions of the history, the worst-case bound over every
target and duplicate-free stream, the mean over targets and permutations, and the natural learner of
page 21) and proves `LearnerMean.not_problem4At_24` and `LearnerMean.not_problem4`.

Two randomised variants, posed here and not in the paper, in Section 9's |p − y| model:

- `LearnerMistakeMean/Randomised.lean`: the Ldim bound held only in expectation.
  `LearnerMean.Randomised.randLdimVariant_24` proves it at m = 24 with the natural learner that
  predicts 1/2 at exact ties (`rl_mean_eq`: same mean as the natural learner, for every m).
- `LearnerMistakeMean/RandomisedRL.lean`: a worst-case optimal randomised learner (worst case
  RL(Int_m)). `LearnerMean.Randomised.not_rlOptimalVariant_3` refutes it at m = 3.

`LearnerMistakeMean/Audit.lean` fails the build if any of these theorems depends on `sorryAx` or on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
