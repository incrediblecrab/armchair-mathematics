import SchurSingleTest.Main
import SchurSingleTest.Extremal12
import SchurSingleTest.Audit

/-!
# The single green test for S(3;2,2,k) (arXiv:2612.27463v1, final question)

Root module. `SchurSingleTest/Defs.lean` states the paper's notions (`SingleTestSufficient`,
`SingleTestPreservesExtremal`) and the cited value `Sval` of S(3;2,2,k); `Check.lean` has the Boolean checks for
explicit colorings; `Uniform.lean` proves that the test fails for every k ≥ 21 (one construction, no per-k
computation); `K13.lean`–`K16.lean` are the kernel-checked colorings for k = 13–16; `Main.lean` combines them into
`single_test_not_sufficient_from_13`; `Extremal12.lean` proves that for k = 12 the test does not preserve the
extremal colorings; `Audit.lean` fails the build if any main theorem depends on `sorryAx` or on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`. The k = 10, 11, 12 sufficiency facts and the k = 10, 11
preservation facts are certified computation (`src/`), not Lean.
-/
