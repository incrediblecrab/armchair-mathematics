import SchurSingleTest.Uniform
import SchurSingleTest.K13
import SchurSingleTest.K14
import SchurSingleTest.K15
import SchurSingleTest.K16

/-!
# The threshold half for k ≥ 13

For every `k ≥ 13` in the question's range (`k mod 11 ∉ {6,7,8,9}`) the single green test is not sufficient at
`Sval k`, the value of S(3;2,2,k) cited from arXiv:2612.27463v1, Theorem 1.1. The cases `k ≥ 21` come from the
uniform construction (`SchurSingleTest.Uniform`), `k = 13, …, 16` from the explicit colorings (`K13`–`K16`), and
`k = 17, …, 20` are exactly the residues 6, 7, 8, 9 mod 11, excluded by hypothesis.
-/

namespace SchurSingleTest

/-- **Answer to the threshold half of the question for k ≥ 13.** For every `k ≥ 13` with
`k mod 11 ∉ {6,7,8,9}`, the single green test `x + y + (k-2) z = t` is not sufficient on `[Sval k]`
(the value of `S(3;2,2,k)` cited from arXiv:2612.27463v1, Theorem 1.1). -/
theorem single_test_not_sufficient_from_13 (k : ℕ) (hk : 13 ≤ k)
    (h11 : k % 11 ≠ 6 ∧ k % 11 ≠ 7 ∧ k % 11 ≠ 8 ∧ k % 11 ≠ 9) : ¬ SingleTestSufficient k (Sval k) := by
  by_cases h21 : 21 ≤ k
  · exact Uniform.single_test_fails_at_threshold k h21
  have hk20 : k ≤ 20 := by omega
  interval_cases k
  · have e : Sval 13 = 113 := by decide
    rw [e]; exact K13.single_test_not_sufficient_13
  · have e : Sval 14 = 122 := by decide
    rw [e]; exact K14.single_test_not_sufficient_14
  · have e : Sval 15 = 131 := by decide
    rw [e]; exact K15.single_test_not_sufficient_15
  · have e : Sval 16 = 139 := by decide
    rw [e]; exact K16.single_test_not_sufficient_16
  all_goals omega

end SchurSingleTest
