import SchurSingleTest.Check

/-!
# k = 12: the single test does not preserve the extremal colorings

`N_12 = 9 · 11 + 4 - 0 = 103` (5 ∤ 11). The coloring of `[103]` below has red and blue sum-free and no green
solution of `x + y + 10 z = t`, so it passes the test, but it is not valid: 5, 6 and 63 = 9 · 5 + 3 · 6 are green,
so green is not 12-sum-free. A valid coloring always passes the single test, so "exactly the extremal colorings"
fails precisely when such a coloring exists. Witness found by a SAT solver (CaDiCaL, through python-sat) on GitHub
Actions; formalization by Claude Opus 5.5.
-/

namespace SchurSingleTest.E12

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 103`. -/
def redMask : ℕ := 2942942718118985976246464303634
def blueMask : ℕ := 15377930614529055342839984824716
def greenMask : ℕ := 1961536271003629104860802157664

theorem red_check : sumFreeCheck 103 redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck 103 blueMask = true := by decide +kernel
theorem green_check : greenCheck 103 (12 - 2) greenMask = true := by decide +kernel

theorem partition_ok : cls 103 redMask ∪ cls 103 blueMask ∪ cls 103 greenMask = Finset.Icc 1 103 := by
  decide +kernel
theorem disj_rb : Disjoint (cls 103 redMask) (cls 103 blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls 103 redMask) (cls 103 greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls 103 blueMask) (cls 103 greenMask) := by decide +kernel

/-- The twelve green summands: nine 5s and three 6s, total 63. -/
def summands : Fin 12 → ℕ := ![5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6]

theorem summands_green : ∀ i, summands i ∈ cls 103 greenMask := by decide +kernel
theorem total_green : (∑ i, summands i) ∈ cls 103 greenMask := by decide +kernel

end SchurSingleTest.E12

namespace SchurSingleTest

open E12 in
/-- For `k = 12` the single green test does not preserve the extremal colorings of `[N_12] = [103]`. -/
theorem single_test_not_preserving_extremal_12 : ¬ SingleTestPreservesExtremal 12 103 := by
  intro hP
  exact hP (cls 103 redMask) (cls 103 blueMask) (cls 103 greenMask) partition_ok disj_rb disj_rg disj_bg
    (sumFree_of_check _ _ red_check) (sumFree_of_check _ _ blue_check)
    (green_of_check _ _ _ green_check) summands summands_green total_green

end SchurSingleTest
