import SchurSingleTest.Check

/-!
# k = 15: a coloring of [131] that defeats the single test

`Sval 15 = 131` (15 ≢ 1 mod 5). The coloring below has red and blue sum-free and no green solution of
`x + y + 13 z = t`. Witness found by a SAT solver (CaDiCaL, through python-sat) on GitHub Actions; formalization
by Claude Opus 5.5.
-/

namespace SchurSingleTest.K15

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 131`. -/
def redMask : ℕ := 3510018842145249051695107838820672153682
def blueMask : ℕ := 526717982883854041384265183130682528140
def greenMask : ℕ := 1407781045705912322334620696956936701472

theorem red_check : sumFreeCheck 131 redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck 131 blueMask = true := by decide +kernel
theorem green_check : greenCheck 131 (15 - 2) greenMask = true := by decide +kernel

theorem partition_ok : cls 131 redMask ∪ cls 131 blueMask ∪ cls 131 greenMask = Finset.Icc 1 131 := by
  decide +kernel
theorem disj_rb : Disjoint (cls 131 redMask) (cls 131 blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls 131 redMask) (cls 131 greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls 131 blueMask) (cls 131 greenMask) := by decide +kernel

/-- For `k = 15` the single green test `x + y + 13 z = t` is not sufficient on `[131] = [Sval 15]`. -/
theorem single_test_not_sufficient_15 : ¬ SingleTestSufficient 15 131 :=
  not_sufficient_of_checks 15 131 redMask blueMask greenMask partition_ok disj_rb disj_rg disj_bg
    red_check blue_check green_check

end SchurSingleTest.K15
