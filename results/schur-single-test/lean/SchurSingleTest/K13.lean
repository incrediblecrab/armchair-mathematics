import SchurSingleTest.Check

/-!
# k = 13: a coloring of [113] that defeats the single test

`Sval 13 = 113` (13 ≢ 1 mod 5). The coloring below has red and blue sum-free and no green solution of
`x + y + 11 z = t`. Witness found by a SAT solver (CaDiCaL, through python-sat) on GitHub Actions; formalization
by Claude Opus 5.5.
-/

namespace SchurSingleTest.K13

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 113`. -/
def redMask : ℕ := 11389554081146225893377331882496396
def blueMask : ℕ := 5400391223550315176618682241853522
def greenMask : ℕ := 3979242129442769444125971192530464

theorem red_check : sumFreeCheck 113 redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck 113 blueMask = true := by decide +kernel
theorem green_check : greenCheck 113 (13 - 2) greenMask = true := by decide +kernel

theorem partition_ok : cls 113 redMask ∪ cls 113 blueMask ∪ cls 113 greenMask = Finset.Icc 1 113 := by
  decide +kernel
theorem disj_rb : Disjoint (cls 113 redMask) (cls 113 blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls 113 redMask) (cls 113 greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls 113 blueMask) (cls 113 greenMask) := by decide +kernel

/-- For `k = 13` the single green test `x + y + 11 z = t` is not sufficient on `[113] = [Sval 13]`. -/
theorem single_test_not_sufficient_13 : ¬ SingleTestSufficient 13 113 :=
  not_sufficient_of_checks 13 113 redMask blueMask greenMask partition_ok disj_rb disj_rg disj_bg
    red_check blue_check green_check

end SchurSingleTest.K13
