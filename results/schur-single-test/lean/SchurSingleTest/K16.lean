import SchurSingleTest.Check

/-!
# k = 16: a coloring of [139] that defeats the single test

`Sval 16 = 139` (16 ≡ 1 mod 5). The coloring below has red and blue sum-free and no green solution of
`x + y + 14 z = t`. Witness found by a SAT solver (CaDiCaL, through python-sat) on GitHub Actions; formalization
by Claude Opus 5.5.
-/

namespace SchurSingleTest.K16

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 139`. -/
def redMask : ℕ := 806666144540407368357583602233499753719890
def blueMask : ℕ := 539359214473066557720189982016945376072076
def greenMask : ℕ := 47771215894690020268208807790077464331808

theorem red_check : sumFreeCheck 139 redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck 139 blueMask = true := by decide +kernel
theorem green_check : greenCheck 139 (16 - 2) greenMask = true := by decide +kernel

theorem partition_ok : cls 139 redMask ∪ cls 139 blueMask ∪ cls 139 greenMask = Finset.Icc 1 139 := by
  decide +kernel
theorem disj_rb : Disjoint (cls 139 redMask) (cls 139 blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls 139 redMask) (cls 139 greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls 139 blueMask) (cls 139 greenMask) := by decide +kernel

/-- For `k = 16` the single green test `x + y + 14 z = t` is not sufficient on `[139] = [Sval 16]`. -/
theorem single_test_not_sufficient_16 : ¬ SingleTestSufficient 16 139 :=
  not_sufficient_of_checks 16 139 redMask blueMask greenMask partition_ok disj_rb disj_rg disj_bg
    red_check blue_check green_check

end SchurSingleTest.K16
