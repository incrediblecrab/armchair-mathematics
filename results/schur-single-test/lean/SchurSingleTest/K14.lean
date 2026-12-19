import SchurSingleTest.Check

/-!
# k = 14: a coloring of [122] that defeats the single test

`Sval 14 = 122` (14 ≢ 1 mod 5). The coloring below has red and blue sum-free and no green solution of
`x + y + 12 z = t`. Witness found by a SAT solver (CaDiCaL, through python-sat) on GitHub Actions; formalization
by Claude Opus 5.5.
-/

namespace SchurSingleTest.K14

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 122`. -/
def redMask : ℕ := 8352157331047512007515170274217071396
def blueMask : ℕ := 690784695647943076126412706507204690
def greenMask : ℕ := 1590881939583871899588873501518480520

theorem red_check : sumFreeCheck 122 redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck 122 blueMask = true := by decide +kernel
theorem green_check : greenCheck 122 (14 - 2) greenMask = true := by decide +kernel

theorem partition_ok : cls 122 redMask ∪ cls 122 blueMask ∪ cls 122 greenMask = Finset.Icc 1 122 := by
  decide +kernel
theorem disj_rb : Disjoint (cls 122 redMask) (cls 122 blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls 122 redMask) (cls 122 greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls 122 blueMask) (cls 122 greenMask) := by decide +kernel

/-- For `k = 14` the single green test `x + y + 12 z = t` is not sufficient on `[122] = [Sval 14]`. -/
theorem single_test_not_sufficient_14 : ¬ SingleTestSufficient 14 122 :=
  not_sufficient_of_checks 14 122 redMask blueMask greenMask partition_ok disj_rb disj_rg disj_bg
    red_check blue_check green_check

end SchurSingleTest.K14
