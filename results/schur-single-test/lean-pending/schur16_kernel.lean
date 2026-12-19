/-
Pending (December 19, 2026): the single green test x + y + (k−2)z = t for S(3;2,2,k), final question of Ahmed, Boza and Revuelta, arXiv:2612.27463v1. Compiled on lean-sandbox.yml with standard axioms (k = 13: run 50529887697; 14: 50530312396; 15: 50530312367; 16: 50530312311; k = 12 extremal: 50530552230); planted defects fail. NOT YET a result: statement review, hand check and novelty pass under way. Colorings, proofs and Lean by Claude Opus 5.5.
-/
import Mathlib

/-!
# The single green test does not give the threshold of S(3;2,2,16)

Source: T. Ahmed, L. Boza, M. P. Revuelta, "Exact values and extremal colorings for the three-color
off-diagonal generalized Schur numbers S(3; 2, 2, k)", arXiv:2612.27463 (December 16, 2026).
They prove S(3;2,2,k) = 9k-5 for k ≡ 1 (mod 5), so S(3;2,2,16) = 139 (cited, not formalized here), and ask:
"For k ≥ 6 with k mod 11 ∉ {6,7,8,9}, determine when the single equation x+y+(k-2)z=t in green gives the
correct threshold." In their terms a test family is *sufficient* if every coloring of [S(3;2,2,k)] with red and
blue sum-free admits a green solution of one of its tests (variables need not be distinct).
We exhibit a coloring of [139] with red and blue sum-free and no green solution of x + y + 14 z = t,
so for k = 16 (16 mod 11 = 5) the single test is not sufficient.
Witness found with a SAT solver (CaDiCaL via python-sat) on GitHub Actions; formalization by Claude Opus 5.5.
-/

/-- The paper's notion: the single green test `x + y + (k-2) z = t` is sufficient on `[N] = {1,…,N}`:
every partition of `[N]` into red, blue, green with red and blue sum-free (`x + y = z`, entries not
necessarily distinct) has a green solution of `x + y + (k-2) z = t`. -/
def SingleTestSufficient (k N : ℕ) : Prop :=
  ∀ R B G : Finset ℕ, R ∪ B ∪ G = Finset.Icc 1 N → Disjoint R B → Disjoint R G → Disjoint B G →
    (∀ x ∈ R, ∀ y ∈ R, x + y ∉ R) → (∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) →
    ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, x + y + (k - 2) * z ∈ G

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 139`. -/
def redMask : ℕ := 806666144540407368357583602233499753719890
def blueMask : ℕ := 539359214473066557720189982016945376072076
def greenMask : ℕ := 47771215894690020268208807790077464331808

/-- The color class of a mask, as a subset of `range 140`. -/
def cls (m : ℕ) : Finset ℕ := (Finset.range 140).filter (fun n => m.testBit n)

/-- Boolean check: no `x, y` in the class with `x + y` in the class. -/
def sumFreeCheck (m : ℕ) : Bool :=
  (List.range 140).all fun x => !(m.testBit x) ||
    (List.range 140).all fun y => !(m.testBit y) || !(decide (x + y < 140) && m.testBit (x + y))

/-- Boolean check: no `x, y, z` in the class with `x + y + 14 z` in the class. -/
def greenCheck (m : ℕ) : Bool :=
  (List.range 140).all fun x => !(m.testBit x) ||
    (List.range 140).all fun y => !(m.testBit y) ||
      (List.range 140).all fun z => !(m.testBit z) ||
        !(decide (x + y + 14 * z < 140) && m.testBit (x + y + 14 * z))

theorem sumFree_of_check (m : ℕ) (h : sumFreeCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, x + y ∉ cls m := by
  intro x hx y hy hxy
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hxy
  simp only [sumFreeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · simp [hxy.1, hxy.2] at h2

theorem green_of_check (m : ℕ) (h : greenCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, ∀ z ∈ cls m, x + y + 14 * z ∉ cls m := by
  intro x hx y hy z hz hs
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hz hs
  simp only [greenCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · rcases h2 z hz.1 with h3 | h3
      · simp [hz.2] at h3
      · simp [hs.1, hs.2] at h3

theorem red_check : sumFreeCheck redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck blueMask = true := by decide +kernel
theorem green_check : greenCheck greenMask = true := by decide +kernel

theorem partition_ok : cls redMask ∪ cls blueMask ∪ cls greenMask = Finset.Icc 1 139 := by decide +kernel
theorem disj_rb : Disjoint (cls redMask) (cls blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls redMask) (cls greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls blueMask) (cls greenMask) := by decide +kernel

/-- Main result: for `k = 13` the single green test `x + y + 14 z = t` does not give the threshold
`S(3;2,2,16) = 139` (value from arXiv:2612.27463, Theorem 1.1). -/
theorem single_test_not_sufficient_16 : ¬ SingleTestSufficient 16 139 := by
  intro hS
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hS (cls redMask) (cls blueMask) (cls greenMask) partition_ok
    disj_rb disj_rg disj_bg (sumFree_of_check _ red_check) (sumFree_of_check _ blue_check)
  exact green_of_check _ green_check x hx y hy z hz (by simpa using hxyz)

#print axioms single_test_not_sufficient_16
