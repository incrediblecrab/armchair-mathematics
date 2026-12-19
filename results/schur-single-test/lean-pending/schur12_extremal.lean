/-
Pending (December 19, 2026): the single green test x + y + (k−2)z = t for S(3;2,2,k), final question of Ahmed, Boza and Revuelta, arXiv:2612.27463v1. Compiled on lean-sandbox.yml with standard axioms (k = 13: run 50529887697; 14: 50530312396; 15: 50530312367; 16: 50530312311; k = 12 extremal: 50530552230); planted defects fail. NOT YET a result: statement review, hand check and novelty pass under way. Colorings, proofs and Lean by Claude Opus 5.5.
-/
import Mathlib

/-!
# For k = 12 the single green test does not preserve the extremal colorings of S(3;2,2,12)

Source: T. Ahmed, L. Boza, M. P. Revuelta, arXiv:2612.27463 (December 16, 2026), final question: "For k ≥ 6 with
k mod 11 ∉ {6,7,8,9}, determine when the single equation x+y+(k-2)z=t in green gives the correct threshold.
For those k, does it also give exactly the extremal colorings?"  Their definitions: a coloring of [N] is *valid*
if red and blue are sum-free and green is k-sum-free (no sum of k green integers, not necessarily distinct, is
green); a test family *preserves the extremal colorings* if the colorings of [N_k] with red and blue sum-free that
pass all its tests are exactly the valid colorings of [N_k], where N_k = 9(k-1)+4-ε (ε = 1 iff 5 ∣ k-1), so
N_12 = 103.  A valid coloring always passes the single test (x + y + (k-2) z is a sum of k green terms), so
"exactly" fails iff some coloring passes the test without being valid.  We exhibit one: red and blue sum-free,
no green solution of x + y + 10 z = t, but 9·5 + 3·6 = 63 with 5, 6, 63 green.
Witness found with a SAT solver (CaDiCaL via python-sat) on GitHub Actions; formalization by Claude Opus 5.5.
(Computation on the same runs indicates that for k = 12 the single test does give the threshold S = 104;
that part is not formalized here.)
-/

/-- The paper's "preserves the extremal colorings", for the single test `x + y + (k-2) z = t` on `[N]`:
every partition of `[N]` with red and blue sum-free and no green solution of the test is valid, i.e. its green
class is `k`-sum-free (no sum of `k` green integers, repetitions allowed, is green). -/
def SingleTestPreservesExtremal (k N : ℕ) : Prop :=
  ∀ R B G : Finset ℕ, R ∪ B ∪ G = Finset.Icc 1 N → Disjoint R B → Disjoint R G → Disjoint B G →
    (∀ x ∈ R, ∀ y ∈ R, x + y ∉ R) → (∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) →
    (∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x + y + (k - 2) * z ∉ G) →
    ∀ f : Fin k → ℕ, (∀ i, f i ∈ G) → (∑ i, f i) ∉ G

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 103`. -/
def redMask : ℕ := 2942942718118985976246464303634
def blueMask : ℕ := 15377930614529055342839984824716
def greenMask : ℕ := 1961536271003629104860802157664

/-- The color class of a mask, as a subset of `range 104`. -/
def cls (m : ℕ) : Finset ℕ := (Finset.range 104).filter (fun n => m.testBit n)

/-- Boolean check: no `x, y` in the class with `x + y` in the class. -/
def sumFreeCheck (m : ℕ) : Bool :=
  (List.range 104).all fun x => !(m.testBit x) ||
    (List.range 104).all fun y => !(m.testBit y) || !(decide (x + y < 104) && m.testBit (x + y))

/-- Boolean check: no `x, y, z` in the class with `x + y + 10 z` in the class. -/
def greenCheck (m : ℕ) : Bool :=
  (List.range 104).all fun x => !(m.testBit x) ||
    (List.range 104).all fun y => !(m.testBit y) ||
      (List.range 104).all fun z => !(m.testBit z) ||
        !(decide (x + y + 10 * z < 104) && m.testBit (x + y + 10 * z))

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
    ∀ x ∈ cls m, ∀ y ∈ cls m, ∀ z ∈ cls m, x + y + 10 * z ∉ cls m := by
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

theorem partition_ok : cls redMask ∪ cls blueMask ∪ cls greenMask = Finset.Icc 1 103 := by decide +kernel
theorem disj_rb : Disjoint (cls redMask) (cls blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls redMask) (cls greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls blueMask) (cls greenMask) := by decide +kernel

/-- The twelve green summands: nine 5s and three 6s, total 63. -/
def summands : Fin 12 → ℕ := ![5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6]

theorem summands_green : ∀ i, summands i ∈ cls greenMask := by decide +kernel
theorem total_green : (∑ i, summands i) ∈ cls greenMask := by decide +kernel

/-- Main result: for `k = 12` the single green test does not preserve the extremal colorings of
`[N_12] = [103]`. -/
theorem single_test_not_preserving_extremal_12 : ¬ SingleTestPreservesExtremal 12 103 := by
  intro hP
  exact hP (cls redMask) (cls blueMask) (cls greenMask) partition_ok disj_rb disj_rg disj_bg
    (sumFree_of_check _ red_check) (sumFree_of_check _ blue_check)
    (fun x hx y hy z hz => by simpa using green_of_check _ green_check x hx y hy z hz)
    summands summands_green total_green

#print axioms single_test_not_preserving_extremal_12
