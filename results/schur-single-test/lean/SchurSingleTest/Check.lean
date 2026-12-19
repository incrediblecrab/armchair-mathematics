import SchurSingleTest.Defs

/-!
# Boolean checks for explicit colorings

An explicit coloring of `[N]` is given by three bit masks (bit `n` set iff `n` has that color). The Boolean
functions below test sum-freeness and the green test over `List.range (N + 1)`; the soundness lemmas transfer a
`true` answer to the `Finset` statements of `SchurSingleTest.Defs`. For a concrete coloring the Boolean facts are
closed by `decide +kernel`, which evaluates them in the kernel.
-/

namespace SchurSingleTest

/-- The color class of a mask, as a subset of `range (N + 1)`. -/
def cls (N m : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter (fun n => m.testBit n)

/-- Boolean check: no `x, y` in the class with `x + y` in the class. -/
def sumFreeCheck (N m : ℕ) : Bool :=
  (List.range (N + 1)).all fun x => !(m.testBit x) ||
    (List.range (N + 1)).all fun y => !(m.testBit y) ||
      !(decide (x + y < N + 1) && m.testBit (x + y))

/-- Boolean check: no `x, y, z` in the class with `x + y + c z` in the class. -/
def greenCheck (N c m : ℕ) : Bool :=
  (List.range (N + 1)).all fun x => !(m.testBit x) ||
    (List.range (N + 1)).all fun y => !(m.testBit y) ||
      (List.range (N + 1)).all fun z => !(m.testBit z) ||
        !(decide (x + y + c * z < N + 1) && m.testBit (x + y + c * z))

theorem sumFree_of_check (N m : ℕ) (h : sumFreeCheck N m = true) :
    ∀ x ∈ cls N m, ∀ y ∈ cls N m, x + y ∉ cls N m := by
  intro x hx y hy hxy
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hxy
  simp only [sumFreeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · simp [hxy.1, hxy.2] at h2

theorem green_of_check (N c m : ℕ) (h : greenCheck N c m = true) :
    ∀ x ∈ cls N m, ∀ y ∈ cls N m, ∀ z ∈ cls N m, x + y + c * z ∉ cls N m := by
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

/-- An explicit coloring of `[N]` whose masks pass the checks defeats the single test. -/
theorem not_sufficient_of_checks (k N r b g : ℕ)
    (hpart : cls N r ∪ cls N b ∪ cls N g = Finset.Icc 1 N)
    (hrb : Disjoint (cls N r) (cls N b)) (hrg : Disjoint (cls N r) (cls N g))
    (hbg : Disjoint (cls N b) (cls N g))
    (hr : sumFreeCheck N r = true) (hb : sumFreeCheck N b = true)
    (hg : greenCheck N (k - 2) g = true) : ¬ SingleTestSufficient k N := by
  intro hS
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hS (cls N r) (cls N b) (cls N g) hpart hrb hrg hbg
    (sumFree_of_check N r hr) (sumFree_of_check N b hb)
  exact green_of_check N (k - 2) g hg x hx y hy z hz hxyz

end SchurSingleTest
