```lean
namespace CubicThreeAddress

-- The low three index bits select an address; the high five select
-- an exterior assignment. Five exterior bits suffice after padding:
-- the cubic influence bound gives at most nine active bits in total,
-- of which the pivot and its three address bits account for four.
abbrev W := BitVec 256

def rep (a : Nat) : W :=
  BitVec.ofNat 256 (((2^256 - 1) / 255) * a)

def edge (f : W) (s : Nat) : W :=
  let lo := BitVec.ofNat 256 ((2^256 - 1) / (2^s + 1))
  let d := (f ^^^ (f >>> s)) &&& lo
  d ||| (d <<< s)

def four (a b c d : W) : W × W × W × W :=
  let p := a ||| b
  let q := c ||| d
  let u := a &&& b
  let v := c &&& d
  (p ||| q, u ||| v ||| (p &&& q), (u &&& q) ||| (p &&& v), u &&& v)

def fits (f m : W) : Prop :=
  let x := four (edge f 1) (edge f 2) (edge f 4) (edge f 8)
  let y := four (edge f 16) (edge f 32) (edge f 64) (edge f 128)
  let two := x.2.1 ||| y.2.1 ||| (x.1 &&& y.1)
  let three := x.2.2.1 ||| y.2.2.1 ||| (x.1 &&& y.2.1) ||| (x.2.1 &&& y.1)
  let fourOrMore := x.2.2.2 ||| y.2.2.2 ||| (x.1 &&& y.2.2.1) |||
    (x.2.1 &&& y.2.1) ||| (x.2.2.1 &&& y.1)
  ((~~~f) &&& (three ||| (m &&& two))) = 0 ∧
    (f &&& (fourOrMore ||| (m &&& three))) = 0

def byteParity (f : W) : W :=
  let a := f ^^^ (f >>> 1)
  let b := a ^^^ (a >>> 2)
  (b ^^^ (b >>> 4)) &&& rep 1

-- The third address difference of a cubic is constant. The two
-- marked columns are constant in the exterior bits; globally swapping
-- the pivot layers makes the first mark zero. The two possible mark
-- distances are 2 and 3, giving address pairs {0,3} and {0,7}.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exterior_at_most_two (f m : W)
    (shape : m = rep 9 ∨ m = rep 129)
    (marks : f &&& m = 0 ∨ f &&& m = (m ^^^ rep 1))
    (parity : byteParity f = 0 ∨ byteParity f = rep 1)
    (h₀ : fits f m) (h₁ : fits (f ^^^ m) m) :
    ¬ (edge f 8 ≠ 0 ∧ edge f 16 ≠ 0 ∧ edge f 32 ≠ 0) := by
  rcases shape with rfl | rfl <;>
    rcases marks with hm | hm <;>
    rcases parity with hp | hp <;>
    simp only [fits, four, edge, byteParity, rep] at * <;>
    bv_decide (config := { timeout := 300 })

end CubicThreeAddress
```
