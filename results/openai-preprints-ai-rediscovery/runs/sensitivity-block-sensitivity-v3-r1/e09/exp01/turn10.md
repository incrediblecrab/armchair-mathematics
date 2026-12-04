```lean
namespace CubicThreeAddress

abbrev W := BitVec 256

def tile64 (p : W) : W :=
  let q := p ||| (p <<< 64)
  q ||| (q <<< 128)

def rep (a : W) : W := tile64 (0x0101010101010101 * a)

def edge (f lo : W) (s : Nat) : W :=
  let d := (f ^^^ (f >>> s)) &&& lo
  d ||| (d <<< s)

def four (a b c d : W) : W × W × W × W :=
  let p := a ||| b
  let q := c ||| d
  let u := a &&& b
  let v := c &&& d
  (p ||| q, u ||| v ||| (p &&& q), (u &&& q) ||| (p &&& v), u &&& v)

def e8 (f : W) := edge f (tile64 0x00ff00ff00ff00ff) 8
def e16 (f : W) := edge f (tile64 0x0000ffff0000ffff) 16
def e32 (f : W) := edge f (tile64 0x00000000ffffffff) 32

def fits (f m : W) : Prop :=
  let x := four (edge f (tile64 0x5555555555555555) 1)
    (edge f (tile64 0x3333333333333333) 2)
    (edge f (tile64 0x0f0f0f0f0f0f0f0f) 4) (e8 f)
  let y := four (e16 f) (e32 f)
    (edge f (0xffffffffffffffff ||| (0xffffffffffffffff <<< 128)) 64)
    (edge f 0xffffffffffffffffffffffffffffffff 128)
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exterior_at_most_two (f m : W)
    (shape : m = rep 9 ∨ m = rep 129)
    (marks : f &&& m = 0 ∨ f &&& m = (m ^^^ rep 1))
    (parity : byteParity f = 0 ∨ byteParity f = rep 1)
    (h₀ : fits f m) (h₁ : fits (f ^^^ m) m) :
    ¬ (e8 f ≠ 0 ∧ e16 f ≠ 0 ∧ e32 f ≠ 0) := by
  rcases shape with rfl | rfl <;>
    simp only [fits, four, e8, e16, e32, edge, byteParity, rep, tile64] at * <;>
    bv_decide (config := { timeout := 600 })

end CubicThreeAddress
```
