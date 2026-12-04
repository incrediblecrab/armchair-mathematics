```lean
namespace QuarticMarkedRow

abbrev Row := BitVec 16

def edge (f mask : Row) (s : Nat) : Row :=
  let d := (f ^^^ (f >>> s)) &&& mask
  d ||| (d <<< s)

-- Masks of addresses with at least 1, 2, 3, 4 crossing address edges.
def levels (f : Row) : Row × Row × Row × Row :=
  let a := edge f 0x5555 1
  let b := edge f 0x3333 2
  let c := edge f 0x0f0f 4
  let d := edge f 0x00ff 8
  let p := a ||| b
  let q := c ||| d
  let u := a &&& b
  let v := c &&& d
  (p ||| q, u ||| v ||| (p &&& q), (u &&& q) ||| (p &&& v), u &&& v)

-- m is the pivot edge mask, e the edge mask of one exterior coordinate.
-- The latter is identical on both pivot layers since m ignores that coordinate.
def fits (f m e : Row) : Prop :=
  let r := levels f
  let overTwo := r.2.2.1 ||| (r.2.1 &&& (m ||| e)) ||| (r.1 &&& m &&& e)
  let overFour := (r.2.2.2 &&& (m ||| e)) ||| (r.2.2.1 &&& m &&& e)
  ((~~~f) &&& overTwo) = 0 ∧ (f &&& overFour) = 0

-- With three address bits, pad by a dummy low bit: the single mark
-- becomes bits 0 and 1 of the row. For four address bits, normalize
-- the two marks to addresses 0 and 2^t-1 by a signed permutation.
-- The first conclusion freezes every marked column. The second says
-- every unmarked true column spends an address crossing on at least
-- one pivot layer, leaving exterior sensitivity at most three.
theorem frozen_marks_and_true_cap (f m e : Row)
    (shape : m = 0x0003 ∨ m = 0x0009 ∨ m = 0x0081 ∨ m = 0x8001)
    (h₀ : fits f m e) (h₁ : fits (f ^^^ m) m e) :
    (e &&& m) = 0 ∧
    (f &&& (~~~m) &&& (~~~((levels f).1 ||| (levels (f ^^^ m)).1))) = 0 := by
  rcases shape with rfl | rfl | rfl | rfl <;>
    unfold fits levels edge at * <;> bv_decide

end QuarticMarkedRow
```
