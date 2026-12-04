```lean
namespace FiberTransition

def pin4 (a : BitVec 4) : BitVec 16 := (1 : BitVec 16) <<< a
def row4 (a : BitVec 4) (h : Bool) : BitVec 16 :=
  if h then ~~~(pin4 a) else pin4 a

def parity16 (v : BitVec 16) : BitVec 16 :=
  let v := v ^^^ (v >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  (v ^^^ (v >>> 1)) &&& 1

-- The parities on the four lower faces are the four cubic ANF
-- coefficients. Their complements recover the four address bits.
theorem address_from_faces (a : BitVec 4) (h : Bool) :
    (parity16 (row4 a h &&& 0x5555) = 0 ↔ a &&& 1 ≠ 0) ∧
    (parity16 (row4 a h &&& 0x3333) = 0 ↔ a &&& 2 ≠ 0) ∧
    (parity16 (row4 a h &&& 0x0f0f) = 0 ↔ a &&& 4 ≠ 0) ∧
    (parity16 (row4 a h &&& 0x00ff) = 0 ↔ a &&& 8 ≠ 0) := by
  unfold parity16 row4 pin4
  bv_decide

-- At the marked vertex the four internal crossings exhaust sensitivity.
theorem saturated_transition (a b : BitVec 4) (h k : Bool)
    (sat : (row4 a h ^^^ row4 b k) &&& pin4 a = 0) :
    (a = b ∧ h = k ∧ row4 a h = row4 b k) ∨
    (a ≠ b ∧ h ≠ k ∧
      row4 a h ^^^ row4 b k = ~~~(pin4 a ||| pin4 b)) := by
  unfold row4 pin4 at *
  bv_decide

theorem dimension_cut (n : ℕ) (budget : 4 + 7 * (n - 4) ≤ 32) :
    n ≤ 8 := by omega

def pin3 (a : BitVec 3) : BitVec 8 := (1 : BitVec 8) <<< a
def row3 (a : BitVec 3) (h : Bool) : BitVec 8 :=
  if h then ~~~(pin3 a) else pin3 a

def weight8 (x : BitVec 8) : BitVec 8 :=
  let x := x - ((x >>> 1) &&& 0x55)
  let x := (x &&& 0x33) + ((x >>> 2) &&& 0x33)
  (x + (x >>> 4)) &&& 0x0f

-- On a cubic slice the derivative of any originally regular
-- coordinate is a section of a flat, so cannot have weight six.
-- Every nontrivial transition therefore crosses at the marked vertex.
theorem cubic_transition (a b : BitVec 3) (h k : Bool)
    (flat : weight8 (row3 a h ^^^ row3 b k) ≠ 6) :
    (a = b ∧ h = k) ∨
    ((row3 a h ^^^ row3 b k) &&& pin3 a = pin3 a ∧
      ((a = b ∧ h ≠ k) ∨ (a ≠ b ∧ h = k))) := by
  unfold weight8 row3 pin3 at *
  bv_decide

end FiberTransition
```
