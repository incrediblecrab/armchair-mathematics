```lean
def pbAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => pbAll p n && p n

def pbAny (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => pbAny p n || p n

def pbCount (p : ℕ → Bool) : ℕ → BitVec 5
  | 0 => 0
  | n + 1 => pbCount p n + (bif p n then 1 else 0)

def pbOriented (e : ℕ → ℕ → Bool) (n : ℕ) : Bool :=
  pbAll (fun i => !e i i && pbAll (fun j => !(e i j && e j i)) i) n

def pbInside (e : ℕ → ℕ → Bool) (n a z : ℕ) : Bool :=
  !e a z && pbAny (fun u => e a u && e u z) n

-- With h internal second neighbors and outdegree d, badness after compression
-- means h < d and, for each B-successor of internal degree t, h + 5 < d + t.
def pbFeasible (m : ℕ) (e : ℕ → ℕ → Bool) : Bool :=
  let n := 5 + m
  let deg := fun i => pbCount (e i) n
  pbOriented e n && pbAll (fun a =>
    let h := pbCount (pbInside e n a) n
    (5 : BitVec 5).ule (deg a) && h.ult (deg a) &&
      pbAll (fun j => !e a (5+j) || (h+5).ult (deg a + deg (5+j))) m) 5

set_option maxHeartbeats 0 in
theorem pb_no_three (e : ℕ → ℕ → Bool) : pbFeasible 3 e = false := by
  simp only [pbFeasible, pbOriented, pbInside, pbAll, pbAny, pbCount, Nat.reduceAdd]
  bv_decide
```
