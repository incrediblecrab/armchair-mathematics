```lean
namespace BallFive

def allB (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allB p n && p n

def anyB (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => anyB p n || p n

def countB (p : ℕ → Bool) : ℕ → BitVec 5
  | 0 => 0
  | n+1 => countB p n + (bif p n then 1 else 0)

def orientedB (e : ℕ → ℕ → Bool) (n : ℕ) : Bool :=
  allB (fun i => !e i i && allB (fun j => !(e i j && e j i)) i) n

def twoB (e : ℕ → ℕ → Bool) (n a z : ℕ) : Bool :=
  !e a z && anyB (fun u => e a u && e u z) n

def feasible (m : ℕ) (e : ℕ → ℕ → Bool) : Bool :=
  let n := 5+m
  let d := fun i => countB (e i) n
  orientedB e n && allB (fun a =>
    let h := countB (twoB e n a) n
    (5 : BitVec 5).ule (d a) && h.ult (d a) &&
      allB (fun j => !e a (5+j) || (h+5).ult (d a+d (5+j))) m) 5

set_option maxHeartbeats 0 in
theorem no_four (e : ℕ → ℕ → Bool) : feasible 4 e = false := by
  simp only [feasible, orientedB, twoB, allB, anyB, countB, Nat.reduceAdd]
  bv_decide (config := { timeout := 240 })

end BallFive
```
