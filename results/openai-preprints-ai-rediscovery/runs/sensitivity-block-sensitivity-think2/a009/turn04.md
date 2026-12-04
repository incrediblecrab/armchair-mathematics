```lean
namespace OneSingletonTrace

set_option maxHeartbeats 0
set_option maxRecDepth 65536

structure Levels (w : ℕ) where
  one : BitVec w
  two : BitVec w
  three : BitVec w
  four : BitVec w
  five : BitVec w

private def bump {w : ℕ} (a : Levels w) (v : BitVec w) : Levels w :=
  ⟨a.one ||| v,
   a.two ||| (a.one &&& v),
   a.three ||| (a.two &&& v),
   a.four ||| (a.three &&& v),
   a.five ||| (a.four &&& v)⟩

private def crossings {w : ℕ} (f : BitVec w) (up : Bool) (d : ℕ)
    (low : BitVec w) : BitVec w :=
  if up then (f ^^^ (f >>> d)) &&& low
  else (f ^^^ (f <<< d)) &&& (~~~low)

def scan {w : ℕ} (f : BitVec w) (up : Bool) : ℕ → Levels w
  | 0 => ⟨0, 0, 0, 0, 0⟩
  | k + 1 =>
    let d := 2 ^ k
    let low := BitVec.ofNat w ((2 ^ w - 1) / (2 ^ d + 1))
    bump (scan f up k) (crossings f up d low)

-- XOR with a shift by half a stripe splits each stripe into two.
-- This circuit needs no natural-number division in the SAT encoding.
private def scanFrom {w : ℕ} (f : BitVec w) (up : Bool) :
    ℕ → BitVec w → Levels w
  | 0, _ => ⟨0, 0, 0, 0, 0⟩
  | k + 1, prev =>
    let d := 2 ^ k
    let low := prev ^^^ (prev <<< d)
    bump (scanFrom f up k low) (crossings f up d low)

private theorem scan9 (f : BitVec 512) (up : Bool) :
    scan f up 9 = scanFrom f up 9 (~~~(0 : BitVec 512)) := rfl

private theorem scan10 (f : BitVec 1024) (up : Bool) :
    scan f up 10 = scanFrom f up 10 (~~~(0 : BitVec 1024)) := rfl

private def budget {w : ℕ} (f : BitVec w) (u d : Levels w) : Prop :=
  let overSix := u.four ||| d.three ||| (u.two &&& d.one) ||| (u.one &&& d.two)
  let overNine := u.five ||| d.four ||| (u.four &&& d.one) |||
    (u.two &&& d.two) ||| (u.one &&& d.three)
  ((~~~f) &&& overSix) = 0 ∧ (f &&& overNine) = 0

def legal (n : ℕ) (f : BitVec (2 ^ n)) : Prop :=
  budget f (scan f true n) (scan f false n)

def pins {w : ℕ} (f : BitVec w) (hot cold : List ℕ) : Prop :=
  hot.all (fun i => f.getLsbD i) = true ∧
    cold.all (fun i => !(f.getLsbD i)) = true

theorem no_singleton_four_pair_extension (f : BitVec 512) (h : legal 9 f)
    (p : pins f [1, 6, 24, 96, 384]
      [0, 2, 4, 8, 16, 32, 64, 128, 256]) : False := by
  change budget f (scan f true 9) (scan f false 9) at h
  rw [scan9 f true, scan9 f false] at h
  dsimp only [budget, scanFrom, bump, crossings] at h
  simp only [pins, List.all_cons, List.all_nil] at p
  bv_decide (config := { timeout := 600 })

theorem no_singleton_three_pair_triple_extension (f : BitVec 1024) (h : legal 10 f)
    (p : pins f [1, 6, 24, 96, 896]
      [0, 2, 4, 8, 16, 32, 64, 128, 256, 512, 384, 640, 768]) : False := by
  change budget f (scan f true 10) (scan f false 10) at h
  rw [scan10 f true, scan10 f false] at h
  dsimp only [budget, scanFrom, bump, crossings] at h
  simp only [pins, List.all_cons, List.all_nil] at p
  bv_decide (config := { timeout := 720 })

end OneSingletonTrace
```
