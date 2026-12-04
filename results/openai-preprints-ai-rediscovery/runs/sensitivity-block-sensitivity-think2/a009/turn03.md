```lean
namespace OneSingletonTrace

structure Levels (w : ℕ) where
  one : BitVec w
  two : BitVec w
  three : BitVec w
  four : BitVec w
  five : BitVec w

/-- Bit `x` of level `j` records whether at least `j` of the directions
already scanned are sensitive additions (or deletions) at `x`. -/
def scan {w : ℕ} (f : BitVec w) (up : Bool) : ℕ → Levels w
  | 0 => ⟨0, 0, 0, 0, 0⟩
  | k + 1 =>
    let d := 2 ^ k
    let low := BitVec.ofNat w ((2 ^ w - 1) / (2 ^ d + 1))
    let v := if up then (f ^^^ (f >>> d)) &&& low
             else (f ^^^ (f <<< d)) &&& (~~~low)
    let a := scan f up k
    ⟨a.one ||| v,
     a.two ||| (a.one &&& v),
     a.three ||| (a.two &&& v),
     a.four ||| (a.three &&& v),
     a.five ||| (a.four &&& v)⟩

/-- Rejecting inputs have budget six and accepting inputs have budget nine,
with additions priced at two and deletions at three. -/
def legal (n : ℕ) (f : BitVec (2 ^ n)) : Prop :=
  let u := scan f true n
  let d := scan f false n
  let overSix := u.four ||| d.three ||| (u.two &&& d.one) ||| (u.one &&& d.two)
  let overNine := u.five ||| d.four ||| (u.four &&& d.one) |||
    (u.two &&& d.two) ||| (u.one &&& d.three)
  ((~~~f) &&& overSix) = 0 ∧ (f &&& overNine) = 0

def pins {w : ℕ} (f : BitVec w) (hot cold : List ℕ) : Prop :=
  hot.all (fun i => f.getLsbD i) = true ∧
    cold.all (fun i => !(f.getLsbD i)) = true

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem no_singleton_four_pair_extension (f : BitVec 512) (h : legal 9 f)
    (p : pins f [1, 6, 24, 96, 384]
      [0, 2, 4, 8, 16, 32, 64, 128, 256]) : False := by
  simp only [pins, List.all_cons, List.all_nil] at p
  dsimp only [legal, scan] at h
  bv_decide (config := { timeout := 480 })

theorem no_singleton_three_pair_triple_extension (f : BitVec 1024) (h : legal 10 f)
    (p : pins f [1, 6, 24, 96, 896]
      [0, 2, 4, 8, 16, 32, 64, 128, 256, 512, 384, 640, 768]) : False := by
  simp only [pins, List.all_cons, List.all_nil] at p
  dsimp only [legal, scan] at h
  bv_decide (config := { timeout := 480 })

end OneSingletonTrace
```
