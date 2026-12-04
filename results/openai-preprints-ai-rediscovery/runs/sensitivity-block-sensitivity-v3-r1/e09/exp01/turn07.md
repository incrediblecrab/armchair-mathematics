```lean
namespace CubicAddress64

abbrev Col := BitVec 64

def step (h mask : Col) (s : Nat) : Col :=
  h ^^^ ((h &&& mask) <<< s)

def table (p : Col) : Col :=
  let h := step p 0x5555555555555555 1
  let h := step h 0x3333333333333333 2
  let h := step h 0x0f0f0f0f0f0f0f0f 4
  let h := step h 0x00ff00ff00ff00ff 8
  let h := step h 0x0000ffff0000ffff 16
  step h 0x00000000ffffffff 32

def edge (h mask : Col) (s : Nat) : Col :=
  let d := (h ^^^ (h >>> s)) &&& mask
  d ||| (d <<< s)

def d0 (h : Col) := edge h 0x5555555555555555 1
def d1 (h : Col) := edge h 0x3333333333333333 2
def d2 (h : Col) := edge h 0x0f0f0f0f0f0f0f0f 4

def triple (a b c : Col) : Col × Col × Col :=
  (a ||| b ||| c, (a &&& b) ||| ((a ||| b) &&& c), a &&& b &&& c)

def counts (h : Col) : Col × Col × Col :=
  let x := triple (d0 h) (d1 h) (d2 h)
  let y := triple (edge h 0x00ff00ff00ff00ff 8)
    (edge h 0x0000ffff0000ffff 16) (edge h 0x00000000ffffffff 32)
  (x.1 ||| y.1, x.2.1 ||| y.2.1 ||| (x.1 &&& y.1),
   x.2.2 ||| y.2.2 ||| (x.2.1 &&& y.1) ||| (x.1 &&& y.2.1))

def nearOK (h c : Col) : Prop :=
  let s := counts h
  (s.1 &&& (~~~h) &&& c) = 0 ∧
  (s.2.1 &&& (~~~(h &&& c))) = 0 ∧ s.2.2 = 0

def threeActive (a b c : Col) : Prop :=
  (d0 a ||| d0 b ||| d0 c) ≠ 0 ∧
  (d1 a ||| d1 b ||| d1 c) ≠ 0 ∧
  (d2 a ||| d2 b ||| d2 c) ≠ 0

-- ANF masks retain coefficient indices of Hamming weight ≤2 and ≤1.
-- The zero-colored marked vertex spends one crossing on the pivot,
-- so its two other neighbors a and b cannot both be true.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem two_address (p q r : Col) :
    let a := table (p &&& 0x000101170117177f)
    let b := table (q &&& 0x000101170117177f)
    let c := a ^^^ b ^^^ table (r &&& 0x0000000100010117)
    a &&& b = 0 → nearOK a c → nearOK b c →
    (counts c).2.2 = 0 → ¬threeActive a b c := by
  dsimp only
  unfold nearOK threeActive counts triple d0 d1 d2 edge table step
  bv_decide (config := { timeout := 600 })

end CubicAddress64
```
