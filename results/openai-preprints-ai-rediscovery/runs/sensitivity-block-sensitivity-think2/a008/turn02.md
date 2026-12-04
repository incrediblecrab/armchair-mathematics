```lean
namespace TwoAnchorFourPairs

-- Bit x is set exactly when at least k masks have bit x set.
private def atLeast {w : ℕ} : List (BitVec w) → ℕ → BitVec w
  | _, 0 => ~~~(0 : BitVec w)
  | [], _ + 1 => 0
  | a :: as, k + 1 => atLeast as (k + 1) ||| (a &&& atLeast as k)

private def dirs : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]

-- Alternating runs of d ones and d zeros, starting with ones at the LSB.
private def low (d : ℕ) : BitVec 1024 :=
  BitVec.ofNat 1024 (((2 : ℕ)^1024 - 1) / (2^d + 1))

private def parents (t : BitVec 1024) (d : ℕ) : BitVec 1024 :=
  (t &&& low d) <<< d

private def neighbors (t : BitVec 1024) (d : ℕ) : BitVec 1024 :=
  parents t d ||| ((t >>> d) &&& low d)

-- A rejecting center can have three accepting neighbors only if none is
-- a deletion. An accepting center can have four rejecting neighbors only
-- if at most one is a deletion. These are exactly the doubled budgets 6,9.
def legal (t : BitVec 1024) : Prop :=
  let ns := dirs.map (neighbors t)
  let downTrue := dirs.map (parents t)
  let downFalse := dirs.map (parents (~~~t))
  ((~~~t) &&& (atLeast ns 4 ||| (atLeast ns 3 &&& atLeast downTrue 1))) = 0 ∧
    (t &&& ((~~~(atLeast ns 6)) |||
      ((~~~(atLeast ns 7)) &&& atLeast downFalse 2))) = 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem no_four_pair_extension (t : BitVec 1024) (h : legal t)
    (reject : [0, 4, 8, 16, 32, 64, 128, 256, 512].all
      (fun x => !(t.getLsbD x)) = true)
    (accept : [1, 2, 12, 48, 192, 768].all t.getLsbD = true) : False := by
  dsimp [legal, dirs, neighbors, parents, low, List.map, atLeast] at h
  simp only [List.all_cons, List.all_nil] at reject accept
  bv_decide (config := { timeout := 900 })

end TwoAnchorFourPairs
```
