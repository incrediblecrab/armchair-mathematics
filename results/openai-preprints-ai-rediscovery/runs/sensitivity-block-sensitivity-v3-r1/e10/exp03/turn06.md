```lean
namespace WeightedSeven

abbrev Table := BitVec 128

def shifts : List ℕ := [1, 2, 4, 8, 16, 32, 64]

-- Ones at precisely the addresses whose bit for stride s is zero.
def low (s : ℕ) : Table := BitVec.ofNat 128 ((2^128 - 1) / (2^s + 1))

def up (h : Table) : List Table :=
  shifts.map fun s => (h >>> s) &&& low s

def down (h : Table) : List Table :=
  shifts.map fun s => (h <<< s) &&& (~~~(low s))

def threshold : ℕ → List Table → Table
  | 0, _ => ~~~0
  | _+1, [] => 0
  | k+1, h :: hs => (h &&& threshold k hs) ||| threshold (k+1) hs

-- Restrict to one triangle and two of the five pairs.  If a true row
-- has two false down-neighbors and one false up-neighbor, reversing the
-- latter crossing also supplies a false row with a true down-neighbor.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pinned_row_obstruction (f : Table)
    (base : [0,1,2,4,8,16,32,64].all (fun i => !(f.getLsbD i)) = true)
    (edges : [3,5,6,24,96].all f.getLsbD = true)
    (no_four_up : (~~~f) &&& threshold 4 (up f) = 0)
    (no_three_down : f &&& threshold 3 (down (~~~f)) = 0)
    (no_mixed : f &&& threshold 2 (down (~~~f)) &&& threshold 1 (up (~~~f)) = 0) :
    False := by
  simp only [up, down, shifts, List.map_cons, List.map_nil, threshold, low,
    List.all_cons, List.all_nil] at *
  bv_decide (config := { timeout := 180 })

end WeightedSeven
```
