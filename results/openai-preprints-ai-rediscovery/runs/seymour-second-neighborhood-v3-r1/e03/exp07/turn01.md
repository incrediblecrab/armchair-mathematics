```lean
namespace FixedPaleyRows

open HallPaley (X)

def L : Finset X := Finset.univ \ HallPaley.H

def firstSources (w : X) : Finset X :=
  L.filter (fun i => HallPaley.r i w)

def forcedSecondSources (w : X) : Finset X :=
  L.filter (fun i => w ≠ i ∧ ¬ HallPaley.r i w ∧
    ∃ u ∈ L, HallPaley.r i u ∧ HallPaley.r u w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_counts :
    ∀ w : X, (firstSources w).card = 2 ∧
      (forcedSecondSources w).card = (if w ∈ L then 2 else 3) := by
  decide

theorem one_mem_L : (1 : X) ∈ L := by decide

end FixedPaleyRows
```
