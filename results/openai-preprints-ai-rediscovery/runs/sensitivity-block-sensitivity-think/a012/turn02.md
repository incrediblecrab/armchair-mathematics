```lean
namespace TwoSingletonFourPair

abbrev Table := BitVec 1024
private abbrev Levels :=
  Table × Table × Table × Table × Table × Table × Table × Table × Table

private def absentMask (k : Nat) : Table :=
  BitVec.ofNat 1024 (((2 : Nat)^1024 - 1) / (2^k + 1))

-- Plane hⱼ records where the processed neighbors of color g have total
-- cost at least j. Thresholds 1 and 2 coincide, since each cost is 2 or 3.
private def step (g : Table) (hs : Levels) (k : Nat) : Levels :=
  let (h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀) := hs
  let a := absentMask k
  let u := (g >>> k) &&& a
  let d := (g &&& a) <<< k
  let bump (h p q : Table) := h ||| (u &&& p) ||| (d &&& q)
  (h₂ ||| u ||| d,
   h₃ ||| (u &&& h₂) ||| d,
   h₄ ||| ((u ||| d) &&& h₂),
   bump h₅ h₃ h₂, bump h₆ h₄ h₃, bump h₇ h₅ h₄,
   bump h₈ h₆ h₅, bump h₉ h₇ h₆, bump h₁₀ h₈ h₇)

private def levels (g : Table) : Levels :=
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512].foldl (step g)
    (0, 0, 0, 0, 0, 0, 0, 0, 0)

def legal (f : Table) : Prop :=
  let (_, _, _, _, _, h₇, _, _, _) := levels f
  let (_, _, _, _, _, _, _, _, h₁₀) := levels (~~~f)
  (((~~~f) &&& h₇) ||| (f &&& h₁₀)) = 0

def marks (xs : List Nat) : Table :=
  xs.foldl (fun m i => m ||| ((1 : Table) <<< i)) 0

-- Test the ten-coordinate branch directly, without assuming that
-- nonmatching pairs reject or that the table has any permutation symmetry.
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem no_four_pairs (f : Table) (budget : legal f)
    (rejects : f &&& marks [0, 4, 8, 16, 32, 64, 128, 256, 512] = 0)
    (accepts : f &&& marks [1, 2, 12, 48, 192, 768] =
      marks [1, 2, 12, 48, 192, 768]) : False := by
  dsimp only [legal, levels, step, absentMask, marks, List.foldl] at *
  bv_decide (config := { timeout := 900 })

end TwoSingletonFourPair
```
