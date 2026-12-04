```lean
namespace TwoSingletonThreePairTriple

abbrev Table := BitVec 2048
private abbrev Levels :=
  Table × Table × Table × Table × Table × Table × Table × Table × Table

private def stages : List (Nat × Table) :=
  let split (m : Table) (k : Nat) := m ^^^ (m <<< k)
  let m₁₀ := (~~~(0 : Table)) >>> 1024
  let m₉ := split m₁₀ 512
  let m₈ := split m₉ 256
  let m₇ := split m₈ 128
  let m₆ := split m₇ 64
  let m₅ := split m₆ 32
  let m₄ := split m₅ 16
  let m₃ := split m₄ 8
  let m₂ := split m₃ 4
  let m₁ := split m₂ 2
  let m₀ := split m₁ 1
  [(1, m₀), (2, m₁), (4, m₂), (8, m₃), (16, m₄), (32, m₅),
   (64, m₆), (128, m₇), (256, m₈), (512, m₉), (1024, m₁₀)]

-- hⱼ marks inputs whose processed neighbors of color g have cost at least j.
-- Addition costs 2, deletion costs 3, so thresholds 1 and 2 coincide.
private def step (g : Table) (hs : Levels) (stage : Nat × Table) : Levels :=
  let (k, a) := stage
  let (h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀) := hs
  let u := (g >>> k) &&& a
  let d := (g &&& a) <<< k
  let bump (h p q : Table) := h ||| (u &&& p) ||| (d &&& q)
  (h₂ ||| u ||| d,
   h₃ ||| (u &&& h₂) ||| d,
   h₄ ||| ((u ||| d) &&& h₂),
   bump h₅ h₃ h₂, bump h₆ h₄ h₃, bump h₇ h₅ h₄,
   bump h₈ h₆ h₅, bump h₉ h₇ h₆, bump h₁₀ h₈ h₇)

private def levels (g : Table) : Levels :=
  stages.foldl (step g) (0, 0, 0, 0, 0, 0, 0, 0, 0)

def legal (f : Table) : Prop :=
  let (_, _, _, _, _, h₇, _, _, _) := levels f
  let (_, _, _, _, _, _, _, _, h₁₀) := levels (~~~f)
  (((~~~f) &&& h₇) ||| (f &&& h₁₀)) = 0

def marks (xs : List Nat) : Table :=
  xs.foldl (fun m i => m ||| ((1 : Table) <<< i)) 0

-- The final three rejecting pairs are exactly the two-element subsets
-- of the accepting triple 1792 = 256 + 512 + 1024. Mixed pairs are unpinned.
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem no_three_pairs_and_minimal_triple (f : Table) (budget : legal f)
    (rejects : f &&& marks
      [0, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 768, 1280, 1536] = 0)
    (accepts : f &&& marks [1, 2, 12, 48, 192, 1792] =
      marks [1, 2, 12, 48, 192, 1792]) : False := by
  dsimp only [legal, levels, stages, step, marks, List.foldl] at *
  bv_decide (config := { timeout := 1200 })

end TwoSingletonThreePairTriple
```
