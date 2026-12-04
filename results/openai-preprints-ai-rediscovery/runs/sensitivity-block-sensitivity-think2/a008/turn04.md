```lean
namespace TwoAnchorThreePairsTriple

private def atLeast {w : ℕ} : List (BitVec w) → ℕ → BitVec w
  | _, 0 => ~~~(0 : BitVec w)
  | [], _ + 1 => 0
  | a :: as, k + 1 => atLeast as (k + 1) ||| (a &&& atLeast as k)

private def dirs : List ℕ :=
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]

private def low (d : ℕ) : BitVec 2048 :=
  BitVec.ofNat 2048 (((2 : ℕ)^2048 - 1) / (2^d + 1))

private def parents (t : BitVec 2048) (d : ℕ) : BitVec 2048 :=
  (t &&& low d) <<< d

private def neighbors (t : BitVec 2048) (d : ℕ) : BitVec 2048 :=
  parents t d ||| ((t >>> d) &&& low d)

-- A rejecting center allows three crossings only if all are additions.
-- An accepting center allows four crossings only if at most one is a deletion.
-- In eleven dimensions, four rejecting neighbors leave seven accepting ones.
def legal (t : BitVec 2048) : Prop :=
  let ns := dirs.map (neighbors t)
  let downTrue := dirs.map (parents t)
  let downFalse := dirs.map (parents (~~~t))
  ((~~~t) &&& (atLeast ns 4 ||| (atLeast ns 3 &&& atLeast downTrue 1))) = 0 ∧
    (t &&& ((~~~(atLeast ns 7)) |||
      ((~~~(atLeast ns 8)) &&& atLeast downFalse 2))) = 0

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem no_three_pair_triple_extension (t : BitVec 2048) (h : legal t)
    (reject : [0, 4, 8, 16, 32, 64, 128, 256, 512, 1024,
      768, 1280, 1536].all (fun x => !(t.getLsbD x)) = true)
    (accept : [1, 2, 12, 48, 192, 1792].all t.getLsbD = true) : False := by
  dsimp [legal, dirs, neighbors, parents, low, List.map, atLeast] at h
  simp only [List.all_cons, List.all_nil] at reject accept
  bv_decide (config := { timeout := 1200 })

end TwoAnchorThreePairsTriple
```
