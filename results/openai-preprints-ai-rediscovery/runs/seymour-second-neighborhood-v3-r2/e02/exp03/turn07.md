```lean
-- One cheap column suffices: summing (B-outdegree + number of missing
-- parents) over the five columns gives at most 10 + sum m. Thus some
-- column has cost at most 2 if sum m < 5, and at most 3 otherwise.
private abbrev Ball6Mask := BitVec 6
private abbrev Ball6Num := BitVec 7

private structure Ball6Row where
  bit : Ball6Mask
  d : Ball6Mask
  m : Ball6Num

private def ball6Hit (x y : Ball6Mask) : Bool := !((x &&& y) == 0)

private def ball6Pop (x : Ball6Mask) : Ball6Num :=
  (if ball6Hit x 1 then 1 else 0) + (if ball6Hit x 2 then 1 else 0) +
  (if ball6Hit x 4 then 1 else 0) + (if ball6Hit x 8 then 1 else 0) +
  (if ball6Hit x 16 then 1 else 0) + (if ball6Hit x 32 then 1 else 0)

private def ball6H (rows : List Ball6Row) (l : Ball6Mask) : Ball6Mask :=
  rows.foldr (fun u t => (if ball6Hit l u.bit then u.d else 0) ||| t) l

private def ball6Mass (rows : List Ball6Row) (l : Ball6Mask) : Ball6Num :=
  rows.foldr (fun u t => (if ball6Hit l u.bit then u.m else 0) + t) 0

private def ball6Full (rows : List Ball6Row) : Ball6Mask :=
  rows.foldr (fun u t => (if u.m == 0 then u.bit else 0) ||| t) 0

private def ball6Sorted (prev : Ball6Num) : List Ball6Row → Bool
  | [] => true
  | u :: us =>
    let key := 8 * ball6Pop u.d + u.m
    decide (prev ≤ key) && ball6Sorted key us

-- Threshold form of 2 cap >= (5-m)(2h-4-m-4e), using cap <= 9,
-- h <= 5, m <= 4. This avoids variable-width multiplication in SAT.
private def ball6Aggregate (e m h cap : Ball6Num) : Bool :=
  if e == 0 then
    if m == 0 then decide (h < 4) && (decide (h < 3) || decide (5 ≤ cap))
    else if m == 1 then decide (h < 5) && (decide (h < 4) || decide (6 ≤ cap)) &&
      (decide (h < 3) || decide (2 ≤ cap))
    else if m == 2 then (decide (h < 5) || decide (6 ≤ cap)) &&
      (decide (h < 4) || decide (3 ≤ cap))
    else if m == 3 then (decide (h < 5) || decide (3 ≤ cap)) &&
      (decide (h < 4) || decide (1 ≤ cap))
    else decide (h < 5) || decide (1 ≤ cap)
  else if e == 1 then
    if m == 0 then decide (h < 5) || decide (5 ≤ cap)
    else if m == 1 then decide (h < 5) || decide (2 ≤ cap)
    else true
  else true

private def ball6RowOK (rows : List Ball6Row) (full cheap : Ball6Mask)
    (lim : Ball6Num) (u : Ball6Row) : Bool :=
  let s := ball6Pop u.d
  let e := s - 1 - u.m
  let h := ball6H rows u.d
  let forced := h &&& full
  let cheapSize := ball6Pop (h ||| cheap)
  let parent := !(ball6Hit cheap u.bit)
  !(ball6Hit u.d u.bit) && decide (u.m < s) &&
    ball6Aggregate e u.m (ball6Pop h) (ball6Mass rows h) &&
    decide (ball6Pop forced < 2 * s) &&
    (!parent || decide (cheapSize ≤ lim + 2 * e + u.m)) &&
    rows.all (fun a =>
      !(ball6Hit u.d a.bit) ||
        let loss := forced &&& ~~~(ball6H rows (u.d ^^^ a.bit))
        !(ball6Hit a.d u.bit) && ((loss &&& (loss - 1)) == 0) &&
          (!parent || decide (cheapSize ≤ lim + 2 * e + a.m)))

private def ball6Check (rows : List Ball6Row) (cheap : Ball6Mask) : Bool :=
  let total := ball6Mass rows 63
  let lim : Ball6Num := if total < 5 then 2 else 3
  let full := ball6Full rows
  ball6Sorted 0 rows && decide (total ≤ 9) &&
    ! (ball6Hit cheap full) && decide (ball6Pop cheap ≤ lim) &&
    rows.all (ball6RowOK rows full cheap lim)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem degreeSix_gapOne_projected_masks_unsat
    (a b c d e f cheap : BitVec 6) (i j k l m n : BitVec 7) :
    ball6Check [⟨1,a,i⟩, ⟨2,b,j⟩, ⟨4,c,k⟩,
                ⟨8,d,l⟩, ⟨16,e,m⟩, ⟨32,f,n⟩] cheap = false := by
  simp only [ball6Check, ball6Sorted, ball6RowOK, ball6Aggregate, ball6Full,
    ball6Mass, ball6H, ball6Pop, ball6Hit, List.foldr, List.all]
  bv_decide (config := { timeout := 1200 })
```
