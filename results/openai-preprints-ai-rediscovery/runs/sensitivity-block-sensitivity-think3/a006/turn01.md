```lean
namespace ThreeHalfFace

def outerAxes : List (BitVec 11) :=
  [8, 16, 32, 64, 128, 256, 512, 1024]

def axes : List (BitVec 11) :=
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]

def edgeCost (f : BitVec 11 → Bool) (x d : BitVec 11) : BitVec 6 :=
  if f (x ^^^ d) = f x then 0 else if (x &&& d) = 0 then 2 else 3

-- Twice the weighted sensitivity: an addition costs 2 and a deletion costs 3.
def starWeight (f : BitVec 11 → Bool) (x : BitVec 11) : ℕ :=
  ((axes.map (edgeCost f x)).map BitVec.toNat).sum

private def capped (f : BitVec 11 → Bool) (x : BitVec 11) : Bool :=
  decide ((axes.map (edgeCost f x)).sum ≤ (if f x then 9 else 6))

private theorem sum_lower (l : List (BitVec 6)) :
    l.sum.toNat ≤ (l.map BitVec.toNat).sum := by
  induction l with
  | nil => decide
  | cons b l ih =>
    simp only [List.sum_cons, List.map_cons, BitVec.toNat_add]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left ih _)

private def centres (j : BitVec 11) : List (BitVec 11) :=
  [j, j ^^^ 1, j ^^^ 2, j ^^^ 4, j ^^^ 3, j ^^^ 5, j ^^^ 6]

-- If just one lit singleton goes dark in column j, and all three base
-- pairs are lit, darkness must reach the top of the column.
private def columnSummary (f : BitVec 11 → Bool) (j : BitVec 11) : Bool :=
  let a := !(f (j ^^^ 1))
  let b := !(f (j ^^^ 2))
  let c := !(f (j ^^^ 4))
  (a || b || c) &&
    (!(f 3 && f 5 && f 6) || (a && b) || (a && c) || (b && c) ||
      !(f (j ^^^ 7)))

set_option maxHeartbeats 0
set_option maxRecDepth 16384

/-- At budget `(3,3/2)`, three accepting singletons leave an isolated
vertex in the accepting-pair graph on the other eight coordinates.
In particular those coordinates cannot support four disjoint accepting pairs. -/
theorem three_singletons_force_isolated
    (f : BitVec 11 → Bool) (hz : f 0 = false)
    (hl : f 1 = true ∧ f 2 = true ∧ f 4 = true)
    (hw : ∀ x, starWeight f x ≤ (if f x then 9 else 6)) :
    ∃ j ∈ outerAxes, ∀ k ∈ outerAxes, f (j ^^^ k) = false := by
  classical
  have cap (x : BitVec 11) : capped f x = true := by
    apply decide_eq_true
    change (axes.map (edgeCost f x)).sum.toNat ≤
      (if f x then (9 : BitVec 6) else 6).toNat
    refine (sum_lower _).trans ?_
    cases he : f x <;> simpa [starWeight, he] using hw x
  clear hw
  by_contra hno
  have active (j : BitVec 11) (hj : j ∈ outerAxes) :
      outerAxes.any (fun k => f (j ^^^ k)) = true := by
    by_contra hn
    apply hno
    refine ⟨j, hj, ?_⟩
    intro k hk
    cases he : f (j ^^^ k) with
    | false => rfl
    | true => exact (hn (List.any_eq_true.mpr ⟨k, hk, he⟩)).elim
  have summaries : outerAxes.all (columnSummary f) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hc : (centres j).all (capped f) = true :=
      List.all_eq_true.mpr fun x _ => cap x
    have hzero := cap 0
    have ha := active j hj
    clear active hno cap
    simp [outerAxes] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [centres, capped, axes, edgeCost, outerAxes, columnSummary,
        List.sum_cons] at hc hzero ha ⊢
      bv_decide (config := { timeout := 120 })
  have base : ([1, 2, 4, 7] : List (BitVec 11)).all (capped f) = true :=
    List.all_eq_true.mpr fun x _ => cap x
  clear active hno cap
  simp [outerAxes, columnSummary] at summaries
  simp [capped, axes, edgeCost, List.sum_cons] at base
  bv_decide (config := { timeout := 120 })

end ThreeHalfFace
```
