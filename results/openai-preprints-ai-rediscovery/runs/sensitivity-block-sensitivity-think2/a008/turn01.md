```lean
namespace TwoAnchorTrace

private def axes : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128]

private def charge (t : BitVec 256) (x d : ℕ) : BitVec 5 :=
  if t.getLsbD x = t.getLsbD (x ^^^ d) then 0
  else if (x &&& d) = 0 then 2 else 3

-- Twice the weighted sensitivity at x for q = 3/2.
def cost (t : BitVec 256) (x : ℕ) : ℕ :=
  ((axes.map (charge t x)).map (fun z => z.toNat)).sum

private theorem sum_bound (l : List (BitVec 5)) :
    l.sum.toNat ≤ (l.map (fun z => z.toNat)).sum := by
  induction l with
  | nil => decide
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons, BitVec.toNat_add]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left ih _)

private def centers : List ℕ := [
  4, 8, 16, 32, 64, 128, 12, 48, 192,
  20, 36, 68, 132, 24, 40, 72, 136, 80, 144, 96, 160,
  5, 6, 9, 10, 17, 18, 33, 34, 65, 66, 129, 130,
  13, 14, 49, 50, 193, 194,
  21, 22, 37, 38, 69, 70, 133, 134, 25, 26, 41, 42,
  73, 74, 137, 138, 81, 82, 145, 146, 97, 98, 161, 162,
  29, 30, 45, 46, 77, 78, 141, 142, 53, 54, 57, 58,
  113, 114, 177, 178, 197, 198, 201, 202, 209, 210, 225, 226
]

-- Three disjoint minimal accepting pairs cannot have two outside coordinates
-- that each give an accepting extension of every one of their six endpoints.
-- No colors are assumed at zero or at the two anchor singletons.
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem three_pairs_force_anchor_loss (t : BitVec 256)
    (budget : ∀ x : ℕ, x < 256 →
      cost t x ≤ if t.getLsbD x then 9 else 6)
    (ends : [4, 8, 16, 32, 64, 128].all (fun x => !(t.getLsbD x)) = true)
    (pairs : [12, 48, 192].all t.getLsbD = true) :
    [5, 6, 9, 10, 17, 18, 33, 34, 65, 66, 129, 130].all t.getLsbD = false := by
  have small : centers.all (fun x => decide (x < 256)) = true := by decide
  have localCaps : centers.all (fun x => decide
      ((axes.map (charge t x)).sum ≤
        (if t.getLsbD x then (9 : BitVec 5) else 6))) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have h := budget x (of_decide_eq_true (List.all_eq_true.mp small x hx))
    apply decide_eq_true
    change (axes.map (charge t x)).sum.toNat ≤
      (if t.getLsbD x then (9 : BitVec 5) else 6).toNat
    apply (sum_bound _).trans
    cases e : t.getLsbD x <;> simpa [cost, e] using h
  clear budget small
  simp [centers, axes, charge, List.all_cons, List.sum_cons] at localCaps
  simp only [List.all_cons, List.all_nil] at ends pairs ⊢
  bv_decide (config := { timeout := 180 })

end TwoAnchorTrace
```
