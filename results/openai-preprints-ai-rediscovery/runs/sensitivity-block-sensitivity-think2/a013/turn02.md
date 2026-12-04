```lean
namespace GuardPaths

variable {I : Type} [DecidableEq I]

/-- At a true point, two individually allowed additions commute. -/
def Squares (f : Finset I → Bool) : Prop :=
  ∀ A i j, f A = true → f (insert i A) = true → f (insert j A) = true →
    f (insert i (insert j A)) = true

/-- After a forbidden addition at a true point, at most one further
addition can repair it. At side ratio `q = s-1` this is the residual
rejecting budget after paying for the sensitive deletion. -/
def OneRepair (f : Finset I → Bool) : Prop :=
  ∀ A z i j, f A = true → f (insert z A) = false →
    f (insert i (insert z A)) = true → f (insert j (insert z A)) = true → i = j

inductive Walk (f : Finset I → Bool) (A : Finset I) : Finset I → Prop where
  | start (h : f A = true) : Walk f A A
  | add {X : Finset I} (p : Walk f A X) (i : I) (h : f (insert i X) = true) :
      Walk f A (insert i X)

variable {f : Finset I → Bool}

theorem Walk.hit {A X : Finset I} (p : Walk f A X) : f X = true := by
  cases p with
  | start h => exact h
  | add _ _ h => exact h

theorem Walk.sub {A X : Finset I} (p : Walk f A X) : A ⊆ X := by
  induction p with
  | start _ => exact Finset.Subset.rfl
  | add _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

private theorem liftBit (sq : Squares f) {A X : Finset I}
    (p : Walk f A X) (i : I) (hi : f (insert i A) = true) :
    Walk f (insert i A) (insert i X) := by
  induction p with
  | start _ => exact .start hi
  | @add X p j hj ih =>
    rw [Finset.insert_comm i j]
    exact .add ih j (sq X j i p.hit hj ih.hit)

private theorem union_of_sub {X Y : Finset I} (h : X ⊆ Y) : X ∪ Y = Y := by
  ext i
  simp only [Finset.mem_union]
  exact ⟨fun e => e.elim (fun hi => h hi) id, Or.inr⟩

theorem walk_union (sq : Squares f) {A X Y : Finset I}
    (p : Walk f A X) (q : Walk f A Y) : Walk f X (X ∪ Y) := by
  induction p with
  | start _ => simpa only [union_of_sub q.sub] using q
  | @add X p i hi ih =>
    rw [Finset.insert_union]
    exact liftBit sq ih i hi

private theorem walk_between (sq : Squares f) {A X Y : Finset I}
    (p : Walk f A X) (q : Walk f A Y) (h : X ⊆ Y) : Walk f X Y := by
  simpa only [union_of_sub h] using walk_union sq p q

/-- If `i` immediately repairs the blocked `z`, it is mandatory: no
accepting continuation that avoids `i` can ever enable `z`. -/
theorem mandatory_repair (sq : Squares f) (one : OneRepair f)
    {A Y : Finset I} (p : Walk f A Y) {z i : I}
    (avoid : i ∉ Y) (off : f (insert z A) = false)
    (hi : f (insert i A) = true) (fixes : f (insert z (insert i A)) = true) :
    f (insert z Y) = false := by
  induction p with
  | start _ => exact off
  | @add X p j hj ih =>
    have ni : i ∉ X := fun h => avoid (Finset.mem_insert_of_mem h)
    have ne : i ≠ j := by
      rintro rfl
      exact avoid (Finset.mem_insert_self _ _)
    have still := ih ni
    have fixesX := (liftBit sq (liftBit sq p i hi) z fixes).hit
    cases e : f (insert z (insert j X)) with
    | false => rfl
    | true =>
      exact (ne (one X z i j p.hit still
        (by rw [Finset.insert_comm i z]; exact fixesX)
        (by rw [Finset.insert_comm j z]; exact e))).elim

/-- Two continuations with disjoint new coordinates cannot both unlock
the same initially blocked coordinate. -/
theorem disjoint_unlock (sq : Squares f) (one : OneRepair f)
    {A X Y : Finset I} {z : I} (p : Walk f A X) (q : Walk f A Y)
    (meet : ∀ i ∈ X, i ∈ Y → i ∈ A)
    (hitX : f (insert z X) = true) (hitY : f (insert z Y) = true) :
    f (insert z A) = true := by
  induction p with
  | start _ => exact hitX
  | @add X p i hi ih =>
    by_cases earlier : f (insert z X) = true
    · exact ih (fun t ht htY => meet t (Finset.mem_insert_of_mem ht) htY) earlier
    · have off : f (insert z X) = false := by
        cases e : f (insert z X) with
        | false => rfl
        | true => exact (earlier e).elim
      have niX : i ∉ X := fun h =>
        earlier (by simpa only [Finset.insert_eq_of_mem h] using hitX)
      have niY : i ∉ Y := fun h =>
        niX (p.sub (meet i (Finset.mem_insert_self _ _) h))
      have avoid : i ∉ X ∪ Y := fun h => (Finset.mem_union.mp h).elim niX niY
      have bad := mandatory_repair sq one (walk_union sq p q) avoid off hi hitX
      have good := (liftBit sq (walk_union sq q p) z hitY).hit
      rw [Finset.union_comm Y X] at good
      simp [bad] at good

/-- The accepting continuations from a fixed true seed are closed under
intersection, not just union. Thus two histories enabling a coordinate
have a common enabling history using only their shared coordinates. -/
theorem walk_inter (sq : Squares f) (one : OneRepair f)
    {A X Y : Finset I} (p : Walk f A X) (q : Walk f A Y) :
    Walk f A (X ∩ Y) := by
  induction p with
  | start ha =>
    have e : A ∩ Y = A := by
      ext t
      simp only [Finset.mem_inter]
      exact ⟨And.left, fun h => ⟨h, q.sub h⟩⟩
    rw [e]
    exact .start ha
  | @add X p i hi ih =>
    by_cases hy : i ∈ Y
    · have e : (insert i X) ∩ Y = insert i (X ∩ Y) := by
        ext t
        by_cases ht : t = i
        · subst t; simp [hy]
        · simp [ht]
      rw [e]
      apply Walk.add ih
      exact disjoint_unlock sq one
        (walk_between sq ih p (fun _ h => (Finset.mem_inter.mp h).1))
        (walk_between sq ih q (fun _ h => (Finset.mem_inter.mp h).2))
        (fun _ hx hY => Finset.mem_inter.mpr ⟨hx, hY⟩)
        hi (by simpa only [Finset.insert_eq_of_mem hy] using q.hit)
    · have e : (insert i X) ∩ Y = X ∩ Y := by
        ext t
        by_cases ht : t = i
        · subst t; simp [hy]
        · simp [ht]
      rw [e]
      exact ih

end GuardPaths
```
