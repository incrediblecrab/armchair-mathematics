```lean
namespace UnlockOrder

variable {I : Type} [DecidableEq I]

/-- An accepting path which only adds coordinates. -/
inductive Up (f : Finset I → Bool) (A : Finset I) : Finset I → Prop where
  | start (h : f A = true) : Up f A A
  | step {X : Finset I} (i : I) (p : Up f A X) (hi : i ∉ X)
      (h : f (insert i X) = true) : Up f A (insert i X)

def additions [Fintype I] (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) = true

def deletions [Fintype I] (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∈ X ∧ f (X.erase i) = true

private def Square (f : Finset I → Bool) : Prop :=
  ∀ (X : Finset I) (i j : I), f (insert i X) = true → f (insert j X) = true →
    f (insert j (insert i X)) = true

private def OneExit (f : Finset I → Bool) : Prop :=
  ∀ (Z : Finset I) (j k t : I), f Z = false → j ∈ Z → f (Z.erase j) = true →
    k ∉ Z → t ∉ Z → k ≠ t → f (insert k Z) = true → f (insert t Z) = false

private theorem two_mem {S : Finset I} {a b : I} (ha : a ∈ S) (hb : b ∈ S)
    (ne : a ≠ b) : 2 ≤ S.card := by
  have sub : ({a,b} : Finset I) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [ne] using Finset.card_le_card sub

private theorem local_rules [Fintype I] (f : Finset I → Bool) (s : ℕ) (hs : 3 ≤ s)
    (budget : ∀ Z, f Z = false →
      (additions f Z).card + (s-1) * (deletions f Z).card ≤ s) :
    Square f ∧ OneExit f := by
  constructor
  · intro X i j hi hj
    by_cases hij : i = j
    · subst j
      simpa using hi
    by_cases im : i ∈ X
    · simpa only [Finset.insert_eq_of_mem im] using hj
    by_cases jm : j ∈ X
    · have jm' : j ∈ insert i X := Finset.mem_insert_of_mem jm
      simpa only [Finset.insert_eq_of_mem jm'] using hi
    let Z := insert j (insert i X)
    change f Z = true
    by_contra h
    have hz : f Z = false := by simpa using h
    have ej : Z.erase j = insert i X := by simp [Z, Ne.symm hij, jm]
    have ei : Z.erase i = insert j X := by
      dsimp [Z]
      rw [Finset.insert_comm j i X]
      simp [hij, im]
    have vi : i ∈ deletions f Z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [Z], by simpa only [ei] using hj⟩
    have vj : j ∈ deletions f Z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [Z], by simpa only [ej] using hi⟩
    have cost := Nat.mul_le_mul_left (s-1) (two_mem vi vj hij)
    have cap := budget Z hz
    omega
  · intro Z j k t hz jm hj km tm hkt hk
    by_cases ht : f (insert t Z) = true
    · have vk : k ∈ additions f Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, km, hk⟩
      have vt : t ∈ additions f Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, tm, ht⟩
      have vj : j ∈ deletions f Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, jm, hj⟩
      have hu := two_mem vk vt hkt
      have hd : 1 ≤ (deletions f Z).card := Finset.card_pos.mpr ⟨j, vj⟩
      have cost := Nat.mul_le_mul_left (s-1) hd
      have cap := budget Z hz
      exfalso
      omega
    · simpa using ht

variable {f : Finset I → Bool}

private theorem endpoint {A X : Finset I} (p : Up f A X) : f X = true := by
  cases p with
  | start h => exact h
  | step i p hi h => exact h

private theorem grows {A X : Finset I} (p : Up f A X) : A ⊆ X := by
  induction p with
  | start => exact Finset.Subset.rfl
  | step i p hi h ih => exact fun hz => Finset.mem_insert_of_mem (ih hz)

private theorem lift_one (sq : Square f) {A X : Finset I} (p : Up f A X)
    (k : I) (h : f (insert k A) = true) : Up f (insert k A) (insert k X) := by
  induction p with
  | start => exact .start h
  | @step X i p hi hx ih =>
    by_cases e : i = k
    · subst i
      simpa using ih
    · have ni : i ∉ insert k X := by simp [e, hi]
      have g := sq X k i (endpoint ih) hx
      simpa only [Finset.insert_comm i k X] using (Up.step i ih ni g)

private theorem join_path (sq : Square f) {A X Y : Finset I}
    (p : Up f A X) (q : Up f A Y) : Up f X (X ∪ Y) := by
  induction p with
  | start => simpa only [Finset.union_eq_right.mpr (grows q)] using q
  | @step X i p hi hx ih =>
    have e : insert i (X ∪ Y) = insert i X ∪ Y := by
      ext z
      simp [or_assoc]
    rw [← e]
    exact lift_one sq ih i hx

private theorem rebase (sq : Square f) {A X Y : Finset I}
    (p : Up f A X) (q : Up f A Y) (sub : X ⊆ Y) : Up f X Y := by
  simpa only [Finset.union_eq_right.mpr sub] using join_path sq p q

-- If adding k unlocks j, an accepting path that avoids k cannot bypass the lock.
private theorem locked (sq : Square f) (one : OneExit f) {A Y : Finset I}
    (p : Up f A Y) {k j : I} (kj : k ≠ j) (ja : j ∉ A) (ky : k ∉ Y)
    (okK : f (insert k A) = true) (badJ : f (insert j A) = false)
    (okKJ : f (insert k (insert j A)) = true) :
    j ∉ Y ∧ f (insert k Y) = true ∧ f (insert j Y) = false ∧
      f (insert k (insert j Y)) = true := by
  induction p with
  | start => exact ⟨ja, okK, badJ, okKJ⟩
  | @step X t p ht htGood ih =>
    have kx : k ∉ X := fun hm => ky (Finset.mem_insert_of_mem hm)
    obtain ⟨jx, kGood, jBad, kjGood⟩ := ih kx
    have tj : t ≠ j := by
      rintro rfl
      rw [htGood] at jBad
      cases jBad
    have kt : k ≠ t := fun e => ky (Finset.mem_insert.mpr (Or.inl e))
    have kNew := sq X t k htGood kGood
    have jtBad := one (insert j X) j k t jBad (Finset.mem_insert_self _ _)
      (by simpa [jx] using endpoint p) (by simp [kj, kx]) (by simp [tj, ht]) kt kjGood
    have kjtGood := sq (insert k X) t j
      (by simpa only [Finset.insert_comm] using kNew)
      (by simpa only [Finset.insert_comm] using kjGood)
    exact ⟨by simp [Ne.symm tj, jx], kNew,
      by simpa only [Finset.insert_comm] using jtBad,
      by simpa only [Finset.insert_comm] using kjtGood⟩

private theorem pull (sq : Square f) (one : OneExit f) {D X Y : Finset I}
    (p : Up f D X) (q : Up f D Y) {j : I} (jy : j ∈ Y) (jx : j ∉ X)
    (sep : ∀ i ∈ X, i ∈ Y → i ∈ D) (ok : f (insert j X) = true) :
    f (insert j D) = true := by
  induction p with
  | start => exact ok
  | @step X k p hk hx ih =>
    have jx' : j ∉ X := fun h => jx (Finset.mem_insert_of_mem h)
    apply ih jx' (fun i hi hy => sep i (Finset.mem_insert_of_mem hi) hy)
    by_contra hb
    have bad : f (insert j X) = false := by simpa using hb
    have ky : k ∉ Y := fun h => hk (grows p (sep k (Finset.mem_insert_self _ _) h))
    have kj : k ≠ j := by
      rintro rfl
      exact ky jy
    have h := locked sq one (join_path sq p q) kj jx'
      (by simp [hk, ky]) hx bad (by simpa only [Finset.insert_comm] using ok)
    exact h.1 (Finset.mem_union.mpr (Or.inr jy))

/-- At deletion price `s-1`, accepting supersets reachable from any fixed accepting
origin are closed under intersection: two accepting paths can retain exactly their
common additions. Only the budget on rejecting vertices is needed. -/
theorem reachable_inter_of_price_pred [Fintype I] (f : Finset I → Bool) (s : ℕ)
    (hs : 3 ≤ s) (budget : ∀ Z, f Z = false →
      (additions f Z).card + (s-1) * (deletions f Z).card ≤ s)
    {A X Y : Finset I} (p : Up f A X) (q : Up f A Y) : Up f A (X ∩ Y) := by
  obtain ⟨sq, one⟩ := local_rules f s hs budget
  induction p with
  | start ha =>
    simpa only [Finset.inter_eq_left.mpr (grows q)] using (Up.start (f := f) ha)
  | @step X k p hk hx ih =>
    by_cases ky : k ∈ Y
    · have px : Up f (X ∩ Y) X := rebase sq ih p (fun h => (Finset.mem_inter.mp h).1)
      have py : Up f (X ∩ Y) Y := rebase sq ih q (fun h => (Finset.mem_inter.mp h).2)
      have h := pull sq one px py ky hk (fun i hi hy => Finset.mem_inter.mpr ⟨hi, hy⟩) hx
      have n : k ∉ X ∩ Y := fun hm => hk (Finset.mem_inter.mp hm).1
      have e : insert k X ∩ Y = insert k (X ∩ Y) := by
        ext z
        by_cases ez : z = k <;> simp [ez, ky]
      rw [e]
      exact .step k ih n h
    · have e : insert k X ∩ Y = X ∩ Y := by
        ext z
        by_cases ez : z = k <;> simp [ez, ky]
      rwa [e]

end UnlockOrder
```
