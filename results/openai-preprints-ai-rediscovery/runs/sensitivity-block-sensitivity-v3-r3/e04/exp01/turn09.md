```lean
namespace HighWeight

variable {I : Type} [Fintype I] [DecidableEq I]

def guard (f : Finset I → Bool) (A : Finset I) : Finset I :=
  Finset.univ.filter fun i => f (insert i A) = false

def Diamond (f : Finset I → Bool) : Prop :=
  ∀ (A : Finset I) (i j : I), f (insert i A) = true → f (insert j A) = true →
    f (insert i (insert j A)) = true

def NoRebound (f : Finset I → Bool) : Prop :=
  ∀ (A : Finset I) (i j : I), f A = true → f (insert i A) = false →
    f (insert j (insert i A)) = false

theorem mem_guard {f : Finset I → Bool} {A : Finset I} {i : I} :
    i ∈ guard f A ↔ f (insert i A) = false := by simp [guard]

theorem stable {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A : Finset I} (ha : f A = true) {i : I} (hi : i ∉ guard f A) :
    f (insert i A) = true ∧ guard f (insert i A) = guard f A := by
  have good (j : I) (hj : j ∉ guard f A) : f (insert j A) = true := by
    cases h : f (insert j A) <;> simp_all [mem_guard]
  refine ⟨good i hi, Finset.ext fun j => ?_⟩
  rw [mem_guard, mem_guard]
  by_cases hj : j ∈ guard f A
  · have h := mem_guard.mp hj
    have hh := hr A j i ha h
    rw [Finset.insert_comm] at hh
    simp [hh, h]
  · have h := good j hj
    simp [h, hd A j i h (good i hi)]

theorem cone {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A : Finset I} (ha : f A = true) (S : Finset I)
    (hs : ∀ i ∈ S, i ∉ guard f A) :
    f (S ∪ A) = true ∧ guard f (S ∪ A) = guard f A := by
  induction S using Finset.induction_on with
  | empty => simpa using ha
  | @insert i S hi ih =>
    obtain ⟨ht, he⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have h := stable hd hr ht (i := i) (by rw [he]; exact hs i (Finset.mem_insert_self ..))
    rw [Finset.insert_union]
    exact ⟨h.1, h.2.trans he⟩

theorem cone_zero {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A S : Finset I} (ha : f A = true) (hz : (S ∩ guard f A).card = 0) :
    f (S ∪ A) = true ∧ guard f (S ∪ A) = guard f A := by
  apply cone hd hr ha
  intro i hi hg
  have hm := Finset.mem_inter.mpr ⟨hi,hg⟩
  rw [Finset.card_eq_zero.mp hz] at hm
  exact Finset.notMem_empty _ hm

theorem cone_one {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A S : Finset I} (ha : f A = true) (ho : (S ∩ guard f A).card = 1) :
    f (S ∪ A) = false := by
  obtain ⟨i, he⟩ := Finset.card_eq_one.mp ho
  have hm : i ∈ S ∩ guard f A := by rw [he]; simp
  obtain ⟨hi, hg⟩ := Finset.mem_inter.mp hm
  obtain ⟨_, eqg⟩ := cone hd hr ha (S.erase i) (by
    intro j hj gj
    have memj := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hj, gj⟩
    rw [he, Finset.mem_singleton] at memj
    exact (Finset.ne_of_mem_erase hj) memj)
  rw [← eqg] at hg
  have hh := mem_guard.mp hg
  rwa [← Finset.insert_union, Finset.insert_erase hi] at hh

theorem separated {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A B : Finset I} (ha : f A = true) (hb : f B = true) (hne : guard f A ≠ guard f B) :
    2 ≤ (B ∩ guard f A).card + (A ∩ guard f B).card := by
  by_contra! h
  have cases' :
      ((B ∩ guard f A).card = 0 ∧ (A ∩ guard f B).card = 0) ∨
      ((B ∩ guard f A).card = 0 ∧ (A ∩ guard f B).card = 1) ∨
      ((B ∩ guard f A).card = 1 ∧ (A ∩ guard f B).card = 0) := by omega
  rcases cases' with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · have hx := (cone_zero hd hr ha x).2
    have hy := (cone_zero hd hr hb y).2
    rw [Finset.union_comm] at hx
    exact hne (hx.symm.trans hy)
  · have hx := (cone_zero hd hr ha x).1
    have hy := cone_one hd hr hb y
    rw [Finset.union_comm, hy] at hx
    contradiction
  · have hx := cone_one hd hr ha x
    have hy := (cone_zero hd hr hb y).1
    rw [Finset.union_comm, hy] at hx
    contradiction

end HighWeight
```
