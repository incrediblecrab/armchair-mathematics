```lean
section CircuitBank

variable {R V : Type} [CommSemiring R]

inductive Ready (S : Set (MvPolynomial V R)) : MvPolynomial V R → Prop
  | var (v : V) : Ready S (X v)
  | con (c : R) : Ready S (C c)
  | plus {p q} : p ∈ S → q ∈ S → Ready S (p + q)
  | times {p q} : p ∈ S → q ∈ S → Ready S (p * q)

theorem Ready.enlarge {S T : Set (MvPolynomial V R)} (h : S ⊆ T)
    {p} (hp : Ready S p) : Ready T p := by
  cases hp with
  | var v => exact .var v
  | con c => exact .con c
  | plus hp hq => exact .plus (h hp) (h hq)
  | times hp hq => exact .times (h hp) (h hq)

structure GateBank (V R : Type) [CommSemiring R] where
  size : ℕ
  line : ℕ → MvPolynomial V R
  legal : ∀ k < size, Ready {p | ∃ j < k, line j = p} (line k)

namespace GateBank

def seen (b : GateBank V R) : Set (MvPolynomial V R) :=
  {p | ∃ j < b.size, b.line j = p}

def empty : GateBank V R := ⟨0, fun _ => 0, by simp⟩

def push (b : GateBank V R) (p : MvPolynomial V R) (h : Ready b.seen p) : GateBank V R where
  size := b.size + 1
  line := fun j => if j < b.size then b.line j else p
  legal := by
    intro k hk
    by_cases hlt : k < b.size
    · rw [if_pos hlt]
      apply (b.legal k hlt).enlarge
      rintro q ⟨j, hj, he⟩
      exact ⟨j, hj, by simpa [hj.trans hlt] using he⟩
    · have heq : k = b.size := by omega
      subst k
      simp only [lt_irrefl, if_false]
      apply h.enlarge
      rintro q ⟨j, hj, he⟩
      exact ⟨j, hj, by simpa [hj] using he⟩

def Grow (b : GateBank V R) (fuel : ℕ) (Q : GateBank V R → Prop) : Prop :=
  ∃ c : GateBank V R, c.size ≤ b.size + fuel ∧ b.seen ⊆ c.seen ∧ Q c

theorem grow_one (b : GateBank V R) {p : MvPolynomial V R} (h : Ready b.seen p) :
    b.Grow 1 (fun c => p ∈ c.seen) := by
  refine ⟨b.push p h, le_rfl, ?_, b.size, Nat.lt_succ_self _, ?_⟩
  · rintro q ⟨j, hj, he⟩
    exact ⟨j, Nat.lt_succ_of_lt hj, by simpa [push, hj] using he⟩
  · simp [push]

theorem grow_weaken {b : GateBank V R} {n m : ℕ} {P Q : GateBank V R → Prop}
    (h : b.Grow n P) (hle : n ≤ m) (hi : ∀ c, P c → Q c) : b.Grow m Q := by
  obtain ⟨c, hc, hs, hp⟩ := h
  exact ⟨c, by omega, hs, hi c hp⟩

theorem grow_bind {b : GateBank V R} {n m : ℕ} {P Q : GateBank V R → Prop}
    (h : b.Grow n P) (next : ∀ c, b.seen ⊆ c.seen → P c → c.Grow m Q) :
    b.Grow (n+m) Q := by
  obtain ⟨c, hc, hs, hp⟩ := h
  obtain ⟨d, hd, ht, hq⟩ := next c hs hp
  exact ⟨d, by omega, hs.trans ht, hq⟩

theorem grow_all {J : Type} (b : GateBank V R) (t : Finset J) (p : J → MvPolynomial V R)
    (n : ℕ) (h : ∀ j ∈ t, ∀ c : GateBank V R, b.seen ⊆ c.seen →
      c.Grow n (fun d => p j ∈ d.seen)) :
    b.Grow (t.card * n) (fun d => ∀ j ∈ t, p j ∈ d.seen) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨b, by simp, fun _ hx => hx, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨c, hc, hbc, ht⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨d, hd, hcd, hp⟩ := h j (Finset.mem_insert_self ..) c hbc
    refine ⟨d, ?_, hbc.trans hcd, ?_⟩
    · rw [Finset.card_insert_of_notMem hj, Nat.add_mul]
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hp
      · exact hcd (ht i hi)

theorem grow_sum {J : Type} (b : GateBank V R) (t : Finset J) (p : J → MvPolynomial V R)
    (n : ℕ) (h : ∀ j ∈ t, ∀ c : GateBank V R, b.seen ⊆ c.seen →
      c.Grow n (fun d => p j ∈ d.seen)) :
    b.Grow (1 + t.card * (n+1)) (fun d => (∑ i ∈ t, p i) ∈ d.seen) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using b.grow_one (.con 0)
  | @insert j t hj ih =>
    obtain ⟨c, hc, hbc, ht⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨d, hd, hcd, hp⟩ := h j (Finset.mem_insert_self ..) c hbc
    obtain ⟨e, he, hde, hsum⟩ := d.grow_one (.plus hp (hcd ht))
    refine ⟨e, ?_, hbc.trans (hcd.trans hde), ?_⟩
    · rw [Finset.card_insert_of_notMem hj, Nat.add_mul]
      omega
    · simpa [Finset.sum_insert hj] using hsum

theorem computes_seen (b : GateBank V R) {p : MvPolynomial V R} {s : ℕ}
    (hs : b.size ≤ s) (hp : p ∈ b.seen) : Computes p s := by
  obtain ⟨i, hi, he⟩ := hp
  let l := fun j => if j < b.size then b.line j else C (0 : R)
  refine ⟨l, ?_, i, hi.trans_le hs, by simpa [l, hi] using he⟩
  intro k hk
  by_cases h : k < b.size
  · have hj {j : ℕ} (hj : j < k) : l j = b.line j := by simp [l, hj.trans h]
    change (∃ v, l k = X v) ∨ _
    simp only [l, if_pos h]
    have hready := b.legal k h
    generalize hval : b.line k = q at hready ⊢
    cases hready with
    | var v => exact Or.inl ⟨v, rfl⟩
    | con c => exact Or.inr (Or.inl ⟨c, rfl⟩)
    | plus ha hb =>
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj', rfl⟩ := hb
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj', by simp [hi.trans h, hj'.trans h]⟩))
    | times ha hb =>
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj', rfl⟩ := hb
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj', by simp [hi.trans h, hj'.trans h]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [l, h]⟩)

end GateBank
end CircuitBank
```
