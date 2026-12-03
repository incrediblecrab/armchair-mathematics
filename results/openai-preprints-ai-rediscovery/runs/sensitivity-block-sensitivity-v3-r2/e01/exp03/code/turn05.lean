import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


private noncomputable def conflictPair {R K : Type} (r : R) (k : K) :
    Finset ((R × K) × Bool) :=
  {((r, k), false), ((r, k), true)}

private theorem mem_conflictPair {R K : Type} (r u : R) (k j : K) (b : Bool) :
    ((u, j), b) ∈ conflictPair r k ↔ u = r ∧ j = k := by
  classical
  cases b <;> simp [conflictPair]

private noncomputable def conflictTable {R K : Type}
    (x : ((R × K) × Bool) → Bool) : Bool :=
  decide (∃! u : R, ∃ v : K, ∀ j : K, ∀ b : Bool, x ((u, j), b) = true ↔ j = v)

theorem conflictTable_pair_status {R K : Type} (r q : R) (k l : K)
    (hd : (r, k) ≠ (q, l)) :
    let z : ((R × K) × Bool) → Bool := fun _ => false
    conflictTable z = false ∧
    conflictTable (flip z (conflictPair r k)) = true ∧
    conflictTable (flip z (conflictPair r k ∪ conflictPair q l)) = false := by
  classical
  dsimp only
  constructor
  · apply decide_eq_false
    rintro ⟨u, ⟨v, h⟩, _⟩
    exact Bool.noConfusion ((h v false).mpr rfl)
  constructor
  · have h : ∃! u : R, ∃ v : K, ∀ j : K, (u = r ∧ j = k) ↔ j = v := by
      refine ⟨r, ⟨k, fun _ => by simp⟩, ?_⟩
      rintro u ⟨v, hv⟩
      exact ((hv v).mpr rfl).1
    simpa [conflictTable, flip, mem_conflictPair] using h
  · have h : ¬ ∃! u : R, ∃ v : K, ∀ j : K,
          ((u = r ∧ j = k) ∨ (u = q ∧ j = l)) ↔ j = v := by
      rintro ⟨u, ⟨v, hv⟩, hu⟩
      by_cases hr : r = q
      · subst q
        have hur : u = r := ((hv v).mpr rfl).elim And.left And.left
        subst u
        have hkv := (hv k).mp (Or.inl ⟨rfl, rfl⟩)
        have hlv := (hv l).mp (Or.inr ⟨rfl, rfl⟩)
        exact hd (by simp [hkv, hlv])
      · have hru : r = u := hu r ⟨k, fun _ => by simp [hr]⟩
        have hqu : q = u := hu q ⟨l, fun _ => by simp [Ne.symm hr]⟩
        exact hr (hru.trans hqu.symm)
    simpa [conflictTable, flip, mem_conflictPair] using h

theorem certificate_hits_returning_union {I : Type} (f : (I → Bool) → Bool)
    (x : I → Bool) (A B C : Finset I)
    (hc : ∀ y, (∀ i ∈ C, y i = flip x A i) → f y ≠ f x)
    (hr : f (flip x (A ∪ B)) = f x) :
    (C ∩ (B \ A)).Nonempty := by
  classical
  by_contra he
  apply hc (flip x (A ∪ B)) ?_ hr
  intro i hi
  by_cases ha : i ∈ A
  · simp [flip, ha]
  · have hb : i ∉ B := fun h =>
      he ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨h, ha⟩⟩⟩
    simp [flip, ha, hb]

theorem conflictTable_certificate_touches_every_other_pair {R K : Type}
    (r q : R) (k l : K) (hd : (r, k) ≠ (q, l))
    (C : Finset ((R × K) × Bool))
    (hc : ∀ y : ((R × K) × Bool) → Bool,
      (∀ i ∈ C, y i = flip (fun _ => false) (conflictPair r k) i) →
      conflictTable y = true) :
    (C ∩ conflictPair q l).Nonempty := by
  classical
  obtain ⟨hz, _, hr⟩ := conflictTable_pair_status r q k l hd
  obtain ⟨i, hi⟩ := certificate_hits_returning_union conflictTable
    (fun _ : (R × K) × Bool => false) (conflictPair r k) (conflictPair q l) C
    (fun y hy he => Bool.noConfusion ((hc y hy).symm.trans (he.trans hz)))
    (hr.trans hz.symm)
  obtain ⟨hic, hib⟩ := Finset.mem_inter.mp hi
  exact ⟨i, Finset.mem_inter.mpr ⟨hic, (Finset.mem_sdiff.mp hib).1⟩⟩



end Problem
