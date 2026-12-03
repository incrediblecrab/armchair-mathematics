```lean
namespace MarkedMass

open Finset

private theorem sum_fibers {ι κ : Type*} [DecidableEq κ]
    (u : Finset ι) (a : Finset κ) (f : ι → κ) (hf : ∀ x ∈ u, f x ∈ a) :
    ∑ j ∈ a, (u.filter fun x => f x = j).card = u.card := by
  classical
  calc
    _ = ∑ j ∈ a, ∑ x ∈ u, if f x = j then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      simp
    _ = ∑ x ∈ u, ∑ j ∈ a, if f x = j then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ x ∈ u, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hf x hx]
    _ = _ := by simp

def cell {ι κ : Type*} [DecidableEq κ] (u : Finset ι) (f : ι → κ)
    (j : κ) : Finset ι := u.filter fun x => f x = j

def rich {ι κ : Type*} [DecidableEq κ] (u : Finset ι) (f : ι → κ)
    (cost : ι → ℕ) (m t : ℕ) (j : κ) : Prop :=
  m < (cell u f j).card ∧
    2 * ((cell u f j).filter fun x => t < cost x).card ≤ (cell u f j).card

open Classical in
theorem marked_mass {ι κ : Type*} [DecidableEq κ]
    (u : Finset ι) (a : Finset κ) (f : ι → κ) (cost : ι → ℕ)
    (hf : ∀ x ∈ u, f x ∈ a) (m t : ℕ) :
    u.card ≤ (u.filter fun x => rich u f cost m t (f x)).card +
      m * a.card + 2 * (u.filter fun x => t < cost x).card := by
  classical
  let g := u.filter fun x => rich u f cost m t (f x)
  let b := u.filter fun x => t < cost x
  have hg : ∀ x ∈ g, f x ∈ a := fun x hx => hf x (Finset.mem_filter.mp hx).1
  have hb : ∀ x ∈ b, f x ∈ a := fun x hx => hf x (Finset.mem_filter.mp hx).1
  have hp (j : κ) : (cell u f j).card ≤
      (cell g f j).card + m + 2 * (cell b f j).card := by
    have hbad : cell b f j = (cell u f j).filter fun x => t < cost x := by
      ext x
      simp only [cell, b, Finset.mem_filter]
      tauto
    by_cases h : rich u f cost m t j
    · have heq : cell g f j = cell u f j := by
        ext x
        simp only [cell, g, Finset.mem_filter]
        exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
          fun hx => ⟨⟨hx.1, hx.2.symm ▸ h⟩, hx.2⟩⟩
      rw [heq]
      omega
    · rw [hbad]
      unfold rich at h
      omega
  change u.card ≤ g.card + m * a.card + 2 * b.card
  calc
    u.card = ∑ j ∈ a, (cell u f j).card := (sum_fibers u a f hf).symm
    _ ≤ ∑ j ∈ a, ((cell g f j).card + m + 2 * (cell b f j).card) :=
      Finset.sum_le_sum fun j _ => hp j
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, cell,
        sum_fibers g a f hg, sum_fibers b a f hb]
      simp [Nat.mul_comm]

end MarkedMass
```
