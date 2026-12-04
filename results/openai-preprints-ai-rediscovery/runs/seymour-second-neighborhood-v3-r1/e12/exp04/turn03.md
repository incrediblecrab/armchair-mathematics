```lean
namespace ParitySupport

open Matrix

variable {V I : Type} [Fintype V] [Fintype I]

theorem lift_gap (r : V → V → Prop) (p : V → I) (Q : Matrix I I ℚ)
    (block : ∀ a j, (∑ b : V, if p b = j then
      (Problem.signedNeighbor r a b : ℚ) else 0) = Q (p a) j)
    (z : I → ℚ) (a : V) :
    (Q *ᵥ z) (p a) = ∑ b : V, (Problem.signedNeighbor r a b : ℚ) * z (p b) := by
  classical
  change (∑ j, Q (p a) j * z j) = _
  simp_rw [← block a, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by simp [ite_mul]

theorem descend_on_fibers [Nonempty V] [DecidableEq I]
    (r : V → V → Prop) (p : V → I) (onto : Function.Surjective p)
    (Q : Matrix I I ℚ)
    (block : ∀ a j, (∑ b : V, if p b = j then
      (Problem.signedNeighbor r a b : ℚ) else 0) = Q (p a) j)
    (z : I → ℚ) (hz : ∀ i, 0 ≤ z i) (hzero : ∃ i, z i = 0)
    (hg : ∀ i, 0 < (Q *ᵥ z) i) :
    ∃ s : Finset V, s.Nonempty ∧ s.card < Fintype.card V ∧
      (∀ a b, p a = p b → (a ∈ s ↔ b ∈ s)) ∧
      (∀ a : s, 0 < z (p a.val)) ∧
      ∀ a : s, 0 < ∑ b : s,
        (Problem.signedNeighbor (fun i j : s => r i.val j.val) a b : ℚ) * z (p b.val) := by
  classical
  let s := Finset.univ.filter fun a : V => 0 < z (p a)
  have mem (a : V) : a ∈ s ↔ 0 < z (p a) := by simp [s]
  have gap (a : V) : 0 < ∑ b : V, (Problem.signedNeighbor r a b : ℚ) * z (p b) := by
    rw [← lift_gap r p Q block z a]
    exact hg _
  have hs : s.Nonempty := by
    by_contra hn
    have none (b : V) : z (p b) = 0 :=
      le_antisymm (le_of_not_gt fun h => hn ⟨b, (mem b).mpr h⟩) (hz _)
    have h := gap (Classical.choice ‹Nonempty V›)
    simp [none] at h
  have hproper : s ≠ Finset.univ := by
    intro he
    obtain ⟨i, hi⟩ := hzero
    obtain ⟨a, ha⟩ := onto i
    have hm : a ∈ s := by rw [he]; exact Finset.mem_univ _
    have h := (mem a).mp hm
    simpa [ha, hi] using h
  have hcard : s.card < Fintype.card V := by
    simpa only [Finset.card_univ] using
      Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ s) hproper)
  refine ⟨s, hs, hcard, fun a b hab => by rw [mem, mem, hab],
    fun a => (mem a.val).mp a.property, ?_⟩
  let e : (↥s) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let R (i j : s) := r i.val j.val
  intro a
  let f (b : V) := (Problem.signedNeighbor r a.val b : ℚ) * z (p b)
  have restrict_sum : (∑ b : V, f b) = ∑ b : s, f b.val := by
    calc
      _ = ∑ b ∈ s, f b := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro b _ hb
        have h := le_antisymm (le_of_not_gt (fun h => hb ((mem b).mpr h))) (hz (p b))
        simp [f, h]
      _ = _ := by simp
  have g : 0 < ∑ b : s, f b.val := restrict_sum ▸ gap a.val
  apply g.trans_le
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_right _ (hz _)
  have h := Problem.PooledGlue.surviving_entry e r R
    (fun _ _ h => h) a b (fun _ h => h)
  exact_mod_cast h

end ParitySupport
```
