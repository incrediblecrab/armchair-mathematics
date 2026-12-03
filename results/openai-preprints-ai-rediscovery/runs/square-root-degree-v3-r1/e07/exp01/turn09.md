```lean
namespace OddCutLattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def moment (b : Finset ι → ℤ) (t : Finset ι) : ℤ :=
  ∑ s : Finset ι, if t ⊆ s then b s else 0

private def above (s : Finset ι) : Finset (Finset ι) :=
  Finset.univ.filter (fun t => s ⊂ t)

private noncomputable def recover (c : Finset ι → ℤ) (s : Finset ι) : ℤ :=
  c s - ∑ t ∈ (above s).attach, recover c t.val
termination_by Fintype.card ι - s.card
decreasing_by
  have hsub : s ⊂ t.val := (Finset.mem_filter.mp t.property).2
  have hlt := Finset.card_lt_card hsub
  have hle := Finset.card_le_univ t.val
  omega

theorem moment_surjective : Function.Surjective (moment (ι := ι)) := by
  intro c
  refine ⟨recover c, ?_⟩
  funext t
  have splitMask : (Finset.univ.filter (fun s : Finset ι => t ⊆ s)) =
      insert t (above t) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, above]
    constructor
    · intro h
      by_cases e : s = t
      · exact Or.inl e
      · exact Or.inr (lt_of_le_of_ne h (Ne.symm e))
    · rintro (rfl | h)
      · rfl
      · exact le_of_lt h
  have hn : t ∉ above t := by simp [above]
  have hr : recover c t = c t - ∑ s ∈ above t, recover c s := by
    conv_lhs => rw [recover]
    simp only [Finset.sum_attach]
  unfold moment
  rw [← Finset.sum_filter, splitMask, Finset.sum_insert hn, hr]
  abel

variable {E : Type*} [AddCommGroup E]

def newtonValue (a : Finset ι → E) (s : Finset ι) : E :=
  ∑ t : Finset ι, if t ⊆ s then a t else 0

theorem moment_exchange (a : Finset ι → E) (b : Finset ι → ℤ) :
    (∑ s, b s • newtonValue a s) = ∑ t, moment b t • a t := by
  classical
  simp only [newtonValue, moment, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : t ⊆ s <;> simp [h]

-- Taking good(v) to be ‖v‖² ≥ 1 gives the exact unrestricted cut test.
-- Only the empty Newton coordinate has a parity restriction. Coordinates
-- above the degree cutoff can be dropped because their a(t) are zero.
theorem all_odd_iff (a : Finset ι → E) (good : E → Prop) :
    (∀ b : Finset ι → ℤ, Odd (∑ s, b s) → good (∑ s, b s • newtonValue a s)) ↔
    (∀ c : Finset ι → ℤ, Odd (c ∅) → good (∑ t, c t • a t)) := by
  have empty (b : Finset ι → ℤ) : moment b ∅ = ∑ s, b s := by simp [moment]
  constructor
  · intro h c hc
    obtain ⟨b, rfl⟩ := moment_surjective c
    rw [empty] at hc
    rw [← moment_exchange]
    exact h b hc
  · intro h b hb
    rw [moment_exchange]
    exact h (moment b) (by rwa [empty])

end OddCutLattice
```
