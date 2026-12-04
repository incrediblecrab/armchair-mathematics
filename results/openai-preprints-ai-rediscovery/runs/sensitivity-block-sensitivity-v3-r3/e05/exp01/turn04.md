```lean
namespace WidthFiber

noncomputable def profile {b k : ℕ} (w : Fin k → Fin b) (i : Fin b) : Fin (k+1) :=
  ⟨(Finset.univ.filter fun j => w j = i).card, by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun j => w j = i) (Finset.univ : Finset (Fin k)))
    simpa using Nat.lt_succ_of_le h⟩

theorem product_profile {b k : ℕ} (u : Fin b → ℕ) (w : Fin k → Fin b) :
    (∏ j, u (w j)) = ∏ i, u i ^ (profile w i).val := by
  classical
  calc
    (∏ j, u (w j)) = ∏ j, ∏ i : Fin b, if w j = i then u i else 1 := by simp
    _ = ∏ i : Fin b, ∏ j : Fin k, if w j = i then u i else 1 :=
      Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_filter]
      simp [profile]

theorem common_width {b k : ℕ} (u : Fin b → ℕ) :
    ∃ (d : ℕ) (W : Finset (Fin k → Fin b)),
      b^k ≤ W.card * (k+1)^b ∧ ∀ w ∈ W, (∏ j, u (w j)) = d := by
  classical
  let fiber (p : Fin b → Fin (k+1)) :=
    (Finset.univ : Finset (Fin k → Fin b)).filter fun w => profile w = p
  let mass (p : Fin b → Fin (k+1)) := (fiber p).card
  have total : (∑ p, mass p) = b^k := by
    simp only [mass, fiber, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin b → Fin (k+1))) mass Finset.univ_nonempty
  refine ⟨∏ i, u i ^ (p i).val, fiber p, ?_, ?_⟩
  · have h := Finset.sum_le_sum hp
    rw [total] at h
    simpa [mass, Nat.mul_comm] using h
  · intro w hw
    have e : profile w = p := (Finset.mem_filter.mp hw).2
    rw [product_profile, e]

end WidthFiber
```
