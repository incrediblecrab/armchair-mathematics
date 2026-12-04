```lean
namespace SyndromePacking

def boundary {d : ℕ} (g : Cube d → Bool) (m : Cube d → ℕ) (z : Cube d) : ℕ :=
  ∑ v, if g (tr z v) ≠ g z then m v else 0

def overlap {d : ℕ} (m : Cube d → ℕ) (t : Cube d) : ℕ :=
  ∑ v, min (m v) (m (tr v t))

theorem tr_common_neighbor {d : ℕ} (z v t : Cube d) :
    tr (tr z t) (tr v t) = tr z v := by
  funext i
  change Bool.xor (Bool.xor (z i) (t i)) (Bool.xor (v i) (t i)) =
    Bool.xor (z i) (v i)
  cases z i <;> cases v i <;> cases t i <;> rfl

theorem sum_tr_nat {d : ℕ} (t : Cube d) (F : Cube d → ℕ) :
    (∑ x, F (tr x t)) = ∑ x, F x := by
  let e : Cube d ≃ Cube d :=
    ⟨fun x => tr x t, fun x => tr x t, fun x => tr_cancel x t, fun x => tr_cancel x t⟩
  exact e.sum_comp F

theorem overlap_le_boundary_add {d : ℕ} (g : Cube d → Bool) (m : Cube d → ℕ)
    (z t : Cube d) (ht : g z ≠ g (tr z t)) :
    overlap m t ≤ boundary g m z + boundary g m (tr z t) := by
  classical
  let F : Cube d → ℕ := fun w =>
    if g (tr (tr z t) w) ≠ g (tr z t) then m w else 0
  change (∑ v, min (m v) (m (tr v t))) ≤
    (∑ v, if g (tr z v) ≠ g z then m v else 0) + ∑ w, F w
  rw [← sum_tr_nat t F, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  dsimp only [F]
  rw [tr_common_neighbor]
  by_cases hv : g (tr z v) = g z
  · simp [hv, ht, min_le_right]
  · simp only [hv, ne_eq, not_false_eq_true, if_true]
    exact (min_le_left _ _).trans (Nat.le_add_right _ _)

theorem overlap_le_twice {d : ℕ} (g : Cube d → Bool) (m : Cube d → ℕ)
    (s : ℕ) (hs : ∀ z, boundary g m z ≤ s) (t : Cube d)
    (ht : ∃ z, g z ≠ g (tr z t)) : overlap m t ≤ 2*s := by
  obtain ⟨z, hz⟩ := ht
  have h := overlap_le_boundary_add g m z t hz
  have h₁ := hs z
  have h₂ := hs (tr z t)
  omega

end SyndromePacking
```
