```lean
namespace TriplePins

abbrev I := Fin 33
def grp (i : I) := i.val / 3
def mates (i : I) : Finset I := Finset.univ.filter fun j => grp j = grp i ∧ j ≠ i
def outside (i : I) : Finset I := Finset.univ.filter fun j => grp j ≠ grp i
def third (i j : I) : Finset I := Finset.univ.filter fun k => grp k ≠ grp i ∧ grp k ≠ grp j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sizes : (∀ i, (mates i).card = 2 ∧ (outside i).card = 30) ∧
    (∀ i j, grp i ≠ grp j → (third i j).card = 27) := by decide

def tot (F : I → I → I → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ outside i, ∑ k ∈ third i j, F i j k

def wt (F : I → I → I → ℕ) (i j k : I) : ℕ :=
  if grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j then F i j k else 0

theorem tot_full (F : I → I → I → ℕ) :
    tot F = ∑ i, ∑ j, ∑ k, wt F i j k := by
  unfold tot
  apply Finset.sum_congr rfl
  intro i _
  rw [outside, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : grp j = grp i
  · simp [wt, h]
  · simp only [h, not_false_eq_true, if_true, third, Finset.sum_filter, wt, true_and]

theorem tot_rot (F : I → I → I → ℕ) :
    tot (fun i j k => F j k i) = tot F := by
  have shift (i j k : I) : wt (fun a b c => F b c a) i j k = wt F j k i := by
    have H : (grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j) ↔
        (grp k ≠ grp j ∧ grp i ≠ grp j ∧ grp i ≠ grp k) := by grind
    simp only [wt, H]
  simp only [tot_full, shift]
  calc
    _ = ∑ j : I, ∑ i : I, ∑ k : I, wt F j k i := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem tot_const (a : ℕ) : tot (fun _ _ _ => a) = 26730 * a := by
  unfold tot
  calc
    _ = ∑ i : I, ∑ _j ∈ outside i, 27 * a := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      simp [sizes.2 i j (Ne.symm h)]
    _ = _ := by
      have h30 (i : I) := (sizes.1 i).2
      simp [h30, Nat.mul_assoc]

theorem tot_add (F G : I → I → I → ℕ) :
    tot (fun i j k => F i j k + G i j k) = tot F + tot G := by
  simp [tot, Finset.sum_add_distrib]

theorem tot_scale (a : ℕ) (F : I → I → I → ℕ) :
    tot (fun i j k => a * F i j k) = a * tot F := by
  simp [tot, Finset.mul_sum]

theorem tot_le {F G : I → I → I → ℕ}
    (h : ∀ i j k, grp j ≠ grp i → grp k ≠ grp i → grp k ≠ grp j → F i j k ≤ G i j k) :
    tot F ≤ tot G := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro k hk
  exact h i j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2.1
    (Finset.mem_filter.mp hk).2.2

end TriplePins
```
