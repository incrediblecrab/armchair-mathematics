```lean
namespace AsymmetricInfluence

variable {I : Type} [Fintype I]

noncomputable def edge (f : (I → Bool) → Bool) (x : I → Bool) (i : I) : ℕ :=
  if f (flip x {i}) ≠ f x then 1 else 0

noncomputable def weight (f : (I → Bool) → Bool) (i : I) : ℕ :=
  ∑ x, edge f x i

private noncomputable def pay (f : (I → Bool) → Bool) (b : Bool) (x : I → Bool) : ℕ :=
  if f x = b then sensitivityAt f x else 0

private noncomputable def part (f : (I → Bool) → Bool) (b : Bool)
    (x : I → Bool) (i : I) : ℕ :=
  if f x = b then edge f x i else 0

private theorem row (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i, edge f x i) = sensitivityAt f x := by
  classical
  unfold edge sensitivityAt
  rw [← Finset.sum_filter]
  simp

private theorem twice (x : I → Bool) (i : I) : flip (flip x {i}) {i} = x := by
  classical
  funext k
  by_cases e : k = i <;> simp [flip, e]

private noncomputable def rev (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x {i}
  invFun x := flip x {i}
  left_inv x := twice x i
  right_inv x := twice x i

private theorem balance (f : (I → Bool) → Bool) :
    (∑ x, pay f false x) = ∑ x, pay f true x := by
  classical
  have count (b : Bool) : (∑ x, pay f b x) = ∑ i, ∑ x, part f b x i := by
    calc
      _ = ∑ x, ∑ i, part f b x i := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : f x = b <;> simp [pay, part, hx, row]
      _ = _ := Finset.sum_comm
  rw [count false, count true]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ x, part f false (flip x {i}) i :=
      ((rev i).sum_comp (fun x => part f false x i)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      unfold part edge
      rw [twice]
      cases hx : f x <;> cases hy : f (flip x {i}) <;> simp

theorem two_sided (f : (I → Bool) → Bool) (u v : ℕ)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ u)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ v) :
    (u+v) * (∑ i, weight f i) ≤ 2*u*v*Fintype.card (I → Bool) := by
  classical
  have total : (∑ i, weight f i) = (∑ x, pay f false x) + ∑ x, pay f true x := by
    unfold weight
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [row]
    cases hx : f x <;> simp [pay, hx]
  have local_bound (x : I → Bool) :
      v * pay f false x + u * pay f true x ≤ u*v := by
    cases hx : f x with
    | false => simpa [pay, hx, Nat.mul_comm] using Nat.mul_le_mul_left v (h₀ x hx)
    | true => simpa [pay, hx] using Nat.mul_le_mul_left u (h₁ x hx)
  have agg := Finset.sum_le_sum (s := (Finset.univ : Finset (I → Bool)))
    (fun x _ => local_bound x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at agg
  calc
    _ = 2 * (v * (∑ x, pay f false x) + u * (∑ x, pay f true x)) := by
      rw [total, balance f]
      ring
    _ ≤ 2 * (Fintype.card (I → Bool) * (u*v)) := Nat.mul_le_mul_left 2 agg
    _ = _ := by ring

-- No degree or symmetry assumption here. After deleting inactive bits,
-- the cubic derivative weight gap makes the first direction regular;
-- the quadratic derivative gap does the same for the second.
theorem quartic_pivot (f : (I → Bool) → Bool) (hn : 15 ≤ Fintype.card I)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ 2)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ 4) :
    ∃ i, 16 * weight f i < 3 * Fintype.card (I → Bool) := by
  classical
  by_contra! bad
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => bad i)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum] at H
  have D := Nat.mul_le_mul_right (3 * Fintype.card (I → Bool)) hn
  have U := two_sided f 2 4 h₀ h₁
  have pos : 0 < Fintype.card (I → Bool) := Fintype.card_pos
  omega

theorem cubic_pivot (f : (I → Bool) → Bool) (hn : 7 ≤ Fintype.card I)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ 2)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ 3) :
    ∃ i, 8 * weight f i < 3 * Fintype.card (I → Bool) := by
  classical
  by_contra! bad
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => bad i)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum] at H
  have D := Nat.mul_le_mul_right (3 * Fintype.card (I → Bool)) hn
  have U := two_sided f 2 3 h₀ h₁
  have pos : 0 < Fintype.card (I → Bool) := Fintype.card_pos
  omega

end AsymmetricInfluence
```
