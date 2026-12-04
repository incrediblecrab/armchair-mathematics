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
    _ ≤ 2 * (u * (Fintype.card (I → Bool) * v)) := Nat.mul_le_mul_left 2 agg
    _ = _ := by ring

theorem score_bound (f : (I → Bool) → Bool) (c : I → ℕ) (k u v : ℕ)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ u)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ v)
    (low : ∀ i, c i * Fintype.card (I → Bool) ≤ k * weight f i) :
    (u+v) * (∑ i, c i) ≤ 2*u*v*k := by
  classical
  let N := Fintype.card (I → Bool)
  have lower : (∑ i, c i) * N ≤ k * (∑ i, weight f i) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => low i
  have bound : ((u+v) * (∑ i, c i)) * N ≤ (2*u*v*k) * N := by
    calc
      _ = (u+v) * ((∑ i, c i) * N) := by ring
      _ ≤ (u+v) * (k * (∑ i, weight f i)) := Nat.mul_le_mul_left _ lower
      _ = k * ((u+v) * (∑ i, weight f i)) := by ring
      _ ≤ k * (2*u*v*N) := Nat.mul_le_mul_left k (two_sided f u v h₀ h₁)
      _ = _ := by ring
  by_contra! bad
  exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_right bad (show 0 < N from Fintype.card_pos))

-- With k=16, u=2, v=4 this gives 2n+|E| ≤ 42; with
-- k=8, u=2, v=3 it gives 2n+|E| ≤ 19. E counts nonminimum directions.
theorem gap_budget (f : (I → Bool) → Bool) (E : Finset I) (k u v : ℕ)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ u)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ v)
    (low : ∀ i : I, (2 + (if i ∈ E then 1 else 0)) * Fintype.card (I → Bool)
      ≤ k * weight f i) :
    (u+v) * (2 * Fintype.card I + E.card) ≤ 2*u*v*k := by
  classical
  have e : Finset.univ.filter (fun i : I => i ∈ E) = E := by ext i; simp
  have count : (∑ i : I, if i ∈ E then (1 : ℕ) else 0) = E.card := by
    rw [← Finset.sum_filter, e] <;> simp
  have H := score_bound f (fun i => 2 + (if i ∈ E then 1 else 0)) k u v h₀ h₁ low
  simpa only [Finset.sum_add_distrib, count, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.mul_comm (Fintype.card I) 2] using H

theorem quartic_pivot (f : (I → Bool) → Bool) (hn : 15 ≤ Fintype.card I)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ 2)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ 4) :
    ∃ i, 16 * weight f i < 3 * Fintype.card (I → Bool) := by
  classical
  by_contra! bad
  have H := score_bound f (fun _ => 3) 16 2 4 h₀ h₁ bad
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at H
  omega

theorem cubic_pivot (f : (I → Bool) → Bool) (hn : 7 ≤ Fintype.card I)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ 2)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ 3) :
    ∃ i, 8 * weight f i < 3 * Fintype.card (I → Bool) := by
  classical
  by_contra! bad
  have H := score_bound f (fun _ => 3) 8 2 3 h₀ h₁ bad
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at H
  omega

end AsymmetricInfluence
```
