```lean
namespace PairCount

variable {I : Type} [Fintype I]

noncomputable def singles (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem mem_singles (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ singles f x ↔ f (flip x {i}) ≠ f x := by
  classical
  simp [singles]

noncomputable def edge (f : (I → Bool) → Bool) (y : I → Bool) (j : I) : ℕ :=
  if f (flip y {j}) ≠ f y then 1 else 0

theorem row (f : (I → Bool) → Bool) (y : I → Bool) :
    (∑ j, edge f y j) = sensitivityAt f y := by
  classical
  rw [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

theorem row_two (f : (I → Bool) → Bool) (y : I → Bool)
    (A B : Finset I) (hd : Disjoint A B) :
    (∑ j ∈ A, edge f y j) + (∑ j ∈ B, edge f y j) ≤ sensitivityAt f y := by
  classical
  rw [← Finset.sum_union hd, ← row]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem flip_swap (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

theorem flip_back (x : I → Bool) (i : I) : flip (flip x {i}) {i} = x := by
  classical
  funext k
  by_cases h : k = i <;> simp [flip, h]

-- On neutral coordinates T this counts each sensitive pair in T twice.
noncomputable def twicePairs (f : (I → Bool) → Bool) (x : I → Bool) (T : Finset I) : ℕ :=
  ∑ i ∈ T, ∑ j ∈ T, edge f (flip x {i}) j

theorem pair_bound (f : (I → Bool) → Bool) (x : I → Bool) (hx : f x = false)
    (T : Finset I) (hd : Disjoint T (singles f x)) (u v : ℕ)
    (hu : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (hv : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    twicePairs f x T ≤ T.card * (u - (singles f x).card) + (singles f x).card * (v-1) := by
  classical
  let S := singles f x
  change _ ≤ T.card * (u - S.card) + S.card * (v-1)
  have no (i : I) (hi : i ∈ T) : f (flip x {i}) = false := by
    by_contra h
    exact Finset.disjoint_left.mp hd hi ((mem_singles f x i).2 (by simpa only [hx] using h))
  have yes (j : I) (hj : j ∈ S) : f (flip x {j}) = true := by
    have hh := (mem_singles f x j).1 hj
    cases e : f (flip x {j}) with
    | false => exact False.elim (hh (e.trans hx.symm))
    | true => rfl
  have rowi (i : I) (hi : i ∈ T) :
      (∑ j ∈ T, edge f (flip x {i}) j) + (∑ j ∈ S, edge f (flip x {i}) j) ≤ u :=
    (row_two f _ T S hd).trans (hu _ (no i hi))
  have rowj (j : I) (hj : j ∈ S) : (∑ i ∈ T, edge f (flip x {j}) i) ≤ v-1 := by
    have nj : j ∉ T := fun ht => Finset.disjoint_left.mp hd ht hj
    have dj : Disjoint T {j} := by simpa using nj
    have b := (row_two f (flip x {j}) T {j} dj).trans (hv _ (yes j hj))
    have back : edge f (flip x {j}) j = 1 := by simp [edge, flip_back, yes j hj, hx]
    simp only [Finset.sum_singleton, back] at b
    omega
  have rect :
      (∑ i ∈ T, ∑ j ∈ S, edge f (flip x {i}) j) +
      (∑ j ∈ S, ∑ i ∈ T, edge f (flip x {j}) i) = T.card * S.card := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ T, ∑ j ∈ S, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        unfold edge
        rw [flip_swap x {i} {j}, no i hi, yes j hj]
        cases f (flip (flip x {j}) {i}) <;> decide
      _ = _ := by simp
  have fs := Finset.sum_le_sum (s := T) (fun i hi => rowi i hi)
  have gs := Finset.sum_le_sum (s := S) (fun j hj => rowj j hj)
  rw [Finset.sum_add_distrib] at fs
  simp only [Finset.sum_const, nsmul_eq_mul] at fs gs
  have ha : S.card ≤ u := hu x hx
  have split : T.card * (u - S.card) + T.card * S.card = T.card * u := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ha]
  unfold twicePairs
  omega

end PairCount
```
