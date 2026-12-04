```lean
namespace FractionalSeed

def comp {I K : Type} (g : (I → Bool) → Bool) (f : (K → Bool) → Bool)
    (x : I × K → Bool) : Bool := g (fun i => f (fun k => x (i,k)))

noncomputable def dirs {I : Type} [Fintype I] (g : (I → Bool) → Bool)
    (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

def Budget {I : Type} [Fintype I] (g : (I → Bool) → Bool)
    (w : Bool → ℝ) (L : ℝ) : Prop :=
  ∀ x, (∑ i ∈ dirs g x, w (x i)) ≤ L * w (g x)

theorem comp_active {I K : Type} (g : (I → Bool) → Bool)
    (f : (K → Bool) → Bool) (x : I × K → Bool) (i : I) (k : K) :
    comp g f (flip x {(i,k)}) ≠ comp g f x ↔
      g (flip (fun j => f (fun a => x (j,a))) {i}) ≠ comp g f x ∧
      f (flip (fun a => x (i,a)) {k}) ≠ f (fun a => x (i,a)) := by
  classical
  let row (j : I) := fun a : K => x (j,a)
  let y (j : I) := f (row j)
  let z (j : I) := f (fun a => flip x {(i,k)} (j,a))
  have hr : (fun a => flip x {(i,k)} (i,a)) = flip (row i) {k} := by
    funext a
    by_cases ha : a = k
    · subst a
      simp [flip, row]
    · simp [flip, row, ha]
  have ho (j : I) (hj : j ≠ i) : (fun a => flip x {(i,k)} (j,a)) = row j := by
    funext a
    simp [flip, row, hj]
  change g z ≠ g y ↔ g (flip y {i}) ≠ g y ∧ f (flip (row i) {k}) ≠ f (row i)
  by_cases h : f (flip (row i) {k}) = f (row i)
  · have hz : z = y := by
      funext j
      by_cases hj : j = i
      · subst j
        exact (congrArg f hr).trans h
      · exact congrArg f (ho j hj)
    simp [hz, h]
  · have neg_of_ne (a b : Bool) (hab : a ≠ b) : a = !b := by
      cases a <;> cases b <;> simp_all
    have hz : z = flip y {i} := by
      funext j
      by_cases hj : j = i
      · subst j
        calc
          z i = f (flip (row i) {k}) := congrArg f hr
          _ = !(y i) := neg_of_ne _ _ h
          _ = flip y {i} i := by simp [flip]
      · calc
          z j = y j := congrArg f (ho j hj)
          _ = flip y {i} j := by simp [flip, hj]
    simp [hz, h]

theorem comp_count {I K : Type} [Fintype I] [Fintype K]
    (g : (I → Bool) → Bool) (f : (K → Bool) → Bool) (x : I × K → Bool) :
    sensitivityAt (comp g f) x =
      ∑ i ∈ dirs g (fun j => f (fun a => x (j,a))), sensitivityAt f (fun a => x (i,a)) := by
  classical
  let row (i : I) := fun a : K => x (i,a)
  let y (i : I) := f (row i)
  have he (i : I) (k : K) :
      comp g f (flip x {(i,k)}) ≠ comp g f x ↔
        g (flip y {i}) ≠ g y ∧ f (flip (row i) {k}) ≠ f (row i) :=
    comp_active g f x i k
  change sensitivityAt (comp g f) x = ∑ i ∈ dirs g y, sensitivityAt f (row i)
  simp only [sensitivityAt, dirs, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : g (flip y {i}) ≠ g y
  · simp [he, h]
  · simp [he, h]

theorem bound_step {I K : Type} [Fintype I] [Fintype K]
    {g : (I → Bool) → Bool} {f : (K → Bool) → Bool}
    {w : Bool → ℝ} {M L : ℝ} (hM : 0 ≤ M) (hg : Budget g w L)
    (hf : ∀ a, (sensitivityAt f a : ℝ) ≤ M * w (f a)) (x : I × K → Bool) :
    (sensitivityAt (comp g f) x : ℝ) ≤ (M * L) * w (comp g f x) := by
  classical
  let row (i : I) := fun k : K => x (i,k)
  let y (i : I) := f (row i)
  calc
    (sensitivityAt (comp g f) x : ℝ) =
        ∑ i ∈ dirs g y, (sensitivityAt f (row i) : ℝ) := by
          rw [comp_count, Nat.cast_sum]
    _ ≤ ∑ i ∈ dirs g y, M * w (y i) := Finset.sum_le_sum fun i _ => hf (row i)
    _ = M * ∑ i ∈ dirs g y, w (y i) := (Finset.mul_sum ..).symm
    _ ≤ M * (L * w (g y)) := mul_le_mul_of_nonneg_left (hg y) hM
    _ = (M * L) * w (comp g f x) := (mul_assoc ..).symm

end FractionalSeed
```
