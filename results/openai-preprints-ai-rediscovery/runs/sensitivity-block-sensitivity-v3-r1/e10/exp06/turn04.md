```lean
namespace ClassCharge

noncomputable def fiber {I J : Type} (U : Finset I) (label : I → J) (t : J) :
    Finset I := U.filter fun i => label i = t

noncomputable def row {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : K → Finset I) (i : I) : Finset K :=
  Finset.univ.filter fun k => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))

theorem sum_fibers {I J : Type} [Fintype J] (U : Finset I) (label : I → J)
    (g : I → ℕ) : (∑ t, ∑ i ∈ fiber U label t, g i) = ∑ i ∈ U, g i := by
  classical
  simp only [fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem row_capacity {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I) (U : Finset I) :
    (∑ i ∈ U, (row f x W i).card) ≤ Fintype.card K * sensitivity f := by
  classical
  let e (i : I) (k : K) := f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))
  calc
    _ = ∑ i ∈ U, ∑ k, (if e i k then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      change (Finset.univ.filter (e i)).card = _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ k, ∑ i ∈ U, (if e i k then 1 else 0 : ℕ) := Finset.sum_comm
    _ ≤ ∑ _k : K, sensitivity f := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ = (U.filter fun i => e i k).card := by simp
        _ ≤ sensitivityAt f (flip x (W k)) := by
          apply Finset.card_le_card
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
    _ = _ := by simp

def coeff (single : Bool) : ℕ := if single then 1 else 2

private theorem account (r : ℕ) (b : Bool) :
    2*r + coeff b*r*(r-1) = r*(coeff b*r) + (if b then r else 0) := by
  cases b <;> cases r <;> simp [coeff] <;> ring

theorem budget {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (U : Finset I) (label : I → J) (r : J → ℕ) (single : J → Bool)
    (size : ∀ t, (fiber U label t).card = r t)
    (hrow : ∀ i ∈ U, coeff (single (label i)) * r (label i) ≤ (row f x W i).card) :
    2*(∑ t, r t) + (∑ t, coeff (single t)*r t*(r t-1)) ≤
      Fintype.card K * sensitivity f + ∑ t, (if single t then r t else 0) := by
  classical
  have cap : (∑ t, r t * (coeff (single t) * r t)) ≤ Fintype.card K * sensitivity f := by
    calc
      _ = ∑ t, ∑ _i ∈ fiber U label t, coeff (single t) * r t := by simp [size]
      _ ≤ ∑ t, ∑ i ∈ fiber U label t, (row f x W i).card := by
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro i hi
        have h : i ∈ U ∧ label i = t := Finset.mem_filter.mp hi
        simpa only [h.2] using hrow i h.1
      _ = ∑ i ∈ U, (row f x W i).card := sum_fibers U label _
      _ ≤ _ := row_capacity f x W U
  calc
    _ = ∑ t, (2*r t + coeff (single t)*r t*(r t-1)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ t, (r t*(coeff (single t)*r t) + (if single t then r t else 0)) := by
      exact Finset.sum_congr rfl fun t _ => account (r t) (single t)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add_right cap _

private theorem duplicate_price (r : ℕ) (b : Bool) :
    4*(r-1) ≤ coeff b*r*(r-1) + 2*(if b then r/2 else 0) := by
  cases b with
  | false =>
    simp only [coeff, Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero]
    by_cases h : 2 ≤ r
    · exact Nat.mul_le_mul_right (r-1) (by omega)
    · have h' : r ≤ 1 := by omega
      interval_cases r <;> decide
  | true =>
    simp only [coeff, if_true, Nat.one_mul]
    by_cases h : 4 ≤ r
    · have := Nat.mul_le_mul_right (r-1) h
      omega
    · have h' : r ≤ 3 := by omega
      interval_cases r <;> decide

theorem four_duplicates {J : Type} [Fintype J] (r : J → ℕ) (single : J → Bool)
    (a : ℕ) (ha : a ≤ 5) (hs : (∑ t, if single t then r t else 0) = a)
    (hcost : (∑ t, coeff (single t)*r t*(r t-1)) ≤ 10+a) :
    (∑ t, (r t-1)) ≤ 4 := by
  classical
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset J))
    (fun t _ => duplicate_price (r t) (single t))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have half : 2*(∑ t, if single t then r t/2 else 0) ≤ a := by
    rw [Finset.mul_sum, ← hs]
    apply Finset.sum_le_sum
    intro t _
    cases single t <;> simp <;> omega
  omega

theorem cheap_rank {J R : Type} [Fintype J] [Fintype R]
    (r : J → ℕ) (sig : J → Finset R) (sep : Function.Injective sig)
    (nz : ∀ t, (sig t).Nonempty)
    (cheap : ∀ j, (∑ t, if j ∈ sig t then r t else 0) ≤ 5)
    (total : (∑ t, r t) = 60) (dup : (∑ t, (r t - 1)) ≤ 4) :
    20 ≤ Fintype.card R := by
  classical
  let S := Finset.univ.filter fun t => (sig t).card = 1
  have src (t : ↥S) : ∃ j, sig t.val = {j} :=
    Finset.card_eq_one.mp (Finset.mem_filter.mp t.property).2
  choose pos hpos using src
  have inj : Function.Injective pos := by
    intro t u h
    apply Subtype.ext
    apply sep
    rw [hpos t, hpos u, h]
  have small : S.card ≤ Fintype.card R := by
    simpa using Fintype.card_le_of_injective pos inj
  have inc : (∑ t, (sig t).card * r t) ≤ Fintype.card R * 5 := by
    calc
      _ = ∑ t, ∑ j : R, if j ∈ sig t then r t else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.sum_filter]
        simp [nsmul_eq_mul]
      _ = ∑ j : R, ∑ t, if j ∈ sig t then r t else 0 := Finset.sum_comm
      _ ≤ ∑ _j : R, 5 := Finset.sum_le_sum fun j _ => cheap j
      _ = _ := by simp
  have local_bound (t : J) :
      2 * r t ≤ (sig t).card * r t + (if t ∈ S then 1 else 0) + (r t - 1) := by
    by_cases h : t ∈ S
    · have one := (Finset.mem_filter.mp h).2
      rw [one, Nat.one_mul, if_pos h]
      omega
    · have ne : (sig t).card ≠ 1 := fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
      have := Finset.card_pos.mpr (nz t)
      have m := Nat.mul_le_mul_right (r t) (show 2 ≤ (sig t).card by omega)
      omega
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun t _ => local_bound t)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, total] at h
  have count : (∑ t : J, if t ∈ S then 1 else 0 : ℕ) = S.card := by simp
  rw [count] at h
  omega

end ClassCharge
```
