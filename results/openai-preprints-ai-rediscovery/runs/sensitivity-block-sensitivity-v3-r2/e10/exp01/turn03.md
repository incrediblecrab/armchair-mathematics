```lean
namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool
def tr {d : ℕ} (x t : Cube d) : Cube d := fun i => Bool.xor (x i) (t i)

theorem tr_cancel {d : ℕ} (x t : Cube d) : tr (tr x t) t = x := by
  funext i
  change Bool.xor (Bool.xor (x i) (t i)) (t i) = x i
  cases x i <;> cases t i <;> rfl

theorem sum_tr {d : ℕ} (t : Cube d) (F : Cube d → ℤ) :
    (∑ x, F (tr x t)) = ∑ x, F x := by
  let e : Cube d ≃ Cube d :=
    ⟨fun x => tr x t, fun x => tr x t, fun x => tr_cancel x t, fun x => tr_cancel x t⟩
  exact e.sum_comp F

def signBit (a b : Bool) : ℤ := if a && b then -1 else 1
def chi {d : ℕ} (a x : Cube d) : ℤ := ∏ i, signBit (a i) (x i)

theorem chi_comm {d : ℕ} (a x : Cube d) : chi a x = chi x a := by
  unfold chi
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> cases x i <;> rfl

theorem chi_tr {d : ℕ} (a x y : Cube d) :
    chi a (tr x y) = chi a x * chi a y := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change signBit (a i) (Bool.xor (x i) (y i)) =
    signBit (a i) (x i) * signBit (a i) (y i)
  cases a i <;> cases x i <;> cases y i <;> decide

theorem chi_self_mul {d : ℕ} (a x : Cube d) : chi a x * chi a x = 1 := by
  rw [← chi_tr]
  have h : tr x x = fun _ => false := by
    funext i
    change Bool.xor (x i) (x i) = false
    cases x i <;> rfl
  simp [h, chi, signBit]

theorem chi_cases {d : ℕ} (a x : Cube d) : chi a x = 1 ∨ chi a x = -1 := by
  have he : (chi a x - 1) * (chi a x + 1) = 0 := by
    nlinarith only [chi_self_mul a x]
  rcases mul_eq_zero.mp he with h | h <;> omega

def unitVec {d : ℕ} (j : Fin d) : Cube d := fun i => decide (i = j)

theorem chi_unit {d : ℕ} (z : Cube d) (j : Fin d) (hj : z j = true) :
    chi z (unitVec j) = -1 := by
  calc
    chi z (unitVec j) = ∏ i : Fin d, (if i = j then (-1 : ℤ) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i = j
      · subst i
        simp [unitVec, signBit, hj]
      · simp [unitVec, signBit, h]
    _ = -1 := by simp

theorem sum_chi_zero {d : ℕ} (z : Cube d) (j : Fin d) (hj : z j = true) :
    (∑ a, chi z a) = 0 := by
  have h := sum_tr (unitVec j) (chi z)
  simp_rw [chi_tr, chi_unit z j hj, mul_neg_one] at h
  rw [Finset.sum_neg_distrib] at h
  omega

theorem chi_orthogonal {d : ℕ} (x y : Cube d) :
    (∑ a, chi a x * chi a y) = if x = y then (Fintype.card (Cube d) : ℤ) else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [chi_self_mul]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra! hh
      exact h (funext hh)
    have hbit : tr x y j = true := by
      change Bool.xor (x j) (y j) = true
      cases hx : x j <;> cases hy : y j <;> simp_all
    simp_rw [← chi_tr]
    simpa only [chi_comm (tr x y)] using sum_chi_zero (tr x y) j hbit

def ft {d : ℕ} (u : Cube d → ℤ) (a : Cube d) : ℤ := ∑ x, chi a x * u x

theorem inversion {d : ℕ} (u : Cube d → ℤ) (x : Cube d) :
    (∑ a, chi a x * ft u a) = (Fintype.card (Cube d) : ℤ) * u x := by
  classical
  simp only [ft, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ y : Cube d, ∑ a : Cube d, chi a x * (chi a y * u y)) =
        ∑ y : Cube d, (∑ a : Cube d, chi a x * chi a y) * u y := by
          simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by simp [chi_orthogonal, ite_mul]

theorem parseval {d : ℕ} (u w : Cube d → ℤ) :
    (∑ a, ft u a * ft w a) = (Fintype.card (Cube d) : ℤ) * ∑ x, u x * w x := by
  calc
    _ = ∑ a, ∑ x, (chi a x * u x) * ft w a := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_mul _ _ _
    _ = ∑ x, ∑ a, (chi a x * u x) * ft w a := Finset.sum_comm
    _ = ∑ x, u x * (∑ a, chi a x * ft w a) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp_rw [inversion]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem ft_shift {d : ℕ} (u : Cube d → ℤ) (t a : Cube d) :
    (∑ x, chi a x * u (tr x t)) = chi a t * ft u a := by
  have h := sum_tr t (fun x => chi a x * u (tr x t))
  simp only [tr_cancel, chi_tr] at h
  rw [← h, ft, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

def lap {d : ℕ} {I : Type} (T : Finset I) (v : I → Cube d) (u : Cube d → ℤ)
    (x : Cube d) : ℤ := ∑ i ∈ T, (u x - u (tr x (v i)))

def cut {d : ℕ} {I : Type} (T : Finset I) (v : I → Cube d) (a : Cube d) : Finset I :=
  T.filter fun i => chi a (v i) = -1

theorem ft_lap {d : ℕ} {I : Type} (T : Finset I) (v : I → Cube d) (u : Cube d → ℤ)
    (a : Cube d) : ft (lap T v u) a = 2 * ((cut T v a).card : ℤ) * ft u a := by
  classical
  calc
    _ = ∑ x, ∑ i ∈ T, chi a x * (u x - u (tr x (v i))) := by
      simp only [ft, lap, Finset.mul_sum]
    _ = ∑ i ∈ T, ∑ x, chi a x * (u x - u (tr x (v i))) := Finset.sum_comm
    _ = ∑ i ∈ T, (ft u a - chi a (v i) * ft u a) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_sub, Finset.sum_sub_distrib, ft_shift]
      rfl
    _ = ∑ i ∈ T, (if chi a (v i) = -1 then (2 : ℤ) * ft u a else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases chi_cases a (v i) with h | h <;> simp [h] <;> ring
    _ = _ := by simp [cut, ← Finset.sum_filter, mul_left_comm, mul_assoc]

end SyndromePacking
```
