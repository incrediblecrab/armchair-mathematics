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

end SyndromePacking
```
