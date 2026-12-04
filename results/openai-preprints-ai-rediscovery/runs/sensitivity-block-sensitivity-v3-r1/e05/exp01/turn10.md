```lean
namespace SyndromeCut
noncomputable section

variable {I : Type} [Fintype I]

def shift (a x : I → Bool) : I → Bool := fun i => Bool.xor (a i) (x i)

def shiftEquiv (a : I → Bool) : Equiv.Perm (I → Bool) where
  toFun := shift a
  invFun := shift a
  left_inv x := by
    funext i
    change Bool.xor (a i) (Bool.xor (a i) (x i)) = x i
    cases a i <;> cases x i <;> rfl
  right_inv x := by
    funext i
    change Bool.xor (a i) (Bool.xor (a i) (x i)) = x i
    cases a i <;> cases x i <;> rfl

def signBit (b x : Bool) : ℝ := if b && x then -1 else 1

def chi (b x : I → Bool) : ℝ := ∏ i, signBit (b i) (x i)

theorem chi_shift_right (b a x : I → Bool) :
    chi b (shift a x) = chi b a * chi b x := by
  classical
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change signBit (b i) (Bool.xor (a i) (x i)) =
    signBit (b i) (a i) * signBit (b i) (x i)
  cases b i <;> cases a i <;> cases x i <;> norm_num [signBit]

theorem chi_comm (b x : I → Bool) : chi b x = chi x b := by
  classical
  apply Finset.prod_congr rfl
  intro i _
  cases b i <;> cases x i <;> rfl

theorem chi_shift_left (a b x : I → Bool) :
    chi (shift a b) x = chi a x * chi b x := by
  rw [chi_comm (shift a b) x, chi_shift_right, chi_comm x a, chi_comm x b]

def unitWord (i : I) : I → Bool := by
  classical
  exact fun j => decide (j = i)

theorem chi_unit (i : I) (x : I → Bool) :
    chi (unitWord i) x = if x i then -1 else 1 := by
  classical
  unfold chi
  rw [Finset.prod_eq_single i]
  · simp [unitWord, signBit]
  · intro j _ hji
    simp [unitWord, signBit, hji]
  · simp

theorem chi_sum (x : I → Bool) :
    (∑ b : I → Bool, chi b x) =
      if x = (fun _ => false) then (Fintype.card (I → Bool) : ℝ) else 0 := by
  classical
  by_cases hx : x = (fun _ => false)
  · subst x
    simp [chi, signBit]
  simp only [hx, if_false]
  obtain ⟨i, hi⟩ : ∃ i, x i = true := by
    by_contra hn
    apply hx
    funext j
    exact Bool.eq_false_iff.mpr (fun hj => hn ⟨j,hj⟩)
  have h := Equiv.sum_comp (shiftEquiv (unitWord i)) (fun b => chi b x)
  change (∑ b, chi (shift (unitWord i) b) x) = ∑ b, chi b x at h
  simp [chi_shift_left, chi_unit, hi] at h
  linarith

theorem chi_kernel (x z : I → Bool) :
    (∑ b : I → Bool, chi b x * chi b z) =
      if x = z then (Fintype.card (I → Bool) : ℝ) else 0 := by
  classical
  simp_rw [← chi_shift_right]
  rw [chi_sum]
  have h : shift x z = (fun _ => false) ↔ x = z := by
    constructor
    · intro he
      funext i
      have hi := congrFun he i
      change Bool.xor (x i) (z i) = false at hi
      simpa using hi
    · rintro rfl
      funext i
      change Bool.xor (x i) (x i) = false
      cases x i <;> rfl
  simp only [h]

def hat (f : (I → Bool) → ℝ) (b : I → Bool) : ℝ := ∑ x, f x * chi b x

theorem inversion (f : (I → Bool) → ℝ) (z : I → Bool) :
    ∑ b, hat f b * chi b z = Fintype.card (I → Bool) * f z := by
  classical
  unfold hat
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, chi_kernel]
  simp [mul_comm]

theorem parseval (f h : (I → Bool) → ℝ) :
    ∑ b, hat f b * hat h b = Fintype.card (I → Bool) * ∑ z, f z * h z := by
  classical
  conv_lhs => arg 2; ext b; rw [hat h, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have term (b : I → Bool) :
      hat f b * (h z * chi b z) = (hat f b * chi b z) * h z := by ring
  simp_rw [term]
  rw [← Finset.sum_mul, inversion, mul_assoc]

theorem autocorr (f : (I → Bool) → ℝ) (a : I → Bool) :
    ∑ b, chi b a * (hat f b)^2 =
      Fintype.card (I → Bool) * ∑ z, f z * f (shift a z) := by
  classical
  have tr (b : I → Bool) : hat (fun z => f (shift a z)) b = chi b a * hat f b := by
    have e := Equiv.sum_comp (shiftEquiv a) (fun z => f (shift a z) * chi b z)
    change (∑ z, f (shift a (shift a z)) * chi b (shift a z)) =
      hat (fun z => f (shift a z)) b at e
    rw [← e, hat, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have inv : shift a (shift a z) = z := (shiftEquiv a).left_inv z
    rw [inv, chi_shift_right]
    ring
  rw [← parseval]
  apply Finset.sum_congr rfl
  intro b _
  rw [tr]
  ring

end
end SyndromeCut
```
