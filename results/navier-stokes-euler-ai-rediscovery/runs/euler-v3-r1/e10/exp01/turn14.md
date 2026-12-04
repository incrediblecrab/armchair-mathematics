```lean
namespace ShellGreen

-- s = log(radius); F(s) is radius² times the degree-j source of -Δp.
theorem full_pressure_mode {a b t j : ℝ} {p v F : ℝ → ℝ}
    (ht : t ∈ Icc a b) (cF : ContinuousOn F (Icc a b))
    (dp : ∀ s ∈ Icc a b, HasDerivAt p (v s) s)
    (dv : ∀ s ∈ Icc a b, HasDerivAt v
      (j * (j + 1) * p s - v s - F s) s)
    (regular_inside : v a = j * p a)
    (decaying_outside : v b = -(j + 1) * p b) :
    (2*j + 1) * p t =
      (∫ s in a..t, Real.exp ((j+1)*s) * F s) / Real.exp ((j+1)*t) +
      (∫ s in t..b, Real.exp (-j*s) * F s) / Real.exp (-j*t) := by
  have de (k s : ℝ) :
      HasDerivAt (fun x : ℝ => Real.exp (k*x)) (Real.exp (k*s)*k) s := by
    have dk : HasDerivAt (fun x : ℝ => k*x) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    simpa [mul_comm] using dk.exp
  have left : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have right : uIcc t b ⊆ Icc a b := by
    rw [uIcc_of_le ht.2]
    exact Icc_subset_Icc ht.1 le_rfl
  have ci (k : ℝ) : Continuous (fun x : ℝ => Real.exp (k*x)) := by fun_prop
  have dL (s : ℝ) (hs : s ∈ uIcc a t) :
      HasDerivAt (fun x => Real.exp ((j+1)*x) * (j*p x - v x))
        (Real.exp ((j+1)*s) * F s) s := by
    convert (de (j+1) s).mul (((dp s (left hs)).const_mul j).sub (dv s (left hs)))
      using 1 <;> first | rfl | ring
  have dR (s : ℝ) (hs : s ∈ uIcc t b) :
      HasDerivAt (fun x => Real.exp (-j*x) * (-(v x + (j+1)*p x)))
        (Real.exp (-j*s) * F s) s := by
    convert (de (-j) s).mul
      (((dv s (right hs)).add ((dp s (right hs)).const_mul (j+1))).neg)
      using 1 <;> first | rfl | ring
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt dL
    (((ci (j+1)).continuousOn.mul (cF.mono left)).intervalIntegrable)
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt dR
    (((ci (-j)).continuousOn.mul (cF.mono right)).intervalIntegrable)
  rw [hL, hR]
  dsimp only
  rw [regular_inside, decaying_outside]
  field_simp [(Real.exp_pos ((j+1)*t)).ne', (Real.exp_pos (-j*t)).ne'] <;> ring

end ShellGreen
```
