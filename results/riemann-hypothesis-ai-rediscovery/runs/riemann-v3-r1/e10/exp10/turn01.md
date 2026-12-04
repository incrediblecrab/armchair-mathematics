```lean
open scoped BigOperators

theorem folded_local_filter_atom (S : Finset ℕ) (a : ℕ → ℂ) (v : ℂ) (k : ℕ) :
    (∑ i ∈ S, ∑ j ∈ S, a i * a j * v ^ (k + i + j + 1)) =
      v ^ (k + 1) * (∑ i ∈ S, a i * v ^ i) ^ 2 := by
  simp only [pow_add, pow_one, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem folded_local_mask_example (n : ℕ) :
    let m := fun k : ℕ => (2 : ℂ)^(k+1) + Complex.I^(k+1) +
      (-Complex.I)^(k+1) + (1/4 : ℂ)^(k+1)
    4 * m (2*n) - 4 * m (2*n+1) + m (2*n+2) =
      8 * (-1 : ℂ)^n + (49/64 : ℂ) * (1/16 : ℂ)^n := by
  let D (f : ℕ → ℂ) := 4 * f (2*n) - 4 * f (2*n+1) + f (2*n+2)
  let f (v : ℂ) (k : ℕ) := v^(k+1)
  have atom (v : ℂ) : D (f v) = (v^2)^n * (v * (v-2)^2) := by
    simp only [D, f, pow_add, pow_one, pow_mul]
    ring
  have hi : Complex.I * (Complex.I - 2)^2 = 4 + 3 * Complex.I := by
    apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  have hj : (-Complex.I) * (-Complex.I - 2)^2 = 4 - 3 * Complex.I := by
    apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
  change D (fun k => f 2 k + f Complex.I k + f (-Complex.I) k + f (1/4) k) = _
  calc
    _ = D (f 2) + D (f Complex.I) + D (f (-Complex.I)) + D (f (1/4)) := by
      dsimp only [D]
      ring
    _ = _ := by
      simp only [atom, hi, hj, neg_sq, Complex.I_sq]
      norm_num <;> ring
```
