```lean
namespace PackingTilt

private theorem masked_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ) :
    (∏ i, if i ∈ s then g i else 1) = ∏ i ∈ s, g i := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then g i else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      exact if_neg hi
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

theorem product_capacity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : κ → Finset ι) (b : κ → Cube ι)
    (disj : ∀ k l, k ≠ l → ∃ i ∈ S k, i ∈ S l ∧ b k i ≠ b l i)
    (p : Bool → ℝ) (hp : ∀ v, 0 ≤ p v) (prob : (∑ v, p v) = 1) :
    (∑ k, ∏ i ∈ S k, p (b k i)) ≤ 1 := by
  classical
  have prob' : p true + p false = 1 := by simpa only [Fintype.sum_bool] using prob
  let hit (k : κ) (x : Cube ι) := ∀ i ∈ S k, x i = b k i
  let mass (x : Cube ι) := ∏ i, p (x i)
  have total : (∑ x, mass x) = 1 := by
    calc
      _ = ∏ _i : ι, ∑ v, p v := by rw [Fintype.prod_sum]
      _ = _ := by simp [prob']
  have row (k : κ) : (∏ i ∈ S k, p (b k i)) =
      ∑ x : Cube ι, if hit k x then mass x else 0 := by
    let w (i : ι) (v : Bool) :=
      if i ∈ S k then (if v = b k i then p v else 0) else p v
    have coord (i : ι) : (∑ v, w i v) = if i ∈ S k then p (b k i) else 1 := by
      by_cases h : i ∈ S k <;> simp [w, h, prob']
    calc
      _ = ∏ i, ∑ v, w i v := by simp only [coord, masked_product]
      _ = ∑ x : Cube ι, ∏ i, w i (x i) := by rw [Fintype.prod_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : hit k x
        · rw [if_pos h]
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ S k
          · simp [w, hi, h i hi]
          · simp [w, hi]
        · rw [if_neg h]
          change ¬ ∀ i ∈ S k, x i = b k i at h
          push_neg at h
          obtain ⟨i, hi, hne⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hi, hne])
  have point (x : Cube ι) : (∑ k, if hit k x then mass x else 0) ≤ mass x := by
    by_cases h : ∃ k, hit k x
    · obtain ⟨k, hk⟩ := h
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro l _ hl
        apply if_neg
        intro hh
        obtain ⟨i, hi, hj, hne⟩ := disj l k hl
        exact hne ((hh i hi).symm.trans (hk i hj))
      · simp
    · push_neg at h
      simpa [h, mass] using (Finset.prod_nonneg (s := Finset.univ)
        (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hp (x i)))
  calc
    _ = ∑ x : Cube ι, ∑ k, if hit k x then mass x else 0 := by
      simp only [row]
      exact Finset.sum_comm
    _ ≤ ∑ x, mass x := Finset.sum_le_sum fun x _ => point x
    _ = _ := total

theorem tilted_gain {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : κ → Finset ι) (b : κ → Cube ι)
    (disj : ∀ k l, k ≠ l → ∃ i ∈ S k, i ∈ S l ∧ b k i ≠ b l i)
    (d : ℕ) (width : ∀ k, (S k).card ≤ d) (t s : ℝ) :
    t * (∑ k, (2 : ℝ)⁻¹ ^ (S k).card * ((∑ i ∈ S k, sign (b k i)) + s)) ≤
      ((Real.exp t + Real.exp (-t)) / 2)^d * Real.exp (t*s-1) := by
  classical
  let c := (Real.exp t + Real.exp (-t)) / 2
  have hc : 1 ≤ c := by
    dsimp [c]
    linarith only [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  have hc0 : 0 < c := by linarith
  let p (v : Bool) : ℝ := (if v then Real.exp (-t) else Real.exp t) / (2*c)
  have hp (v : Bool) : 0 ≤ p v := by cases v <;> dsimp [p] <;> positivity
  have prob : (∑ v, p v) = 1 := by
    rw [Fintype.sum_bool]
    dsimp only [p, Bool.false_eq_true, ↓reduceIte]
    rw [← add_div]
    apply (div_eq_iff (by positivity : (2*c : ℝ) ≠ 0)).2
    dsimp [c]
    ring
  have cap := product_capacity S b disj p hp prob
  let w (k : κ) := (2 : ℝ)⁻¹ ^ (S k).card
  let Δ (k : κ) := ∑ i ∈ S k, sign (b k i)
  have bit (v : Bool) : p v * c = (2 : ℝ)⁻¹ * Real.exp (t * sign v) := by
    cases v <;> simp [p, sign] <;> field_simp [hc0.ne'] <;> ring
  have convertRow (k : κ) :
      (∏ i ∈ S k, p (b k i)) * c^(S k).card = w k * Real.exp (t*Δ k) := by
    calc
      _ = ∏ i ∈ S k, (p (b k i) * c) := by simp [Finset.prod_mul_distrib]
      _ = _ := by
        simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, w, Δ,
          Finset.mul_sum, Real.exp_sum]
  have mgf : (∑ k, w k * Real.exp (t*Δ k)) ≤ c^d := by
    calc
      _ = ∑ k, (∏ i ∈ S k, p (b k i)) * c^(S k).card :=
        Finset.sum_congr rfl fun k _ => (convertRow k).symm
      _ ≤ ∑ k, (∏ i ∈ S k, p (b k i)) * c^d := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (width k))
          (Finset.prod_nonneg fun i _ => hp (b k i))
      _ ≤ 1*c^d := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right cap (by positivity)
      _ = _ := one_mul _
  change t * (∑ k, w k * (Δ k + s)) ≤ c^d * Real.exp (t*s-1)
  calc
    _ = ∑ k, w k * (t*(Δ k+s)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k, (w k * Real.exp (t*Δ k)) * Real.exp (t*s-1) := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [w]; positivity)
      linarith only [Real.add_one_le_exp (t * Δ k + (t*s-1)),
        (show t * (Δ k + s) = t * Δ k + t*s by ring)]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right mgf (Real.exp_pos _).le

theorem packing_gain_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : κ → Finset ι) (b : κ → Cube ι)
    (disj : ∀ k l, k ≠ l → ∃ i ∈ S k, i ∈ S l ∧ b k i ≠ b l i)
    (d : ℕ) (hd : 0 < d) (width : ∀ k, (S k).card ≤ d) :
    2 * (∑ k, (2 : ℝ)⁻¹ ^ (S k).card * (∑ i ∈ S k, sign (b k i))) +
        |2 * (∑ k, (2 : ℝ)⁻¹ ^ (S k).card) - 1| ≤
      2 * (Real.sqrt (d : ℝ) + 1) * Real.exp (-(1 : ℝ)/2) + 1 := by
  classical
  let r := Real.sqrt (d : ℝ)
  let a := (r+1)/r
  let t := Real.log a
  let L := ∑ k, (2 : ℝ)⁻¹ ^ (S k).card * (∑ i ∈ S k, sign (b k i))
  let μ := ∑ k, (2 : ℝ)⁻¹ ^ (S k).card
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr : 0 < r := Real.sqrt_pos.2 hd0
  have hr2 : r^2 = (d : ℝ) := Real.sq_sqrt hd0.le
  have hrp : 0 < r+1 := by linarith
  have ha : 0 < a := div_pos hrp hr
  have ep : Real.exp t = a := Real.exp_log ha
  have en : Real.exp (-t) = a⁻¹ := by rw [Real.exp_neg, ep]
  have ia : a⁻¹ = r/(r+1) := by simp [a, div_eq_mul_inv, mul_comm]
  have low : 1 ≤ t*(r+1) := by
    have h := Real.add_one_le_exp (-t)
    rw [en, ia] at h
    nlinarith only [(le_div_iff₀ hrp).mp h]
  have calcA : (a+a⁻¹)/2 * (2*(d : ℝ)) = 2*(d : ℝ) + r/(r+1) := by
    rw [ia, ← hr2]
    dsimp only [a]
    field_simp [hr.ne', hrp.ne'] <;> ring
  have frac : r/(r+1) ≤ 1 := by
    apply (div_le_iff₀ hrp).2
    linarith
  have small : (a+a⁻¹)/2 - 1 ≤ 1/(2*(d : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [calcA, frac]
  have tilt : (Real.exp t + Real.exp (-t))/2 ≤ Real.exp (1/(2*(d : ℝ))) := by
    rw [ep, en]
    linarith only [small, Real.add_one_le_exp (1/(2*(d : ℝ)))]
  have expPow (x : ℝ) (m : ℕ) : (Real.exp x)^m = Real.exp ((m : ℝ)*x) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
  have half : (d : ℝ)*(1/(2*(d : ℝ))) = 1/2 := by
    field_simp [hd0.ne'] <;> ring
  have norm : ((Real.exp t + Real.exp (-t))/2)^d ≤ Real.exp ((1 : ℝ)/2) := by
    calc
      _ ≤ (Real.exp (1/(2*(d : ℝ))))^d := pow_le_pow_left₀ (by positivity) tilt d
      _ = _ := by rw [expPow, half]
  have scaled : t*L ≤ Real.exp (-(1 : ℝ)/2) := by
    have h := tilted_gain S b disj d width t 0
    simp only [add_zero, mul_zero, zero_sub] at h
    calc
      _ ≤ _ := h
      _ ≤ Real.exp ((1 : ℝ)/2) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right norm (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, show (1 : ℝ)/2 + -1 = -1/2 by norm_num]
  have bound : L ≤ (r+1)*Real.exp (-(1 : ℝ)/2) := by
    by_cases h : L ≤ 0
    · exact h.trans (mul_nonneg hrp.le (Real.exp_pos _).le)
    · calc
        L = 1*L := (one_mul _).symm
        _ ≤ (t*(r+1))*L := mul_le_mul_of_nonneg_right low (lt_of_not_ge h).le
        _ = (r+1)*(t*L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left scaled hrp.le
  have hm0 : 0 ≤ μ := Finset.sum_nonneg fun k _ => by positivity
  have hm1 : μ ≤ 1 := by
    simpa only [μ, Finset.prod_const] using
      product_capacity S b disj (fun _ => (2 : ℝ)⁻¹)
        (by intro v; norm_num) (by norm_num [Fintype.sum_bool])
  have bias : |2*μ-1| ≤ 1 := abs_le.mpr ⟨by linarith only [hm0], by linarith only [hm1]⟩
  change 2*L + |2*μ-1| ≤ 2*(r+1)*Real.exp (-(1 : ℝ)/2) + 1
  linarith only [bound, bias]

end PackingTilt
```
