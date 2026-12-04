```lean
namespace MollifierOffDiagonal

private theorem log_gap {u v : ℝ} (hv : 0 < v) (hu : v < u) :
    2 * (u - v) / (u + v) ≤ Real.log u - Real.log v := by
  let f (x : ℝ) := Real.log x - 2 * (x - v) / (x + v)
  let d (x : ℝ) := (x - v)^2 / (x * (x + v)^2)
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt f (d x) x := by
    have hden := (add_pos hx hv).ne'
    convert (Real.hasDerivAt_log hx.ne').sub
      ((((hasDerivAt_id x).sub_const v).const_mul 2).div
        ((hasDerivAt_id x).add_const v) hden) using 1 <;>
      first | rfl | (dsimp [d]; field_simp [hx.ne', hden] <;> ring)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f d hu
    (fun x hx => (hd (hv.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd (hv.trans hx.1))
  have hx₀ : 0 < x := hv.trans hx.1
  have hp : 0 ≤ d x := by dsimp [d]; positivity
  have he' := (eq_div_iff (sub_ne_zero.mpr hu.ne')).mp he
  have hinc : 0 ≤ f u - f v := he' ▸ mul_nonneg hp (sub_nonneg.mpr hu.le)
  have h : 0 ≤ (Real.log u - 2 * (u-v) / (u+v)) - Real.log v := by
    simpa [f] using hinc
  linarith only [h]

private theorem inverse_log_sq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    1 / (Real.log (u / v))^2 ≤ 1/4 + u*v * (1 / (u-v)^2) := by
  have ordered {x y : ℝ} (hy : 0 < y) (hlt : y < x) :
      1 / (Real.log x - Real.log y)^2 ≤ 1/4 + x*y * (1 / (x-y)^2) := by
    have hd := sub_pos.mpr hlt
    have hs := add_pos (hy.trans hlt) hy
    have hp : 0 < 2 * (x-y) / (x+y) := by positivity
    have hsq := mul_self_le_mul_self hp.le (log_gap hy hlt)
    calc
      _ ≤ 1 / (2 * (x-y) / (x+y))^2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hp) (by simpa only [pow_two] using hsq)
      _ = _ := by field_simp [hd.ne', hs.ne'] <;> ring
  rw [Real.log_div hu.ne' hv.ne']
  rcases lt_or_gt_of_ne hne with h | h
  · rw [show (Real.log u - Real.log v)^2 = (Real.log v - Real.log u)^2 by ring,
      show (u-v)^2 = (v-u)^2 by ring, mul_comm u v]
    exact ordered hu h
  · exact ordered hv h

private theorem reciprocal_step {d : ℝ} (hd : 1 ≤ d) :
    1 / d^2 ≤ 2/d - 2/(d+1) := by
  have h₀ : 0 < d := by linarith
  have h₁ : 0 < d+1 := by linarith
  rw [show 2/d - 2/(d+1) = 2/(d*(d+1)) by field_simp [h₀.ne', h₁.ne'] <;> ring]
  apply (div_le_div_iff₀ (sq_pos_of_pos h₀) (mul_pos h₀ h₁)).mpr
  nlinarith only [mul_nonneg h₀.le (sub_nonneg.mpr hd)]

private noncomputable def budget (q j : ℕ) : ℝ :=
  if j ≤ q then 2 / ((q : ℝ) - j + 1) else 4 - 2 / ((j : ℝ) - q)

private theorem budget_step (q j : ℕ) :
    1 / ((j : ℝ) - q)^2 ≤ budget q (j+1) - budget q j := by
  rcases lt_trichotomy j q with h | h | h
  · have h' : (j : ℝ) + 1 ≤ q := by exact_mod_cast (show j+1 ≤ q from h)
    simp only [budget, if_pos h.le, if_pos (show j+1 ≤ q from h), Nat.cast_add, Nat.cast_one]
    rw [show ((j : ℝ)-q)^2 = ((q : ℝ)-j)^2 by ring,
      show (q : ℝ) - ((j : ℝ)+1) + 1 = (q : ℝ)-j by ring]
    exact reciprocal_step (by linarith)
  · subst q
    simp [budget, show (j : ℝ)+1-j = 1 by ring] <;> norm_num
  · have h' : (q : ℝ) + 1 ≤ j := by exact_mod_cast (show q+1 ≤ j from h)
    simp only [budget, if_neg (not_le.mpr h), if_neg (show ¬ j+1 ≤ q by omega),
      Nat.cast_add, Nat.cast_one]
    rw [show (j : ℝ)+1-q = ((j : ℝ)-q)+1 by ring]
    linarith only [reciprocal_step (d := (j : ℝ)-q) (by linarith)]

private theorem row_reciprocal (P q : ℕ) :
    (∑ j ∈ Finset.range P, 1 / ((j : ℝ)-q)^2) ≤ 4 := by
  have ht (n : ℕ) : (∑ j ∈ Finset.range n, 1 / ((j : ℝ)-q)^2) ≤
      budget q n - budget q 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, budget_step q n]
  have h₀ : 0 ≤ budget q 0 := by simp [budget] <;> positivity
  have hP : budget q P ≤ 4 := by
    unfold budget
    split_ifs with h
    · have hh : (P : ℝ) ≤ q := by exact_mod_cast h
      apply (div_le_iff₀ (by linarith : 0 < (q : ℝ)-P+1)).mpr
      linarith
    · have hh : (q : ℝ) < P := by exact_mod_cast (lt_of_not_ge h)
      linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hh.le)]
  linarith only [ht P, h₀, hP]

theorem product_kernel (P : ℕ) (u v : ℕ → ℝ) :
    (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range P,
      if (i+1)*(j+1) ≤ P then
        |u i| * |v j| / (Real.log (((i : ℝ)+1) / ((j : ℝ)+1)))^2 else 0) ≤
    (17/8 : ℝ) * P *
      ((∑ i ∈ Finset.range P, (u i)^2) + ∑ j ∈ Finset.range P, (v j)^2) := by
  let S := Finset.range P
  let K (i j : ℕ) : ℝ := 1/4 + (P : ℝ) * (1 / ((j : ℝ)-i)^2)
  let C : ℝ := (17/4) * P
  have hk (i j : ℕ) : 0 ≤ K i j := by dsimp [K]; positivity
  have hr (i : ℕ) : (∑ j ∈ S, K i j) ≤ C := by
    simp only [S, K, C, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (row_reciprocal P i) (Nat.cast_nonneg P : 0 ≤ (P : ℝ))]
  have hc (j : ℕ) : (∑ i ∈ S, K i j) ≤ C := by
    calc
      _ = ∑ i ∈ S, K j i := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [K]
        rw [show ((j : ℝ)-i)^2 = ((i : ℝ)-j)^2 by ring]
      _ ≤ _ := hr j
  have hlog (i j : ℕ) (hp : (i+1)*(j+1) ≤ P) :
      1 / (Real.log (((i : ℝ)+1) / ((j : ℝ)+1)))^2 ≤ K i j := by
    by_cases hij : i = j
    · subst j
      have hi : (i : ℝ)+1 ≠ 0 := by positivity
      simpa [hi] using hk i i
    · have hn : (i : ℝ)+1 ≠ (j : ℝ)+1 := by
        exact_mod_cast (show i+1 ≠ j+1 by omega)
      have hp' : ((i : ℝ)+1)*((j : ℝ)+1) ≤ P := by exact_mod_cast hp
      have hb := inverse_log_sq (by positivity) (by positivity) hn
      rw [show (((i : ℝ)+1)-((j : ℝ)+1))^2 = ((j : ℝ)-i)^2 by ring] at hb
      have hw : (0 : ℝ) ≤ 1 / ((j : ℝ)-i)^2 := div_nonneg zero_le_one (sq_nonneg _)
      exact hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right hp' hw) _)
  have hpair (i j : ℕ) :
      (if (i+1)*(j+1) ≤ P then
        |u i| * |v j| / (Real.log (((i : ℝ)+1) / ((j : ℝ)+1)))^2 else 0) ≤
      (K i j * (u i)^2 + K i j * (v j)^2) / 2 := by
    have hab : |u i| * |v j| ≤ ((u i)^2 + (v j)^2)/2 := by
      nlinarith only [sq_nonneg (|u i| - |v j|), sq_abs (u i), sq_abs (v j)]
    split_ifs with h
    · calc
        _ = (1 / (Real.log (((i : ℝ)+1) / ((j : ℝ)+1)))^2) * (|u i| * |v j|) := by ring
        _ ≤ K i j * (((u i)^2 + (v j)^2)/2) :=
          mul_le_mul (hlog i j h) hab (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hk i j)
        _ = _ := by ring
    · exact div_nonneg (add_nonneg (mul_nonneg (hk i j) (sq_nonneg _))
        (mul_nonneg (hk i j) (sq_nonneg _))) (by norm_num)
  have hsum (w : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (hm : ∀ i, (∑ j ∈ S, M i j) ≤ C) :
      (∑ i ∈ S, ∑ j ∈ S, M i j * (w i)^2) ≤ C * ∑ i ∈ S, (w i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)
  have hU := hsum u K hr
  have hV : (∑ i ∈ S, ∑ j ∈ S, K i j * (v j)^2) ≤ C * ∑ j ∈ S, (v j)^2 := by
    rw [Finset.sum_comm]
    exact hsum v (fun j i => K i j) hc
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (K i j * (u i)^2 + K i j * (v j)^2) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = ((∑ i ∈ S, ∑ j ∈ S, K i j * (u i)^2) +
         (∑ i ∈ S, ∑ j ∈ S, K i j * (v j)^2)) / 2 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    _ ≤ (C * (∑ i ∈ S, (u i)^2) + C * (∑ j ∈ S, (v j)^2)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add hU hV) (by norm_num)
    _ = _ := by dsimp only [C, S]; ring

end MollifierOffDiagonal
```
