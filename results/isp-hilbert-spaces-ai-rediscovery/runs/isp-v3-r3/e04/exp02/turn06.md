```lean
open Filter Topology

noncomputable section

def windowFactor (a m r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m,
    (((a + i : ℕ) : ℝ) - r) / (((a + i : ℕ) : ℝ) + r + 1)

def windowGram (a m r s : ℕ) : ℝ :=
  windowFactor a m r * windowFactor a m s / ((r : ℝ) + s + 1)

def windowRise (x : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (x + i)

theorem windowRise_succ (x : ℝ) (k : ℕ) :
    windowRise x (k + 1) = windowRise x k * (x + k) := Finset.prod_range_succ _ _

theorem windowRise_add (x : ℝ) (k m : ℕ) :
    windowRise x (k + m) = windowRise x k * windowRise (x + k) m := by
  induction m with
  | zero => simp [windowRise]
  | succ m ih =>
    rw [Nat.add_succ, windowRise_succ, windowRise_succ (x + k) m, ih]
    push_cast
    ring

theorem windowFactor_fixed_length (a m r : ℕ) (ha : r < a) :
    windowFactor a m r =
      ∏ i ∈ Finset.range (2*r+1),
        (((a : ℝ) - r + i) / (((a : ℝ) - r + m) + i)) := by
  let x : ℝ := (a : ℝ) - r
  let k := 2*r+1
  have hx : 0 < x := sub_pos.mpr (by exact_mod_cast ha)
  have hp (y : ℝ) (hy : 0 < y) (j : ℕ) : 0 < windowRise y j := by
    apply Finset.prod_pos
    intro i _
    positivity
  calc
    windowFactor a m r =
        ∏ i ∈ Finset.range m, (x + i) / ((x + (k : ℝ)) + i) := by
          apply Finset.prod_congr rfl
          intro i _
          dsimp [x, k]
          push_cast
          congr 1 <;> ring
    _ = windowRise x m / windowRise (x + k) m := by rw [Finset.prod_div_distrib]; rfl
    _ = windowRise x k / windowRise (x + m) k := by
      apply (div_eq_div_iff (hp _ (by positivity) _).ne' (hp _ (by positivity) _).ne').mpr
      rw [← windowRise_add, ← windowRise_add, Nat.add_comm m k]
    _ = _ := by rw [Finset.prod_div_distrib]; rfl

theorem windowFactor_proportional_limit (a m : ℕ → ℕ)
    (ha : Tendsto a atTop atTop) (d : ℝ) (hd : 0 ≤ d)
    (hm : Tendsto (fun n => (m n : ℝ) / (a n : ℝ)) atTop (𝓝 d)) (r : ℕ) :
    Tendsto (fun n => windowFactor (a n) (m n) r) atTop
      (𝓝 ((1 / (1 + d)) ^ (2*r+1))) := by
  have haR : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha
  have hinv : Tendsto (fun n => (a n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp haR
  let F (i n : ℕ) : ℝ :=
    ((a n : ℝ) - r + i) / (((a n : ℝ) - r + m n) + i)
  have hF (i : ℕ) : Tendsto (F i) atTop (𝓝 (1 / (1+d))) := by
    let c : ℝ := (i : ℝ) - r
    have hc : Tendsto (fun n => c * (a n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul c
    have hnum : Tendsto (fun n => 1 + c * (a n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using hc.const_add 1
    have hden := hnum.add hm
    apply (hnum.div hden (show 1 + d ≠ 0 by linarith)).congr'
    filter_upwards [ha.eventually_ge_atTop 1] with n hn
    have hn' : (a n : ℝ) ≠ 0 := by exact_mod_cast (show a n ≠ 0 by omega)
    have cancel (x y b : ℝ) (hb : b ≠ 0) : (x/b)/(y/b) = x/y := by
      by_cases hy : y = 0
      · simp [hy]
      · field_simp [hb, hy]
    change (1 + c * (a n : ℝ)⁻¹) /
        ((1 + c * (a n : ℝ)⁻¹) + (m n : ℝ) / (a n : ℝ)) = _
    calc
      _ = ((((a n : ℝ) - r + i) / (a n : ℝ)) /
          ((((a n : ℝ) - r + m n) + i) / (a n : ℝ))) := by
            congr 1 <;> dsimp [c] <;> field_simp [hn'] <;> ring
      _ = _ := cancel _ _ _ hn'
  have hprod (k : ℕ) :
      Tendsto (fun n => ∏ i ∈ Finset.range k, F i n) atTop (𝓝 ((1/(1+d))^k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simpa only [Finset.prod_range_succ, pow_succ] using ih.mul (hF k)
  apply (hprod (2*r+1)).congr'
  filter_upwards [ha.eventually_ge_atTop (r+1)] with n hn
  exact (windowFactor_fixed_length (a n) (m n) r (by omega)).symm

theorem windowGram_proportional_limit (a m : ℕ → ℕ)
    (ha : Tendsto a atTop atTop) (d : ℝ) (hd : 0 ≤ d)
    (hm : Tendsto (fun n => (m n : ℝ) / (a n : ℝ)) atTop (𝓝 d)) (r s : ℕ) :
    Tendsto (fun n => windowGram (a n) (m n) r s) atTop
      (𝓝 (((1 / (1+d))^2)^(r+s+1) / ((r : ℝ)+s+1))) := by
  have h := ((windowFactor_proportional_limit a m ha d hd hm r).mul
    (windowFactor_proportional_limit a m ha d hd hm s)).div_const ((r : ℝ)+s+1)
  have he (x : ℝ) : x^(2*r+1) * x^(2*s+1) = (x^2)^(r+s+1) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  simpa only [windowGram, he] using h

end
```
