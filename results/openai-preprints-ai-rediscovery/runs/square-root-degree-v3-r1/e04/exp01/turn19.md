```lean
namespace FixedResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def law (m : ℝ) (b : Bool) : ℝ := (1 + m * sign b) / 2

noncomputable def expect (m : ℝ) (f : Cube ι → ℝ) : ℝ :=
  ∑ x, (∏ i, law m (x i)) * f x

noncomputable def factor (s : Finset ι) (j : ι) (b : Bool) : ℝ :=
  if j ∈ s then sign b else 1

noncomputable def mark (m : ℝ) (i j : ι) (b : Bool) : ℝ :=
  if j = i then sign b - m else 1

noncomputable def Z (m : ℝ) (i : ι) (x : Cube ι) : ℝ := sign (x i) - m

noncomputable def slope (m : ℝ) (f : Cube ι → ℝ) (i : ι) : ℝ :=
  ∑ s : Finset ι, fourierCoeff f s * (if i ∈ s then m^(s.card-1) else 0)

theorem tensor (m : ℝ) (u : ι → Bool → ℝ) :
    expect m (fun x => ∏ i, u i (x i)) = ∏ i, ∑ b, law m b * u i b := by
  classical
  simpa only [expect, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun (i : ι) (b : Bool) => law m b * u i b)).symm

theorem prod_factor (s : Finset ι) (x : Cube ι) :
    ∏ j, factor s j (x j) = character s x := by
  classical
  simp [factor, character]

theorem prod_mark (m : ℝ) (i : ι) (x : Cube ι) :
    ∏ j, mark m i j (x j) = sign (x i) - m := by
  classical
  simp [mark]

theorem prod_mask (m : ℝ) (s : Finset ι) :
    (∏ j : ι, if j ∈ s then m else 1) = m^s.card := by
  classical
  simp [Finset.prod_ite]

theorem char_mean (m : ℝ) (s : Finset ι) :
    expect m (character s) = m^s.card := by
  classical
  have h (j : ι) : ∑ b, law m b * factor s j b = if j ∈ s then m else 1 := by
    by_cases hj : j ∈ s <;> simp [law, sign, factor, hj] <;> ring
  simpa only [prod_factor, h, prod_mask] using tensor m (factor s)

theorem char_score (m : ℝ) (s : Finset ι) (i : ι) :
    expect m (fun x => character s x * Z m i x) =
      (1-m^2) * (if i ∈ s then m^(s.card-1) else 0) := by
  classical
  let c := if i ∈ s then 1-m^2 else 0
  have h (j : ι) : ∑ b, law m b * (factor s j b * mark m i j b) =
      (if j ∈ s.erase i then m else 1) * (if j = i then c else 1) := by
    by_cases e : j = i
    · subst j
      by_cases hi : i ∈ s <;> simp [law, factor, mark, sign, c, hi] <;> ring
    · by_cases hj : j ∈ s <;> simp [law, factor, mark, sign, e, hj] <;> ring
  calc
    _ = ∏ j, ∑ b, law m b * (factor s j b * mark m i j b) := by
      simpa only [Finset.prod_mul_distrib, prod_factor, prod_mark, Z] using
        tensor m (fun j b => factor s j b * mark m i j b)
    _ = m^(s.erase i).card * c := by
      simp only [h, Finset.prod_mul_distrib, prod_mask]
      simp
    _ = _ := by by_cases hi : i ∈ s <;> simp [c, hi, Finset.card_erase_of_mem, mul_comm]

theorem fourier_kernel (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (2:ℝ)^Fintype.card ι else 0 := by
  classical
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset, ∏ i ∈ s, (sign (x i) * sign (y i)) := by
      simp [character, Finset.prod_mul_distrib]
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by rw [Finset.prod_one_add]
    _ = _ := by
      split_ifs with h
      · subst y
        have h1 (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases x i <;> norm_num [sign]
        simp [h1]
      · have ne : ∃ i, x i ≠ y i := by
          by_contra! e
          exact h (funext e)
        obtain ⟨i, hi⟩ := ne
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp [hx,hy,sign] at hi ⊢

theorem fourier_reconstruct (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s, fourierCoeff f s * character s x = f x := by
  classical
  unfold fourierCoeff average
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fourier_kernel]
  simp [Cube, Fintype.card_pi, mul_ite] <;> field_simp

theorem expect_sum {κ : Type*} [Fintype κ] (m : ℝ) (u : κ → Cube ι → ℝ) :
    expect m (fun x => ∑ i, u i x) = ∑ i, expect m (u i) := by
  classical
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expect_left (m k : ℝ) (u : Cube ι → ℝ) :
    expect m (fun x => k*u x) = k*expect m u := by
  classical
  simp only [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem expect_sub (m : ℝ) (u v : Cube ι → ℝ) :
    expect m (fun x => u x - v x) = expect m u - expect m v := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_add (m : ℝ) (u v : Cube ι → ℝ) :
    expect m (fun x => u x + v x) = expect m u + expect m v := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_const (m k : ℝ) : expect m (fun _ : Cube ι => k) = k := by
  have emp : character (∅ : Finset ι) = (fun _ : Cube ι => (1:ℝ)) := by
    funext x
    simp [character]
  have he : expect m (fun _ : Cube ι => 1) = 1 := by
    simpa only [emp, Finset.card_empty, pow_zero] using char_mean m (∅ : Finset ι)
  simpa [he] using expect_left m k (fun _ : Cube ι => 1)

theorem fixed_response_formula (m : ℝ) (f : Cube ι → ℝ) :
    expect m f = ∑ s, fourierCoeff f s * m^s.card := by
  calc
    _ = expect m (fun x => ∑ s, fourierCoeff f s * character s x) := by
      simp only [fourier_reconstruct]
    _ = _ := by simp only [expect_sum, expect_left, char_mean]

theorem slope_score (m : ℝ) (f : Cube ι → ℝ) (i : ι) :
    expect m (fun x => f x * Z m i x) = (1-m^2)*slope m f i := by
  calc
    _ = expect m (fun x => (∑ s, fourierCoeff f s * character s x) * Z m i x) := by
      simp only [fourier_reconstruct]
    _ = _ := by
      simp only [Finset.sum_mul, mul_assoc, expect_sum, expect_left, char_score,
        slope, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

theorem centered_mean (m : ℝ) (i : ι) : expect m (Z m i) = 0 := by
  simpa [character] using char_score m (∅ : Finset ι) i

theorem centered_pair (m : ℝ) (i j : ι) :
    expect m (fun x => Z m i x * Z m j x) = if i = j then 1-m^2 else 0 := by
  change expect m (fun x => (sign (x i)-m)*Z m j x) = _
  simp only [sub_mul, expect_sub, expect_left, centered_mean, mul_zero, sub_zero]
  have h := char_score m ({i} : Finset ι) j
  by_cases e : i = j
  · subst j
    simpa [character] using h
  · simpa [character, e, Ne.symm e] using h

theorem expect_nonneg {m : ℝ} (hm : |m| ≤ 1) (u : Cube ι → ℝ) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ expect m u := by
  have h := abs_le.mp hm
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (hu x)
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> simp [law,sign] <;> linarith only [h.1,h.2]

theorem expect_dot (m : ℝ) (f : Cube ι → ℝ) (v : ι → ℝ) :
    expect m (fun x => f x * (∑ i, v i * Z m i x)) =
      ∑ i, v i * expect m (fun x => f x * Z m i x) := by
  have h (x : Cube ι) (i : ι) : f x * (v i * Z m i x) = v i * (f x * Z m i x) := by ring
  simp only [Finset.mul_sum, h, expect_sum, expect_left]

theorem fixed_bessel (m : ℝ) (hm : |m| < 1) (f : Cube ι → ℝ)
    (hf : IsBoolean f) (hfix : expect m f = m) : ∑ i, (slope m f i)^2 ≤ 1 := by
  classical
  let v := slope m f
  let L (x : Cube ι) := ∑ i, v i * Z m i x
  let F (x : Cube ι) := f x - m
  have cv (i : ι) : expect m (fun x => L x * Z m i x) = v i * (1-m^2) := by
    simp only [L, Finset.sum_mul, mul_assoc, expect_sum, expect_left, centered_pair]
    simp [mul_ite]
  have cf (i : ι) : expect m (fun x => F x * Z m i x) = v i * (1-m^2) := by
    simp only [F, sub_mul, expect_sub, expect_left, centered_mean, mul_zero, sub_zero]
    exact (slope_score m f i).trans (mul_comm _ _)
  have project (U : Cube ι → ℝ)
      (h : ∀ i, expect m (fun x => U x * Z m i x) = v i * (1-m^2)) :
      expect m (fun x => U x * L x) = (∑ i, (v i)^2)*(1-m^2) := by
    change expect m (fun x => U x * (∑ i, v i * Z m i x)) = _
    rw [expect_dot, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [h]
    ring
  have var : expect m (fun x => F x ^ 2) = 1-m^2 := by
    have e (x : Cube ι) : F x ^ 2 = (1+m^2) - (2*m)*f x := by
      dsimp only [F]
      rcases hf x with h | h <;> rw [h] <;> ring
    simp only [e, expect_sub, expect_const, expect_left, hfix]
    ring
  have hn := expect_nonneg hm.le (fun x => (F x - L x)^2) (fun x => sq_nonneg _)
  have e (x : Cube ι) : (F x-L x)^2 = (F x^2 + L x*L x) - 2*(F x*L x) := by ring
  simp only [e, expect_sub, expect_add, expect_left, var, project L cv, project F cf] at hn
  have hab := abs_lt.mp hm
  have hp : 0 < 1-m^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hab.2) (show 0 < 1+m by linarith only [hab.1])]
  change ∑ i, (v i)^2 ≤ 1
  by_contra! bad
  nlinarith only [hn, mul_pos hp (sub_pos.mpr bad)]

theorem fixed_one_mask (m : ℝ) (hm : |m| < 1) (f : Cube ι → ℝ)
    (hf : IsBoolean f) (hfix : expect m f = m) (s : Finset ι)
    (hs : ∀ i, i ∉ s → slope m f i = 0) (r : ι → ℝ) :
    (∑ i, |slope m f i| * r i)^2 ≤ ∑ i ∈ s, (r i)^2 := by
  classical
  let g := slope m f
  have vanish (i : ι) (hi : i ∉ s) : g i = 0 := hs i hi
  have he : (∑ i ∈ s, (g i)^2) ≤ 1 := calc
    _ = ∑ i, (g i)^2 := by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      simp [vanish i hi]
    _ ≤ 1 := fixed_bessel m hm f hf hfix
  let z := ∑ i ∈ s, |g i| * r i
  have hz : (∑ i, |g i| * r i) = z := by
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    simp [vanish i hi]
  have point (i : ι) : (r i - z*|g i|)^2 =
      (r i)^2 - (2*z)*(|g i|*r i) + z^2*(g i)^2 := by
    simp only [sub_sq, mul_pow, sq_abs]
    ring
  have hn : 0 ≤ (∑ i ∈ s, (r i)^2) - (2*z)*z + z^2*(∑ i ∈ s, (g i)^2) := calc
    0 ≤ ∑ i ∈ s, (r i - z*|g i|)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    _ = _ := by
      simp only [point, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, z]
  change (∑ i, |g i| * r i)^2 ≤ _
  rw [hz]
  nlinarith only [hn, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr he)]

end FixedResponse
```
