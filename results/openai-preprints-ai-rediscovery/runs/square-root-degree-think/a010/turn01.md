```lean
namespace WeightedSwing

private noncomputable def swings {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => f (cutToggle i x) ≠ f x

private theorem reconstruct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ S : Finset ι, fourierCoeff f S * character S x) = f x := by
  classical
  have hu : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have ker (y : Cube ι) :
      (∑ S : Finset ι, character S y * character S x) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∑ S ∈ (Finset.univ : Finset ι).powerset,
          ∏ i ∈ S, sign (y i) * sign (x i) := by
            simp only [hu, character, Finset.prod_mul_distrib]
      _ = ∏ i : ι, (1 + sign (y i) * sign (x i)) := (Finset.prod_one_add _).symm
      _ = _ := by
        by_cases h : y = x
        · subst y
          simp [pack_sign_sq, Cube, Fintype.card_pi] <;> norm_num
        · rw [if_neg h]
          obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! hn
            exact h (funext hn)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  let c : ℝ := (Fintype.card (Cube ι) : ℝ)⁻¹
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
  have ht (S : Finset ι) : fourierCoeff f S * character S x =
      c * ∑ y, f y * (character S y * character S x) := by
    rw [coeffAvg (inferInstance : Fintype (Cube ι))]
    change (c * ∑ y, f y * character S y) * character S x = _
    rw [mul_assoc, Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [ht]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ker]
  simp [mul_ite, c, hc, mul_left_comm, mul_comm, mul_assoc] <;> field_simp [hc]

private theorem oriented_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (w a : ι → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) (hc : 0 ≤ c)
    (model : ∀ x, c + (∑ i, a i * sign (x i)) =
      (1 - ∑ i ∈ swings f x, w i) * f x) :
    c + (∑ i, |a i|) ≤ 1 := by
  classical
  let x : Cube ι := fun i => decide (a i < 0)
  have align (i : ι) : a i * sign (x i) = |a i| := by
    by_cases h : a i < 0
    · simp [x, h, sign, abs_of_neg h]
    · simp [x, h, sign, abs_of_nonneg (le_of_not_gt h)]
  let M := c + ∑ i, |a i|
  let B := swings f x
  have hm : M = (1 - ∑ i ∈ B, w i) * f x := by
    simpa only [M, B, align] using model x
  by_contra! hex
  have hbig : 1 < M := hex
  have hx : f x = -1 := (hf x).resolve_right (by
    intro hp
    rw [hp, mul_one] at hm
    have hn := Finset.sum_nonneg (s := B) (fun i _ => hw i)
    linarith only [hm, hn, hbig])
  have hweight : (∑ i ∈ B, w i) = 1 + M := by
    rw [hx] at hm
    linarith only [hm]
  have hcard : (2 : ℝ) ≤ B.card := by
    have hh := Finset.sum_le_sum (s := B) (fun i _ => hw' i)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hweight] at hh
    linarith only [hh, hbig]
  have drop (i : ι) (hi : i ∈ B) : M - 1 + w i ≤ 2 * |a i| := by
    have hne : f (cutToggle i x) ≠ f x := (Finset.mem_filter.mp hi).2
    have hy : f (cutToggle i x) = 1 :=
      (hf _).resolve_left (fun h => hne (h.trans hx.symm))
    have inv : cutToggle i (cutToggle i x) = x := (cutToggle i).left_inv x
    have back : i ∈ swings f (cutToggle i x) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by rw [inv]; exact Ne.symm hne⟩
    have cost : w i ≤ ∑ j ∈ swings f (cutToggle i x), w j :=
      Finset.single_le_sum (fun j _ => hw j) back
    have hd (j : ι) : a j * sign (x j) - a j * sign (cutToggle i x j) =
        if i = j then 2 * |a j| else 0 := by
      rw [cut_toggle_sign]
      by_cases h : i = j
      · simp only [if_pos h, ← align j]
        ring
      · simp [h]
    have diff : (∑ j, a j * sign (x j)) - (∑ j, a j * sign (cutToggle i x j)) =
        2 * |a i| := by
      rw [← Finset.sum_sub_distrib]
      simp [hd]
    simp_rw [align] at diff
    have hm' := model (cutToggle i x)
    rw [hy, mul_one] at hm'
    dsimp only [M]
    linarith only [diff, hm', cost]
  have hall := Finset.sum_le_sum (s := B) (fun i hi => drop i hi)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hweight,
    ← Finset.mul_sum] at hall
  have hsub : (∑ i ∈ B, |a i|) ≤ ∑ i, |a i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => abs_nonneg _)
  have hp := mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr hbig.le)
  dsimp only [M] at hall hp hbig
  linarith only [hall, hp, hsub, hc, hbig]

/-- If every supported nonlinear mask has weight one, applying one minus the
weighted cube Laplacian leaves an affine function. For Boolean input that
affine function still takes values in `[-1,1]`, even if the total coordinate
weight exceeds two and the operator is not an averaging operator. -/
theorem weighted_slice_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (slice : ∀ S : Finset ι, 2 ≤ S.card → fourierCoeff f S ≠ 0 →
      (∑ i ∈ S, w i) = 1) :
    |fourierCoeff f ∅| + (∑ i, |(1 - w i) * fourierCoeff f {i}|) ≤ 1 := by
  classical
  let a (i : ι) := (1 - w i) * fourierCoeff f {i}
  let c := fourierCoeff f ∅
  have filt (S : Finset ι) :
      (∑ i : ι, if i ∈ S then w i else 0) = ∑ i ∈ S, w i := by
    have h : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
    rw [← Finset.sum_filter, h]
  have model (x : Cube ι) : c + (∑ i, a i * sign (x i)) =
      (1 - ∑ i ∈ swings f x, w i) * f x := by
    have deriv (i : ι) : (f x - f (cutToggle i x)) / 2 =
        ∑ S : Finset ι, if i ∈ S then fourierCoeff f S * character S x else 0 := by
      calc
        _ = ((∑ S : Finset ι, fourierCoeff f S * character S x) -
            ∑ S : Finset ι, fourierCoeff f S * character S (cutToggle i x)) / 2 := by
              rw [reconstruct, reconstruct]
        _ = _ := by
          rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro S _
          rw [cut_toggle_char]
          by_cases h : i ∈ S <;> simp [h] <;> ring
    have row (i : ι) : w i * ((f x - f (cutToggle i x)) / 2) =
        ∑ S : Finset ι, (if i ∈ S then w i else 0) *
          (fourierCoeff f S * character S x) := by
      rw [deriv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : i ∈ S <;> simp [h]
    have term (S : Finset ι) :
        (1 - ∑ i ∈ S, w i) * (fourierCoeff f S * character S x) =
          (if S = ∅ then c else 0) +
          ∑ i : ι, if ({i} : Finset ι) = S then a i * sign (x i) else 0 := by
      by_cases h : S = ∅
      · subst S; simp [c, character]
      by_cases hs : ∃ i, S = {i}
      · obtain ⟨i, rfl⟩ := hs
        simp [a, character, mul_assoc]
      · have hcard : 2 ≤ S.card := by
          have h₀ := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
          have h₁ : S.card ≠ 1 := fun he => hs (Finset.card_eq_one.mp he)
          omega
        have hn (i : ι) : ({i} : Finset ι) ≠ S := fun he => hs ⟨i, he.symm⟩
        by_cases hz : fourierCoeff f S = 0
        · simp [hz, h, hn]
        · simp [slice S hcard hz, h, hn]
    have swingrow (i : ι) : w i * ((f x - f (cutToggle i x)) / 2) =
        (if i ∈ swings f x then w i else 0) * f x := by
      by_cases he : f (cutToggle i x) = f x
      · simp [swings, he]
      · have hi : i ∈ swings f x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        have hn : f (cutToggle i x) = -(f x) := by
          rcases hf x with hx | hx <;> rcases hf (cutToggle i x) with hy | hy <;> simp_all
        rw [if_pos hi, hn]
        ring
    calc
      _ = ∑ S : Finset ι, (1 - ∑ i ∈ S, w i) * (fourierCoeff f S * character S x) := by
        simp_rw [term]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp
      _ = f x - ∑ i, w i * ((f x - f (cutToggle i x)) / 2) := by
        simp_rw [row]
        rw [Finset.sum_comm (f := fun i (S : Finset ι) =>
          (if i ∈ S then w i else 0) * (fourierCoeff f S * character S x))]
        simp_rw [← Finset.sum_mul, filt]
        rw [← reconstruct f x, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro S _
        ring
      _ = _ := by
        simp_rw [swingrow]
        rw [← Finset.sum_mul, filt]
        ring
  change |c| + (∑ i, |a i|) ≤ 1
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc]
    exact oriented_bound f hf w a c hw hw' hc model
  · let g (x : Cube ι) := -f x
    have hg : IsBoolean g := by
      intro x
      rcases hf x with h | h <;> simp [g, h]
    have hs (x : Cube ι) : swings g x = swings f x := by
      ext i
      simp [swings, g]
    have hm (x : Cube ι) : -c + (∑ i, (-a i) * sign (x i)) =
        (1 - ∑ i ∈ swings g x, w i) * g x := by
      rw [hs]
      simp only [g, neg_mul, Finset.sum_neg_distrib, mul_neg]
      linarith only [model x]
    have hh := oriented_bound g hg w (fun i => -a i) (-c) hw hw'
      (by linarith only [lt_of_not_ge hc]) hm
    simpa [abs_of_neg (lt_of_not_ge hc)] using hh

/-- In particular, if `k` is the only nonlinear Fourier level, the absolute
singleton sum is at most `k/(k-1)`. For `k = 3` this gives `3/2` without
granularity, enumeration, or a bound on the number of relevant variables. -/
theorem single_nonlinear_level_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (k : ℕ) (hk : 2 ≤ k)
    (levels : ∀ S : Finset ι, 2 ≤ S.card → fourierCoeff f S ≠ 0 → S.card = k) :
    (k : ℝ) * |fourierCoeff f ∅| +
      ((k : ℝ) - 1) * (∑ i : ι, |fourierCoeff f {i}|) ≤ k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h₁ : (k : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hp, one_mul]
    exact_mod_cast (show 1 ≤ k by omega)
  have hh := weighted_slice_bound f hf (fun _ => (k : ℝ)⁻¹)
    (fun _ => (inv_pos.mpr hp).le) (fun _ => h₁) (by
      intro S hS hne
      simp [levels S hS hne, nsmul_eq_mul, hp.ne'])
  simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁), ← Finset.mul_sum] at hh
  calc
    _ = (k : ℝ) * (|fourierCoeff f ∅| +
          (1 - (k : ℝ)⁻¹) * (∑ i : ι, |fourierCoeff f {i}|)) := by
            field_simp [hp.ne'] <;> ring
    _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hh hp.le
    _ = _ := mul_one _

end WeightedSwing
```
