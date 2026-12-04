```lean
namespace AffineShell

variable {ι : Type*} [Fintype ι]

private noncomputable def flip (i : ι) (x : Cube ι) : Cube ι := by
  classical
  exact fun j => if j = i then !(x j) else x j

private theorem flip_twice (i : ι) (x : Cube ι) : flip i (flip i x) = x := by
  classical
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

private theorem char_flip [DecidableEq ι] (s : Finset ι) (i : ι) (x : Cube ι) :
    character s (flip i x) =
      (if i ∈ s then (-1 : ℝ) else 1) * character s x := by
  classical
  have bit (j : ι) : sign (flip i x j) =
      (if j = i then (-1 : ℝ) else 1) * sign (x j) := by
    by_cases h : j = i <;> simp [flip, h, sign_not]
  have mask : (∏ j ∈ s, if j = i then (-1 : ℝ) else 1) =
      (if i ∈ s then -1 else 1) := by
    by_cases h : i ∈ s
    · rw [if_pos h, Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        exact if_neg hji
      · exact fun hn => (hn h).elim
    · rw [if_neg h]
      apply Finset.prod_eq_one
      intro j hj
      exact if_neg (by rintro rfl; exact h hj)
  simp only [character, bit, Finset.prod_mul_distrib, mask]

private theorem kernel_sum [DecidableEq ι] (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  calc
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by
      rw [Finset.prod_one_add]
      simp [character, Finset.prod_mul_distrib]
    _ = _ := by
      split_ifs with h
      · subst y
        have bit (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases hi : x i <;> norm_num [sign, hi]
        simp [bit, Cube, Fintype.card_pi]
      · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
          by_contra! hh
          exact h (funext hh)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem expansion (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by simp [c, Cube, Fintype.card_pi]
  have row (y : Cube ι) :
      (∑ s : Finset ι, f y * (character s y * character s x)) =
        if x = y then f y * c else 0 := by
    rw [← Finset.mul_sum, kernel_sum]
    split_ifs <;> simp [c]
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι,
          f y * (character s y * character s x) := by
      simp only [c, fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * (f x * c) := by rw [Finset.sum_comm]; simp [row]
    _ = _ := by field_simp

private theorem difference [DecidableEq ι] (f : Cube ι → ℝ) (x : Cube ι) (i : ι) :
    (f x - f (flip i x)) / 2 =
      ∑ s : Finset ι, if i ∈ s then fourierCoeff f s * character s x else 0 := by
  classical
  calc
    _ = ((∑ s : Finset ι, fourierCoeff f s * character s x) -
          ∑ s : Finset ι, fourierCoeff f s * character s (flip i x)) / 2 := by
      rw [expansion, expansion]
    _ = _ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      rw [char_flip]
      by_cases h : i ∈ s <;> simp [h] <;> ring

private noncomputable def filt (D : ℝ) (w : ι → ℝ) (f : Cube ι → ℝ)
    (x : Cube ι) : ℝ :=
  D * f x - ∑ i, w i * ((f x - f (flip i x)) / 2)

private theorem filt_spectrum (D : ℝ) (w : ι → ℝ) (f : Cube ι → ℝ)
    (x : Cube ι) :
    filt D w f x = ∑ s : Finset ι,
      (D - ∑ i ∈ s, w i) * (fourierCoeff f s * character s x) := by
  classical
  have deriv :
      (∑ i, w i * ((f x - f (flip i x)) / 2)) =
        ∑ s : Finset ι, (∑ i ∈ s, w i) * (fourierCoeff f s * character s x) := by
    simp_rw [difference, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_mul]
    calc
      _ = ∑ i ∈ s, w i *
            (if i ∈ s then fourierCoeff f s * character s x else 0) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro i _ hi
        simp [hi]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
  rw [filt, deriv]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, expansion]

private noncomputable def sensitive (f : Cube ι → ℝ) (x : Cube ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => f (flip i x) ≠ f x)

private theorem filt_at (D : ℝ) (w : ι → ℝ) (f : Cube ι → ℝ)
    (hf : IsBoolean f) (x : Cube ι) :
    filt D w f x = (D - ∑ i ∈ sensitive f x, w i) * f x := by
  classical
  have term (i : ι) : w i * ((f x - f (flip i x)) / 2) =
      if f (flip i x) ≠ f x then w i * f x else 0 := by
    rcases hf x with h | h <;> rcases hf (flip i x) with k | k <;>
      norm_num [h, k]
  simp only [filt, term, sub_mul, Finset.sum_mul, sensitive, Finset.sum_filter,
    ite_mul, zero_mul]

private theorem separate_levels (h : Finset ι → ℝ) :
    (∑ s, h s) = (h ∅ + ∑ i, h {i}) +
      ∑ s : Finset ι, if 2 ≤ s.card then h s else 0 := by
  classical
  have point (s : Finset ι) : h s =
      ((if s = ∅ then h ∅ else 0) +
        ∑ i : ι, if s = {i} then h {i} else 0) +
      (if 2 ≤ s.card then h s else 0) := by
    by_cases he : s = ∅
    · subst s
      simp
    by_cases ho : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ho
      simp
    · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      have ht : 2 ≤ s.card := by omega
      have hn (i : ι) : s ≠ {i} := by
        intro hi
        simp [hi] at ho
      simp [he, hn, ht]
  calc
    _ = ∑ s : Finset ι, (((if s = ∅ then h ∅ else 0) +
          ∑ i : ι, if s = {i} then h {i} else 0) +
          (if 2 ≤ s.card then h s else 0)) :=
      Finset.sum_congr rfl (fun s _ => point s)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp

private noncomputable def aff (a : ℝ) (b : ι → ℝ) (x : Cube ι) : ℝ :=
  a + ∑ i, b i * sign (x i)

private theorem positive_corner (f : Cube ι → ℝ) (hf : IsBoolean f)
    (D ε a : ℝ) (w b : ι → ℝ) (hD : 0 ≤ D) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ D)
    (law : ∀ y, |aff a b y - (D - ∑ i ∈ sensitive f y, w i) * f y| ≤ ε) :
    a + ∑ i, |b i| ≤ D + 2 * ε := by
  classical
  by_contra! bad
  let M := a + ∑ i, |b i|
  change D + 2 * ε < M at bad
  let x : Cube ι := fun i => decide (b i < 0)
  let K := sensitive f x
  have align (i : ι) : b i * sign (x i) = |b i| := by
    by_cases h : b i < 0
    · simp [x, sign, h, abs_of_neg h]
    · simp [x, sign, h, abs_of_nonneg (le_of_not_gt h)]
  have orig : aff a b x = M := by simp [aff, M, align]
  have step (i : ι) : aff a b (flip i x) = M - 2 * |b i| := by
    have term (j : ι) : b j * sign (flip i x j) =
        b j * sign (x j) - (if j = i then 2 * |b i| else 0) := by
      by_cases h : j = i
      · subst j
        simp [flip, sign_not, align] <;> ring
      · simp [flip, h]
    simp [aff, term, Finset.sum_sub_distrib, align, M] <;> ring
  have atx := (abs_le.mp (law x)).2
  rw [orig] at atx
  change M - (D - ∑ i ∈ K, w i) * f x ≤ ε at atx
  have fx : f x = -1 := by
    rcases hf x with h | h
    · exact h
    · rw [h, mul_one] at atx
      have hz : 0 ≤ ∑ i ∈ K, w i := Finset.sum_nonneg (fun i _ => hw i)
      linarith only [bad, hε, atx, hz]
  rw [fx] at atx
  have mass : D + M - ε ≤ ∑ i ∈ K, w i := by linarith only [atx]
  have three : 3 ≤ K.card := by
    by_contra! hn
    have hk : (K.card : ℝ) ≤ 2 := by exact_mod_cast (show K.card ≤ 2 by omega)
    have hc := Finset.sum_le_sum (s := K) (fun i _ => cap i)
    simp only [Finset.sum_const, nsmul_eq_mul] at hc
    linarith only [mass, hc, mul_le_mul_of_nonneg_right hk hD, bad, hε]
  have each (i : ι) (hi : i ∈ K) : (M - D - ε) + w i ≤ 2 * |b i| := by
    have hne : f (flip i x) ≠ f x := (Finset.mem_filter.mp hi).2
    have hy : f (flip i x) = 1 :=
      (hf (flip i x)).resolve_left (by simpa only [fx] using hne)
    have hback : i ∈ sensitive f (flip i x) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ i, ?_⟩
      rw [flip_twice, fx, hy]
      norm_num
    have hcost : w i ≤ ∑ j ∈ sensitive f (flip i x), w j :=
      Finset.single_le_sum (fun j _ => hw j) hback
    have h := (abs_le.mp (law (flip i x))).2
    rw [step, hy, mul_one] at h
    linarith only [h, hcost]
  have low := Finset.sum_le_sum (s := K) each
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at low
  have upper : (∑ i ∈ K, 2 * |b i|) ≤ 2 * ∑ i, |b i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
      (fun i _ _ => by positivity)
  have upper' : (∑ i ∈ K, 2 * |b i|) ≤ 2 * M := by
    dsimp only [M]
    linarith only [upper, ha]
  have hc : (3 : ℝ) ≤ K.card := by exact_mod_cast three
  have pos : 0 ≤ M - D - ε := by linarith only [bad, hε]
  linarith only [low, upper', mass, mul_le_mul_of_nonneg_right hc pos, bad]

theorem affine_shell_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (D ε : ℝ) (w : ι → ℝ) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ D)
    (err : ∀ x : Cube ι, |∑ s : Finset ι, if 2 ≤ s.card then
      (D - ∑ i ∈ s, w i) * (fourierCoeff f s * character s x) else 0| ≤ ε) :
    D * |fourierCoeff f ∅| + (∑ i, (D - w i) * |fourierCoeff f {i}|) ≤
      D + 2 * ε := by
  classical
  let a := D * fourierCoeff f ∅
  let b := fun i => (D - w i) * fourierCoeff f {i}
  have law (x : Cube ι) :
      |aff a b x - (D - ∑ i ∈ sensitive f x, w i) * f x| ≤ ε := by
    let h := fun s : Finset ι =>
      (D - ∑ i ∈ s, w i) * (fourierCoeff f s * character s x)
    have full : (D - ∑ i ∈ sensitive f x, w i) * f x =
        (h ∅ + ∑ i, h {i}) + ∑ s : Finset ι, if 2 ≤ s.card then h s else 0 :=
      ((filt_at D w f hf x).symm.trans (filt_spectrum D w f x)).trans
        (separate_levels h)
    have first : (h ∅ + ∑ i, h {i}) = aff a b x := by
      simp [h, aff, a, b, character, mul_assoc]
    rw [first] at full
    have diff : aff a b x - (D - ∑ i ∈ sensitive f x, w i) * f x =
        -(∑ s : Finset ι, if 2 ≤ s.card then h s else 0) := by rw [full]; ring
    rw [diff, abs_neg]
    exact err x
  have result : |a| + (∑ i, |b i|) ≤ D + 2 * ε := by
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha]
      exact positive_corner f hf D ε a w b hD hε ha hw cap law
    · have hn : IsBoolean (fun x => -f x) := by
        intro x
        rcases hf x with h | h <;> simp [h]
      have law' (x : Cube ι) :
          |aff (-a) (fun i => -b i) x -
            (D - ∑ i ∈ sensitive (fun y => -f y) x, w i) * (-f x)| ≤ ε := by
        have hs : sensitive (fun y => -f y) x = sensitive f x := by simp [sensitive]
        have hv : aff (-a) (fun i => -b i) x = -aff a b x := by
          simp [aff, Finset.sum_neg_distrib] <;> ring
        rw [hs, hv]
        calc
          _ = |-(aff a b x - (D - ∑ i ∈ sensitive f x, w i) * f x)| := by
            congr 1 <;> ring
          _ ≤ ε := by rw [abs_neg]; exact law x
      simpa only [abs_of_neg (lt_of_not_ge ha), abs_neg] using
        (show |a| + (∑ i, |-b i|) ≤ D + 2 * ε by
          rw [abs_of_neg (lt_of_not_ge ha)]
          exact positive_corner (fun y => -f y) hn D ε (-a) w (fun i => -b i)
            hD hε (by linarith) hw cap law')
  have hc (i : ι) : |D - w i| = D - w i := abs_of_nonneg (sub_nonneg.mpr (cap i))
  simpa only [a, b, abs_mul, abs_of_nonneg hD, hc] using result

theorem one_nonlinear_level (f : Cube ι → ℝ) (hf : IsBoolean f)
    (k : ℕ) (hk : 1 ≤ k)
    (hs : ∀ s : Finset ι, 2 ≤ s.card → fourierCoeff f s ≠ 0 → s.card = k) :
    (k : ℝ) * |fourierCoeff f ∅| + ((k : ℝ) - 1) * (∑ i, |fourierCoeff f {i}|) ≤ k := by
  classical
  have cap : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have H := affine_shell_bound f hf (k : ℝ) 0 (fun _ => 1)
    (by positivity) le_rfl (fun _ => zero_le_one) (fun _ => cap) (by
      intro x
      apply le_of_eq
      apply abs_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro s _
      split_ifs with h
      · by_cases hz : fourierCoeff f s = 0
        · simp [hz]
        · simp [hs s h hz]
      · rfl)
  simpa only [← Finset.mul_sum, mul_zero, add_zero] using H

end AffineShell
```
