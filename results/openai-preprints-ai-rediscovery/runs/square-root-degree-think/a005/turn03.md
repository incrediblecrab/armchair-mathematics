```lean
namespace OddSpectrumGram

open MeasureTheory
open scoped Interval

variable {ι : Type*} [Fintype ι]

noncomputable def oddLevel (f : Cube ι → ℝ) (k : ℕ) : ℝ := by
  classical
  exact ∑ s : Finset ι, if s.card = k then
    ((1 - (-1 : ℝ) ^ s.card) / 2) * fourierCoeff f s else 0

private theorem level_one (f : Cube ι → ℝ) :
    oddLevel f 1 = singletonSum f := by
  classical
  have h (s : Finset ι) :
      (if s.card = 1 then ((1 - (-1 : ℝ) ^ s.card) / 2) * fourierCoeff f s else 0) =
        ∑ i : ι, if s = {i} then fourierCoeff f {i} else 0 := by
    by_cases hs : s.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs
      simp
    · have hn (i : ι) : s ≠ {i} := by
        rintro rfl
        simp at hs
      simp [hs, hn]
  unfold oddLevel singletonSum
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

private theorem above_degree (f : Cube ι → ℝ) (k : ℕ) (hk : fourierDegree f < k) :
    oddLevel f k = 0 := by
  classical
  unfold oddLevel
  apply Finset.sum_eq_zero
  intro s hs
  by_cases h : s.card = k
  · have hz : fourierCoeff f s = 0 := by
      by_contra hn
      have hl : s.card ≤ fourierDegree f := by
        unfold fourierDegree
        exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨hs, hn⟩)
      omega
    simp [h, hz]
  · simp [h]

private noncomputable def diag (f : Cube ι → ℝ) (t : ℝ) : ℝ :=
  ∑ s : Finset ι, fourierCoeff f s * t ^ s.card

private noncomputable def tilted (f : Cube ι → ℝ) (t : ℝ) : ℝ := by
  classical
  exact average (fun x => f x * CylinderCharge.density (fun _ : ι => t) x)

private theorem diag_eq (f : Cube ι → ℝ) (t : ℝ) :
    diag f t = tilted f t := by
  classical
  have hx (x : Cube ι) : CylinderCharge.density (fun _ : ι => t) x =
      ∑ s : Finset ι, character s x * t ^ s.card := by
    simp [CylinderCharge.density, Finset.prod_one_add, Finset.prod_mul_distrib,
      character, mul_comm]
  unfold diag tilted
  calc
    _ = ∑ s : Finset ι, (Fintype.card (Cube ι) : ℝ)⁻¹ *
          ∑ x : Cube ι, f x * (character s x * t ^ s.card) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [fourierCoeff, average, mul_assoc, Finset.sum_mul]
    _ = _ := by
      unfold average
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [hx, Finset.mul_sum]

private theorem diag_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (t : ℝ) (ht : -1 ≤ t) (ht' : t ≤ 1) : |diag f t| ≤ 1 := by
  classical
  let w : Cube ι → ℝ := CylinderCharge.density (fun _ : ι => t)
  have hw (x : Cube ι) : 0 ≤ w x := by
    change 0 ≤ ∏ i, (1 + t * sign (x i))
    apply Finset.prod_nonneg
    intro i _
    cases hi : x i <;> simp [sign, hi] <;> linarith
  have hm : average w = 1 := by
    simpa [w, character] using
      CylinderCharge.density_character (fun _ : ι => t) (∅ : Finset ι)
  have hn : average (fun x => -(w x)) = -1 := by
    rw [← hm]
    simp [average, Finset.sum_neg_distrib]
  have monoAvg (g h : Cube ι → ℝ) (hle : ∀ x, g x ≤ h x) : average g ≤ average h := by
    unfold average
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hle x) (by positivity)
  rw [diag_eq]
  change |average (fun x => f x * w x)| ≤ 1
  apply abs_le.mpr
  constructor
  · rw [← hn]
    apply monoAvg
    intro x
    rcases hf x with h | h <;> rw [h] <;> linarith [hw x]
  · rw [← hm]
    apply monoAvg
    intro x
    rcases hf x with h | h <;> rw [h] <;> linarith [hw x]

private theorem odd_repr (f : Cube ι → ℝ) (u : Finset ℕ)
    (hu : ∀ k, k ∉ u → oddLevel f k = 0) (t : ℝ) :
    (∑ k ∈ u, oddLevel f k * t ^ k) = (diag f t - diag f (-t)) / 2 := by
  classical
  let w := u ∪ (Finset.univ.image (fun s : Finset ι => s.card))
  calc
    _ = ∑ k ∈ w, oddLevel f k * t ^ k := by
      apply Finset.sum_subset (show u ⊆ w from Finset.subset_union_left)
      intro k _ hk
      rw [hu k hk, zero_mul]
    _ = ∑ s : Finset ι, (((1 - (-1 : ℝ) ^ s.card) / 2) * fourierCoeff f s) *
          t ^ s.card := by
      simp only [oddLevel, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      have hs : s.card ∈ w := Finset.mem_union.mpr
        (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
      rw [Finset.sum_eq_single s.card]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · exact fun h => False.elim (h hs)
    _ = _ := by
      unfold diag
      apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [show -t = (-1 : ℝ) * t by ring, mul_pow]
      ring

private theorem odd_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ℕ) (hu : ∀ k, k ∉ u → oddLevel f k = 0)
    (z : ℝ) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    |∑ k ∈ u, oddLevel f k * z ^ k| ≤ 1 := by
  rw [odd_repr f _ hu, abs_le]
  have hp := abs_le.mp (diag_bound f hf z (by linarith) z1)
  have hn := abs_le.mp (diag_bound f hf (-z) (by linarith) (by linarith))
  constructor <;> linarith [hp.1, hp.2, hn.1, hn.2]

private noncomputable def gram (u : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ u, ∑ j ∈ u, a i * a j / ((m : ℝ) * i + (m : ℝ) * j + 1)

noncomputable def notch (m k i : ℕ) : ℝ :=
  ((m : ℝ) * k - (m : ℝ) * i) / ((m : ℝ) * k + (m : ℝ) * i + 1)

private theorem gram_split (u : Finset ℕ) (a : ℕ → ℝ) (m k : ℕ) :
    gram u a m = gram u (fun i => a i * notch m k i) m +
      (2 * (m : ℝ) * k + 1) *
        (∑ i ∈ u, a i / ((m : ℝ) * k + (m : ℝ) * i + 1)) ^ 2 := by
  classical
  let b (i : ℕ) := a i * notch m k i
  let c (i : ℕ) := a i / ((m : ℝ) * k + (m : ℝ) * i + 1)
  have den (i j : ℕ) : (m : ℝ) * i + (m : ℝ) * j + 1 ≠ 0 := by positivity
  have entry (i j : ℕ) :
      a i * a j / ((m : ℝ) * i + (m : ℝ) * j + 1) =
        b i * b j / ((m : ℝ) * i + (m : ℝ) * j + 1) +
          (2 * (m : ℝ) * k + 1) * (c i * c j) := by
    dsimp only [b, c, notch]
    field_simp [den] <;> ring
  change gram u a m = gram u b m + (2 * (m : ℝ) * k + 1) * (∑ i ∈ u, c i)^2
  unfold gram
  calc
    _ = ∑ i ∈ u, ∑ j ∈ u,
          (b i * b j / ((m : ℝ) * i + (m : ℝ) * j + 1) +
            (2 * (m : ℝ) * k + 1) * (c i * c j)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => entry i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

private theorem gram_contract (u : Finset ℕ) (a : ℕ → ℝ) (m k : ℕ) :
    gram u (fun i => a i * notch m k i) m ≤ gram u a m := by
  conv_rhs => rw [gram_split u a m k]
  exact le_add_of_nonneg_right (by positivity)

private theorem gram_filter (K : Finset ℕ) (m : ℕ) (a : ℕ → ℝ) (h1 : 1 ∉ K) :
    (a 1 * ∏ k ∈ K, notch m k 1) ^ 2 / (2 * (m : ℝ) + 1) ≤
      gram (insert 1 K) a m := by
  classical
  induction K using Finset.induction_on generalizing a with
  | empty => simp [gram, pow_two, two_mul]
  | @insert k S hk ih =>
    have hne : (1 : ℕ) ≠ k ∧ 1 ∉ S := by
      simpa only [Finset.mem_insert, not_or] using h1
    let b (i : ℕ) := a i * notch m k i
    have hb : b k = 0 := by simp [b, notch]
    have hk' : k ∉ insert 1 S := by simp [hne.1.symm, hk]
    have hr : gram (insert 1 (insert k S)) b m = gram (insert 1 S) b m := by
      rw [Finset.insert_comm 1 k S]
      simp [gram, hk', hb]
    calc
      _ = (b 1 * ∏ j ∈ S, notch m j 1) ^ 2 / (2 * (m : ℝ) + 1) := by
        rw [Finset.prod_insert hk]
        dsimp only [b]
        ring
      _ ≤ gram (insert 1 S) b m := ih (a := b) hne.2
      _ = gram (insert 1 (insert k S)) b m := hr.symm
      _ ≤ _ := gram_contract _ a m k

private theorem gram_integral (u : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) :
    (∫ t in (0 : ℝ)..1, (∑ i ∈ u, a i * t ^ (m * i)) ^ 2) = gram u a m := by
  classical
  have intsum (s : Finset ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) :
      (∫ t in (0 : ℝ)..1, ∑ i ∈ s, g i t) =
        ∑ i ∈ s, ∫ t in (0 : ℝ)..1, g i t := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add (hg i |>.intervalIntegrable _ _)
        ((show Continuous (fun t => ∑ j ∈ s, g j t) by fun_prop).intervalIntegrable _ _),
        ih]
  have intpow (b : ℝ) (n : ℕ) :
      (∫ t in (0 : ℝ)..1, b * t ^ n) = b / ((n : ℝ) + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ i ∈ u, ∑ j ∈ u,
          a i * a j * t ^ (m * i + m * j) := by
      apply intervalIntegral.integral_congr
      intro t _
      change (∑ i ∈ u, a i * t ^ (m * i)) ^ 2 =
        ∑ i ∈ u, ∑ j ∈ u, a i * a j * t ^ (m * i + m * j)
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ = ∑ i ∈ u, ∫ t in (0 : ℝ)..1, ∑ j ∈ u,
          a i * a j * t ^ (m * i + m * j) :=
      intsum u _ (fun _ => by fun_prop)
    _ = _ := by
      unfold gram
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ j ∈ u, ∫ t in (0 : ℝ)..1, a i * a j * t ^ (m * i + m * j) :=
          intsum u _ (fun _ => by fun_prop)
        _ = _ := by simp only [intpow, Nat.cast_add, Nat.cast_mul]

private theorem gram_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ℕ) (hu : ∀ k, k ∉ u → oddLevel f k = 0) (m : ℕ) :
    gram u (oddLevel f) m ≤ 1 := by
  classical
  rw [← gram_integral]
  calc
    _ ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · apply Continuous.intervalIntegrable
        fun_prop
      · exact continuous_const.intervalIntegrable _ _
      · intro t ht
        have h := odd_bound f hf u hu (t ^ m) (pow_nonneg ht.1 _)
          (pow_le_one₀ ht.1 ht.2)
        simp only [← pow_mul] at h
        simpa only [← sq, sq_abs, one_pow] using mul_self_le_mul_self (abs_nonneg _) h
    _ = 1 := by simp

theorem singleton_spectral_product (f : Cube ι → ℝ) (hf : IsBoolean f)
    (K : Finset ℕ) (h1 : 1 ∉ K)
    (hK : ∀ k, k ≠ 1 → k ∉ K → oddLevel f k = 0) (m : ℕ) :
    (singletonSum f * ∏ k ∈ K,
      (((m : ℝ) * k - m) / ((m : ℝ) * k + m + 1))) ^ 2 ≤ 2 * (m : ℝ) + 1 := by
  classical
  have hz (k : ℕ) (hk : k ∉ insert 1 K) : oddLevel f k = 0 := by
    simp only [Finset.mem_insert, not_or] at hk
    exact hK k hk.1 hk.2
  have h := (div_le_iff₀ (show 0 < 2 * (m : ℝ) + 1 by positivity)).mp
    ((gram_filter K m (oddLevel f) h1).trans (gram_bound f hf _ hz m))
  simpa only [level_one, notch, Nat.cast_one, mul_one, one_mul] using h

private theorem gram_many (u K : Finset ℕ) (m : ℕ) (a : ℕ → ℝ) :
    gram u (fun i => a i * ∏ k ∈ K, notch m k i) m ≤ gram u a m := by
  classical
  induction K using Finset.induction_on generalizing a with
  | empty => simp
  | @insert k S hk ih =>
    calc
      _ = gram u (fun i => (a i * notch m k i) * ∏ j ∈ S, notch m j i) m := by
        simp only [Finset.prod_insert hk, mul_assoc]
      _ ≤ gram u (fun i => a i * notch m k i) m := ih _
      _ ≤ gram u a m := gram_contract u a m k

theorem spectral_notch_moment (f : Cube ι → ℝ) (hf : IsBoolean f)
    (K : Finset ℕ) (m j : ℕ) :
    (2 * (m : ℝ) * j + 1) *
      (∑ i ∈ Finset.range (fourierDegree f + 1),
        (oddLevel f i * ∏ k ∈ K, notch m k i) /
          ((m : ℝ) * j + (m : ℝ) * i + 1)) ^ 2 ≤ 1 := by
  classical
  let u := Finset.range (fourierDegree f + 1)
  let b (i : ℕ) := oddLevel f i * ∏ k ∈ K, notch m k i
  have hu (k : ℕ) (hk : k ∉ u) : oddLevel f k = 0 := by
    apply above_degree
    simp only [u, Finset.mem_range, not_lt] at hk
    omega
  have hb : gram u b m ≤ 1 :=
    (gram_many u K m (oddLevel f)).trans (gram_bound f hf u hu m)
  have hpos : 0 ≤ gram u (fun i => b i * notch m j i) m := by
    rw [← gram_integral]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  change (2 * (m : ℝ) * j + 1) *
    (∑ i ∈ u, b i / ((m : ℝ) * j + (m : ℝ) * i + 1)) ^ 2 ≤ 1
  rw [gram_split u b m j] at hb
  linarith only [hb, hpos]

private theorem dilation_filter (u K : Finset ℕ) (a : ℕ → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (H : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → |∑ i ∈ u, a i * z ^ i| ≤ 1) :
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      |∑ i ∈ u, (a i * ∏ k ∈ K, (r ^ i - r ^ k)) * z ^ i| ≤
        ∏ k ∈ K, (1 + r ^ k) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using H
  | @insert k K hk ih =>
    intro z hz hz'
    let b (i : ℕ) := a i * ∏ j ∈ K, (r ^ i - r ^ j)
    let T := ∏ j ∈ K, (1 + r ^ j)
    let F (t : ℝ) := ∑ i ∈ u, b i * t ^ i
    have he : (∑ i ∈ u, (a i * ∏ j ∈ insert k K, (r ^ i - r ^ j)) * z ^ i) =
        F (r*z) - r^k * F z := by
      dsimp only [F]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.prod_insert hk, mul_pow]
      dsimp only [b]
      ring
    have hA : |F (r*z)| ≤ T :=
      ih (r*z) (mul_nonneg hr hz) (by
        nlinarith only [hz', mul_nonneg (sub_nonneg.mpr hr') hz])
    have hB : |F z| ≤ T := ih z hz hz'
    rw [he, Finset.prod_insert hk]
    calc
      _ ≤ |F (r*z)| + |r^k * F z| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (F (r*z)) (-(r^k * F z))
      _ = |F (r*z)| + r^k * |F z| := by rw [abs_mul, abs_of_nonneg (pow_nonneg hr k)]
      _ ≤ T + r^k * T := add_le_add hA (mul_le_mul_of_nonneg_left hB (pow_nonneg hr k))
      _ = (1 + r^k) * T := by ring

/-- Only sign changes need be filtered: the unselected nonlinear levels
may carry arbitrary mass of the indicated sign. -/
theorem dilation_sign_product (f : Cube ι → ℝ) (hf : IsBoolean f)
    (K : Finset ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : ∀ i : ℕ, i ≠ 1 → 0 ≤ oddLevel f i * ∏ k ∈ K, (r ^ i - r ^ k)) :
    singletonSum f * (∏ k ∈ K, (r - r ^ k)) ≤ ∏ k ∈ K, (1 + r ^ k) := by
  classical
  let u := insert 1 (Finset.range (fourierDegree f + 1))
  have hm : 1 ∈ u := Finset.mem_insert_self _ _
  have hu (k : ℕ) (hk : k ∉ u) : oddLevel f k = 0 := by
    apply above_degree
    simp only [u, Finset.mem_insert, Finset.mem_range, not_or, not_lt] at hk
    omega
  let b (i : ℕ) := oddLevel f i * ∏ k ∈ K, (r ^ i - r ^ k)
  have h := dilation_filter u K (oddLevel f) r hr hr' (odd_bound f hf u hu) 1
    (by norm_num) le_rfl
  simp only [one_pow, mul_one] at h
  have low : b 1 ≤ ∑ i ∈ u, b i := by
    rw [← Finset.sum_erase_add u b hm]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i hi => hs i (Finset.mem_erase.mp hi).1)
  calc
    _ = b 1 := by simp only [b, level_one, pow_one]
    _ ≤ ∑ i ∈ u, b i := low
    _ ≤ _ := (le_abs_self _).trans h

/-- No degree-nine-or-higher counterexample can have a nonpositive
signed Fourier mass on every odd level from five onwards. -/
theorem sharp_of_nonpositive_tail (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : 9 ≤ fourierDegree f) (htail : ∀ i, 3 < i → oddLevel f i ≤ 0) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  have he (i : ℕ) (hi : i = 0 ∨ i = 2) : oddLevel f i = 0 := by
    unfold oddLevel
    apply Finset.sum_eq_zero
    intro s _
    split_ifs with hs
    · rcases hi with h | h <;> norm_num [hs, h]
    · rfl
  have cond (i : ℕ) (hi : i ≠ 1) : 0 ≤ oddLevel f i *
      ∏ k ∈ ({3} : Finset ℕ), ((1/2 : ℝ) ^ i - (1/2 : ℝ) ^ k) := by
    rw [Finset.prod_singleton]
    rcases lt_trichotomy i 3 with h | h | h
    · rw [he i (by omega), zero_mul]
    · simp [h]
    · apply mul_nonneg_of_nonpos_of_nonpos (htail i h)
      exact sub_nonpos.mpr (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2 : ℝ))
        (by norm_num) h.le)
  have hh := dilation_sign_product f hf {3} (1/2) (by norm_num) (by norm_num) cond
  norm_num at hh
  calc
    singletonSum f ≤ 3 := by linarith
    _ = Real.sqrt (9 : ℝ) := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast hd)

end OddSpectrumGram
```
