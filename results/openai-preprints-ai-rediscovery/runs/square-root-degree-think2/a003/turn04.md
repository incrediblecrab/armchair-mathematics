```lean
namespace ActiveOddMask

variable {ι : Type*} [Fintype ι]

private theorem bias_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (b : ι → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    |∑ s : Finset ι, fourierCoeff f s * ∏ i ∈ s, b i| ≤ 1 := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have expand (x : Cube ι) : CylinderCharge.density b x =
      ∑ s : Finset ι, (∏ i ∈ s, b i) * character s x := by
    rw [CylinderCharge.density, Finset.prod_one_add]
    simp [character, Finset.prod_mul_distrib]
  have moment : (∑ s : Finset ι, fourierCoeff f s * ∏ i ∈ s, b i) =
      average (fun x => f x * CylinderCharge.density b x) := by
    calc
      _ = ∑ s : Finset ι, c⁻¹ * ∑ x : Cube ι,
            f x * ((∏ i ∈ s, b i) * character s x) := by
        apply Finset.sum_congr rfl
        intro s _
        change (c⁻¹ * ∑ x, f x * character s x) * _ = _
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [average, c, expand, Finset.mul_sum]
  have mass : average (fun x => CylinderCharge.density b x) = 1 := by
    simpa [character] using CylinderCharge.density_character b (∅ : Finset ι)
  have pos (x : Cube ι) : 0 ≤ CylinderCharge.density b x := by
    unfold CylinderCharge.density
    apply Finset.prod_nonneg
    intro i _
    obtain ⟨lo, hi⟩ := abs_le.mp (hb i)
    cases h : x i <;> simp [sign, h] <;> linarith
  have mono (u v : Cube ι → ℝ) (hu : ∀ x, u x ≤ v x) :
      average u ≤ average v := by
    unfold average
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hu x) (by positivity)
  have low := mono (fun x => -CylinderCharge.density b x)
    (fun x => f x * CylinderCharge.density b x) (by
      intro x
      rcases hf x with h | h <;> simp [h] <;> linarith only [pos x])
  have high := mono (fun x => f x * CylinderCharge.density b x)
    (fun x => CylinderCharge.density b x) (by
      intro x
      rcases hf x with h | h <;> simp [h] <;> linarith only [pos x])
  have negmass : average (fun x => -CylinderCharge.density b x) =
      -(average (fun x => CylinderCharge.density b x)) := by
    simp [average, Finset.sum_neg_distrib]
  rw [negmass, mass] at low
  rw [mass] at high
  exact moment ▸ abs_le.mpr ⟨low, high⟩

noncomputable def polarity (f : Cube ι → ℝ) (i : ι) : ℝ :=
  if fourierCoeff f {i} < 0 then -1 else 1

/-- Only negative odd coefficients, after aligning the singletons, can
allow the singleton mass of a coordinate projection to exceed one. -/
theorem signed_projection_bound (f : Cube ι → ℝ) (hf : IsBoolean f) (J : Finset ι)
    (good : ∀ s : Finset ι, s ⊆ J → 2 ≤ s.card → ¬ Even s.card →
      0 ≤ fourierCoeff f s * ∏ i ∈ s, polarity f i) :
    (∑ i ∈ J, |fourierCoeff f {i}|) ≤ 1 := by
  classical
  let b (i : ι) : ℝ := if i ∈ J then polarity f i else 0
  have hb (i : ι) : |b i| ≤ 1 := by
    dsimp [b, polarity]
    split_ifs <;> norm_num
  have p := (abs_le.mp (bias_bound f hf b hb)).2
  have q := (abs_le.mp (bias_bound f hf (fun i => -b i) (by simpa using hb))).1
  let v (s : Finset ι) (u : ι → ℝ) := fourierCoeff f s * ∏ i ∈ s, u i
  have negprod (s : Finset ι) :
      (∏ i ∈ s, -b i) = (-1 : ℝ)^s.card * (∏ i ∈ s, b i) := by
    calc
      _ = ∏ i ∈ s, ((-1 : ℝ) * b i) :=
        Finset.prod_congr rfl fun i _ => (neg_one_mul _).symm
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have row (s : Finset ι) :
      (∑ i ∈ J, if s = {i} then 2 * |fourierCoeff f {i}| else 0) ≤
        v s b - v s (fun i => -b i) := by
    by_cases one : s.card = 1
    · apply le_of_eq
      symm
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp one
      by_cases hj : i ∈ J
      · by_cases ht : fourierCoeff f {i} < 0
        · simp [v, b, polarity, hj, ht, abs_of_neg ht] <;> ring
        · simp [v, b, polarity, hj, ht, abs_of_nonneg (le_of_not_gt ht)] <;> ring
      · simp [v, b, hj]
    · have ns (i : ι) : s ≠ {i} := by
        intro h
        simp [h] at one
      simp only [ns, ite_false, Finset.sum_const_zero, v, negprod]
      by_cases even : Even s.card
      · simp [even.neg_one_pow]
      · by_cases sub : s ⊆ J
        · have nz : s.card ≠ 0 := by
            intro hz
            exact even (hz ▸ (show Even (0 : ℕ) from ⟨0, rfl⟩))
          have pe : (∏ i ∈ s, b i) = ∏ i ∈ s, polarity f i :=
            Finset.prod_congr rfl (fun i hi => if_pos (sub hi))
          have scalar : (-1 : ℝ)^s.card ≤ 1 := calc
            _ ≤ |(-1 : ℝ)^s.card| := le_abs_self _
            _ = 1 := by simp [abs_pow]
          rw [pe]
          nlinarith only [mul_le_mul_of_nonneg_right scalar (good s sub (by omega) even)]
        · obtain ⟨i, hi, hj⟩ : ∃ i ∈ s, i ∉ J := by
            by_contra! hall
            exact sub (fun i hi => hall i hi)
          have zero : (∏ j ∈ s, b j) = 0 :=
            Finset.prod_eq_zero hi (by simp [b, hj])
          simp [zero]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ => row s)
  have lhs : (∑ s : Finset ι, ∑ i ∈ J,
      if s = {i} then 2 * |fourierCoeff f {i}| else 0) =
      2 * ∑ i ∈ J, |fourierCoeff f {i}| := by
    rw [Finset.sum_comm]
    simp [Finset.mul_sum]
  rw [lhs, Finset.sum_sub_distrib] at h
  change (∑ s : Finset ι, v s b) ≤ 1 at p
  change -1 ≤ ∑ s : Finset ι, v s (fun i => -b i) at q
  linarith only [p, q, h]

theorem projection_bound (f : Cube ι → ℝ) (hf : IsBoolean f) (J : Finset ι)
    (vanish : ∀ s : Finset ι, s ⊆ J → 2 ≤ s.card → ¬ Even s.card →
      fourierCoeff f s = 0) :
    (∑ i ∈ J, |fourierCoeff f {i}|) ≤ 1 := by
  apply signed_projection_bound f hf J
  intro s sub two odd
  simp [vanish s sub two odd]

theorem small_excess_weighted (f : Cube ι → ℝ) (hf : IsBoolean f)
    (η : ℝ) (hη : 0 ≤ η) (m : ℕ)
    (gran : ∀ i, fourierCoeff f {i} ≠ 0 → η ≤ |fourierCoeff f {i}|)
    (size : ∀ s : Finset ι, (∀ i ∈ s, fourierCoeff f {i} ≠ 0) →
      2 ≤ s.card → ¬ Even s.card → fourierCoeff f s ≠ 0 → m ≤ s.card)
    (excess : (∑ i, |fourierCoeff f {i}|) ≤ 1 + η * (((m : ℝ) - 1) / 2))
    (r : ι → ℝ)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ 1) :
    (∑ i, |fourierCoeff f {i}| * |r i|) ≤ 1 := by
  classical
  let a (i : ι) := |fourierCoeff f {i}|
  let J := Finset.univ.filter (fun i : ι => fourierCoeff f {i} ≠ 0)
  have mem (i : ι) : i ∈ J ↔ fourierCoeff f {i} ≠ 0 := by simp [J]
  have single (i : ι) (hi : i ∈ J) : |r i| ≤ 1 := by
    have h : r i ^ 2 ≤ 1 := by simpa using cap {i} ((mem i).mp hi)
    nlinarith only [h, sq_abs (r i), sq_nonneg (|r i| - 1)]
  have nonneg (i : ι) : 0 ≤ a i * (1 - |r i|) := by
    by_cases hi : i ∈ J
    · exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (single i hi))
    · have hz : fourierCoeff f {i} = 0 := by simpa [mem] using hi
      simp [a, hz]
  have total : (∑ i, a i * |r i|) + (∑ i, a i * (1 - |r i|)) = ∑ i, a i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∑ i, a i * |r i|) ≤ 1
  by_cases small : (∑ i, a i) ≤ 1
  · have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nonneg i)
    linarith only [total, small, h]
  have sumJ : (∑ i ∈ J, a i) = ∑ i, a i := by
    apply Finset.sum_subset (Finset.subset_univ J)
    intro i _ hi
    have hz : fourierCoeff f {i} = 0 := by simpa [mem] using hi
    simp [a, hz]
  obtain ⟨s, sub, two, odd, nz⟩ : ∃ s : Finset ι, s ⊆ J ∧ 2 ≤ s.card ∧
      ¬ Even s.card ∧ fourierCoeff f s ≠ 0 := by
    by_contra hn
    have h := projection_bound f hf J (by
      intro s sub two odd
      by_contra nz
      exact hn ⟨s, sub, two, odd, nz⟩)
    exact small (sumJ ▸ h)
  have card : (m : ℝ) ≤ s.card := by
    exact_mod_cast size s (fun i hi => (mem i).mp (sub hi)) two odd nz
  have pt (i : ι) : 2 * |r i| ≤ r i ^ 2 + 1 := by
    nlinarith only [sq_abs (r i), sq_nonneg (|r i| - 1)]
  have len : ((m : ℝ) - 1) / 2 ≤ ∑ i ∈ s, (1 - |r i|) := by
    have h := Finset.sum_le_sum (s := s) (fun i _ => pt i)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one] at h
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith only [h, card, cap s nz]
  have loss : η * (((m : ℝ) - 1) / 2) ≤ ∑ i, a i * (1 - |r i|) := by
    calc
      _ ≤ η * ∑ i ∈ s, (1 - |r i|) := mul_le_mul_of_nonneg_left len hη
      _ = ∑ i ∈ s, η * (1 - |r i|) := Finset.mul_sum ..
      _ ≤ ∑ i ∈ s, a i * (1 - |r i|) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (gran i ((mem i).mp (sub hi)))
          (sub_nonneg.mpr (single i (sub hi)))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i _ _ => nonneg i)
  change (∑ i, a i) ≤ _ at excess
  linarith only [total, loss, excess]

def Destructive (f : Cube ι → ℝ) (s : Finset ι) : Prop :=
  (∀ i ∈ s, fourierCoeff f {i} ≠ 0) ∧ 2 ≤ s.card ∧ ¬ Even s.card ∧
    fourierCoeff f s * (∏ i ∈ s, polarity f i) < 0

theorem integral_cover_bound (f : Cube ι → ℝ) (hf : IsBoolean f) (T : Finset ι)
    (hit : ∀ s, Destructive f s → ∃ i ∈ s, i ∈ T) :
    (∑ i, |fourierCoeff f {i}|) ≤ 1 + ∑ i ∈ T, |fourierCoeff f {i}| := by
  classical
  let J := Finset.univ.filter (fun i : ι => i ∉ T ∧ fourierCoeff f {i} ≠ 0)
  have mem (i : ι) : i ∈ J ↔ i ∉ T ∧ fourierCoeff f {i} ≠ 0 := by simp [J]
  have H := signed_projection_bound f hf J (by
    intro s sub two odd
    by_contra! hn
    obtain ⟨i, hi, ht⟩ := hit s ⟨fun i hi => ((mem i).mp (sub hi)).2, two, odd, hn⟩
    exact ((mem i).mp (sub hi)).1 ht)
  have out : (∑ i ∈ J, |fourierCoeff f {i}|) =
      ∑ i ∈ Finset.univ \ T, |fourierCoeff f {i}| := by
    apply Finset.sum_subset
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, ((mem i).mp hi).1⟩
    · intro i hi hj
      have hz : fourierCoeff f {i} = 0 := by
        by_contra nz
        exact hj ((mem i).mpr ⟨(Finset.mem_sdiff.mp hi).2, nz⟩)
      simp [hz]
  rw [out] at H
  calc
    _ = (∑ i ∈ Finset.univ \ T, |fourierCoeff f {i}|) +
        ∑ i ∈ T, |fourierCoeff f {i}| := (Finset.sum_sdiff (Finset.subset_univ T)).symm
    _ ≤ _ := add_le_add_right H _

private theorem mask_loss (s : Finset ι) (r : ι → ℝ)
    (cap : (∑ i ∈ s, r i ^ 2) ≤ 1) :
    (s.card : ℝ) - Real.sqrt s.card ≤ ∑ i ∈ s, max 0 (1 - |r i|) := by
  classical
  by_cases hs : s = ∅
  · simp [hs]
  let t := Real.sqrt (s.card : ℝ)
  have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  have hk : 0 < (s.card : ℝ) := by exact_mod_cast hn
  have ht : 0 < t := Real.sqrt_pos.2 hk
  have ht2 : t^2 = (s.card : ℝ) := Real.sq_sqrt hk.le
  have each (i : ι) : (2*t) * |r i| ≤ (s.card : ℝ) * r i^2 + 1 := by
    have he : (t * |r i|)^2 = (s.card : ℝ) * r i^2 := by rw [mul_pow, ht2, sq_abs]
    nlinarith only [he, sq_nonneg (t * |r i| - 1)]
  have h := Finset.sum_le_sum (s := s) (fun i _ => each i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h
  have bound : (∑ i ∈ s, |r i|) ≤ t := by
    apply le_of_mul_le_mul_left (a := 2*t) _ (by positivity)
    nlinarith only [h, ht2, mul_le_mul_of_nonneg_left cap hk.le]
  calc
    _ ≤ (s.card : ℝ) - ∑ i ∈ s, |r i| := sub_le_sub_left bound _
    _ = ∑ i ∈ s, (1 - |r i|) := by simp [Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => le_max_right _ _)

/-- A weighted win requires a strict gap between a fractional deletion cost
and every integral hitting cost for the destructive odd masks. The fractional
deletions must meet the stronger cardinality cuts on *every subset* of every
supported mask, including masks with positive coefficients or even size. -/
theorem fractional_obstruction (f : Cube ι → ℝ) (hf : IsBoolean f) (r : ι → ℝ)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ 1)
    (win : 1 < ∑ i, |fourierCoeff f {i}| * |r i|) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      (∀ s, fourierCoeff f s ≠ 0 → ∀ u : Finset ι, u ⊆ s →
        (u.card : ℝ) - Real.sqrt u.card ≤ ∑ i ∈ u, z i) ∧
      ∀ T : Finset ι, (∀ s, Destructive f s → ∃ i ∈ s, i ∈ T) →
        (∑ i, |fourierCoeff f {i}| * z i) < ∑ i ∈ T, |fourierCoeff f {i}| := by
  classical
  let z (i : ι) := max 0 (1 - |r i|)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith only [abs_nonneg (r i)])⟩
  · intro s nz u sub
    have hu : (∑ i ∈ u, r i^2) ≤ ∑ i ∈ s, r i^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg _)
    exact mask_loss u r (hu.trans (cap s nz))
  · intro T hit
    have point (i : ι) : |fourierCoeff f {i}| * z i + |fourierCoeff f {i}| * |r i| =
        |fourierCoeff f {i}| := by
      by_cases hz : fourierCoeff f {i} = 0
      · simp [hz]
      · have h : r i ^ 2 ≤ 1 := by simpa using cap {i} hz
        have hn : |r i| ≤ 1 := by
          nlinarith only [h, sq_abs (r i), sq_nonneg (|r i| - 1)]
        rw [show z i = 1 - |r i| from max_eq_right (sub_nonneg.mpr hn)]
        ring
    have total : (∑ i, |fourierCoeff f {i}| * z i) +
        (∑ i, |fourierCoeff f {i}| * |r i|) = ∑ i, |fourierCoeff f {i}| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => point i)
    linarith only [total, win, integral_cover_bound f hf T hit]

end ActiveOddMask
```
