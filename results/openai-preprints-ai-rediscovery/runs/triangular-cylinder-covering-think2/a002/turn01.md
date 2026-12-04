```lean
theorem simplex_mixed_box_exact_chord_capacity
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (p n : ι → ℝ) (h : κ → ι → ℝ) (w : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i)
    (hp₁ : ∑ i, p i = 1) (hn₁ : ∑ i, n i = 1)
    (hdis : ∀ i, p i * n i = 0)
    (hh : ∀ k i, 0 ≤ h k i) (hw : ∀ k, 0 ≤ w k)
    (hw₁ : ∑ k, w k ≤ 1) :
    let Δ := {x : ι → ℝ | (∑ i, x i) = 1 ∧ ∀ i, 0 ≤ x i}
    let reach (k : κ) (v : ι → ℝ) :=
      min 1 (Finset.univ.inf' Finset.univ_nonempty
        (fun i => if v i = 0 then 1 else h k i / v i))
    let C (k : κ) (x : ι → ℝ) (L : ℝ) :=
      {t : ℝ | t ∈ Icc 0 L ∧ ∀ i, x i + t * (p i - n i) ≤ h k i}
    IsGreatest
      {s : ℝ | ∃ (x : ι → ℝ) (L : ℝ), 0 ≤ L ∧ x ∈ Δ ∧
        (fun i => x i + L * (p i - n i)) ∈ Δ ∧
        s = L + ∑ k, w k * (volume (C k x L)).toReal}
      (1 + ∑ k, w k * max (reach k p + reach k n - 1) 0) := by
  classical
  intro Δ reach C
  have hinf (f : ι → ℝ) (a : ℝ) :
      a ≤ Finset.univ.inf' Finset.univ_nonempty f ↔ ∀ i, a ≤ f i := by
    constructor
    · intro H i
      exact H.trans (Finset.inf'_le f (Finset.mem_univ i))
    · intro H
      apply Finset.le_inf'
      exact fun i _ => H i
  have reach_le (k : κ) (v : ι → ℝ) : reach k v ≤ 1 := min_le_left _ _
  have reach_spec (k : κ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
      (t : ℝ) (ht : t ≤ 1) :
      t ≤ reach k v ↔ ∀ i, t * v i ≤ h k i := by
    change t ≤ min 1 (Finset.univ.inf' Finset.univ_nonempty _) ↔ _
    rw [le_min_iff, and_iff_right ht, hinf]
    apply forall_congr'
    intro i
    by_cases hi : v i = 0
    · simp [hi, ht, hh k i]
    · have hpos : 0 < v i := lt_of_le_of_ne (hv i) (Ne.symm hi)
      simp [hi, le_div_iff₀ hpos]
  have interval_price (a b : ℝ) :
      (volume (Icc a b)).toReal = max (b - a) 0 := by
    rw [Real.volume_Icc]
    rcases le_total 0 (b - a) with H | H
    · rw [ENNReal.toReal_ofReal H, max_eq_left H]
    · rw [ENNReal.ofReal_of_nonpos H, ENNReal.toReal_zero, max_eq_right H]
  have bound (x : ι → ℝ) (L : ℝ) (hx : x ∈ Δ)
      (he : (fun i => x i + L * (p i - n i)) ∈ Δ) :
      L ≤ 1 ∧ ∀ k, C k x L ⊆ Icc (L - reach k n) (reach k p) := by
    have hx₀ : ∀ i, 0 ≤ x i := hx.2
    have he₀ : ∀ i, 0 ≤ x i + L * (p i - n i) := he.2
    have lower (i : ι) : L * n i ≤ x i := by
      rcases mul_eq_zero.mp (hdis i) with hi | hi
      · have H := he₀ i
        rw [hi] at H
        linarith
      · simpa [hi] using hx₀ i
    have HL := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lower i)
    have hx₁ : ∑ i, x i = 1 := hx.1
    rw [← Finset.mul_sum, hn₁, mul_one, hx₁] at HL
    refine ⟨HL, ?_⟩
    intro k t ht
    obtain ⟨htI, hcap⟩ :
        t ∈ Icc 0 L ∧ ∀ i, x i + t * (p i - n i) ≤ h k i := ht
    have ht₀ := htI.1
    have htL := htI.2
    have hN : L - t ≤ reach k n := by
      apply (reach_spec k n hn _ (by linarith)).2
      intro i
      nlinarith only [hcap i, lower i, mul_nonneg ht₀ (hp i)]
    refine ⟨by linarith only [hN], (reach_spec k p hp _ (htL.trans HL)).2 ?_⟩
    intro i
    nlinarith only [hcap i, lower i, mul_nonneg (sub_nonneg.mpr htL) (hn i)]
  have hstart : n ∈ Δ := ⟨hn₁, hn⟩
  have hend : (fun i => n i + 1 * (p i - n i)) ∈ Δ := by
    have E : (fun i => n i + 1 * (p i - n i)) = p := by
      funext i
      ring
    rw [E]
    exact ⟨hp₁, hp⟩
  have full (k : κ) : C k n 1 = Icc (1 - reach k n) (reach k p) := by
    apply Set.Subset.antisymm ((bound n 1 hstart hend).2 k)
    intro t ht
    have ht₀ : 0 ≤ t := by linarith only [ht.1, reach_le k n]
    have ht₁ := ht.2.trans (reach_le k p)
    have hP := (reach_spec k p hp t ht₁).1 ht.2
    have hN := (reach_spec k n hn (1 - t) (by linarith only [ht₀])).1
      (by linarith only [ht.1])
    refine ⟨⟨ht₀, ht₁⟩, fun i => ?_⟩
    rcases mul_eq_zero.mp (hdis i) with hi | hi
    · rw [hi]
      nlinarith only [hN i]
    · simpa [hi] using hP i
  let bonus (k : κ) := max (reach k p + reach k n - 1) 0
  change IsGreatest _ (1 + ∑ k, w k * bonus k)
  constructor
  · refine ⟨n, 1, zero_le_one, hstart, hend, ?_⟩
    apply congrArg (fun a : ℝ => 1 + a)
    apply Finset.sum_congr rfl
    intro k _
    rw [full, interval_price]
    have E : reach k p - (1 - reach k n) = reach k p + reach k n - 1 := by ring
    rw [E]
  · rintro s ⟨x, L, _, hx, he, rfl⟩
    obtain ⟨HL, HS⟩ := bound x L hx he
    have hsingle (k : κ) : (volume (C k x L)).toReal ≤ (1 - L) + bonus k := by
      calc
        _ ≤ (volume (Icc (L - reach k n) (reach k p))).toReal :=
          ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
            (measure_mono (HS k))
        _ = max (reach k p - (L - reach k n)) 0 := interval_price _ _
        _ ≤ _ := by
          apply max_le
          · linarith only [le_max_left (reach k p + reach k n - 1) (0 : ℝ),
              show bonus k = max (reach k p + reach k n - 1) 0 from rfl]
          · exact add_nonneg (sub_nonneg.mpr HL) (le_max_right _ _)
    have H := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      mul_le_mul_of_nonneg_left (hsingle k) (hw k)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at H
    have H' := mul_le_mul_of_nonneg_right hw₁ (sub_nonneg.mpr HL)
    linarith only [H, H']
```
