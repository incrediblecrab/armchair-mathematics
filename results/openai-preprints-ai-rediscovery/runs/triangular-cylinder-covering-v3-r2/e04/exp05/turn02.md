```lean
noncomputable def incidentRepairRadius (t : Fin 3 → ℝ) : ℝ :=
  max 0 (min (t 0) (min (t 1) (min (t 2) (((∑ i, t i) - 1) / 2))))

theorem incidentRepair_allocation (t : Fin 3 → ℝ)
    (ht : ∀ i, t i ≤ 1) (hp : 0 < incidentRepairRadius t) :
    ∃ w : Fin 3 → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ t i - incidentRepairRadius t) ∧
      ∑ i, w i = 1 - incidentRepairRadius t := by
  let d := ((∑ i, t i) - 1) / 2
  let r := min (t 0) (min (t 1) (min (t 2) d))
  have hr : 0 < r := by
    by_contra! hn
    have hz : incidentRepairRadius t = 0 := max_eq_left hn
    linarith only [hp, hz]
  have he : incidentRepairRadius t = r := max_eq_right hr.le
  rw [he]
  have h₀ : r ≤ t 0 := min_le_left _ _
  have h' : r ≤ min (t 1) (min (t 2) d) := min_le_right _ _
  have h₁ := h'.trans (min_le_left _ _)
  have h'' := h'.trans (min_le_right _ _)
  have h₂ := h''.trans (min_le_left _ _)
  have hd : r ≤ (t 0 + t 1 + t 2 - 1) / 2 := by
    simpa only [d, Fin.sum_univ_three] using h''.trans (min_le_right _ _)
  let b := min (t 1 - r) (1 - t 0)
  have hb : 0 ≤ b := le_min (sub_nonneg.mpr h₁) (sub_nonneg.mpr (ht 0))
  refine ⟨![t 0 - r, b, 1 - t 0 - b], ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ t 0 - r ∧ t 0 - r ≤ t 0 - r
      exact ⟨sub_nonneg.mpr h₀, le_rfl⟩
    · change 0 ≤ b ∧ b ≤ t 1 - r
      exact ⟨hb, min_le_left _ _⟩
    · change 0 ≤ 1 - t 0 - b ∧ 1 - t 0 - b ≤ t 2 - r
      refine ⟨sub_nonneg.mpr (min_le_right _ _), ?_⟩
      dsimp only [b]
      rcases le_total (t 1 - r) (1 - t 0) with h | h
      · rw [min_eq_left h]
        linarith only [hd]
      · rw [min_eq_right h]
        linarith only [h₂]
  · rw [Fin.sum_univ_three]
    change t 0 - r + b + (1 - t 0 - b) = 1 - r
    ring

def incidentSimplex : Set (Fin 3 → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ (∑ j, p j) ≤ 1}

noncomputable def incidentScore (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1 - (∑ j, p j) + p i

theorem incidentRepair_closed_copy (t : Fin 3 → ℝ) (ht : ∀ i, t i ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (hsr : s < incidentRepairRadius t) :
    ∃ q : Fin 3 → ℝ, ∀ p ∈ incidentSimplex,
      q + s • p ∈ incidentSimplex ∧ ∀ i, incidentScore (q + s • p) i < t i := by
  let r := incidentRepairRadius t
  obtain ⟨w, hw, hwSum⟩ := incidentRepair_allocation t ht (hs.trans_lt hsr)
  let q : Fin 3 → ℝ := fun i => w i + (r - s) / 3
  have hq : ∑ j, q j = 1 - s := by
    dsimp only [q]
    rw [Finset.sum_add_distrib, hwSum]
    simp [r] <;> ring
  refine ⟨q, ?_⟩
  intro p hp
  have hp₀ := hp.1
  have hp₁ := hp.2
  have hsum : ∑ j, (q + s • p) j = 1 - s + s * ∑ j, p j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq]
  constructor
  · refine ⟨fun i => ?_, ?_⟩
    · change 0 ≤ w i + (r - s) / 3 + s * p i
      exact add_nonneg (add_nonneg (hw i).1 (div_nonneg (sub_nonneg.mpr hsr.le)
        (by norm_num))) (mul_nonneg hs (hp₀ i))
    · rw [hsum]
      linarith only [mul_le_mul_of_nonneg_left hp₁ hs]
  · intro i
    have hpi : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => hp₀ j) (Finset.mem_univ i)
    unfold incidentScore
    rw [hsum]
    change 1 - (1 - s + s * ∑ j, p j) + (w i + (r - s) / 3 + s * p i) < t i
    change s < r at hsr
    have hwi : w i ≤ t i - r := (hw i).2
    linarith only [hwi, hsr, mul_le_mul_of_nonneg_left hpi hs]

theorem incidentThreshold_closed_copy (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (p : Fin 3 → ℝ) (hp : p ∈ incidentSimplex) (i : Fin 3) :
    (1 - a) • p ∈ incidentSimplex ∧ a ≤ incidentScore ((1 - a) • p) i := by
  have h := sub_nonneg.mpr ha.2
  have hsum : ∑ j, ((1 - a) • p) j ≤ 1 - a := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2 h
  have hpos (j : Fin 3) : 0 ≤ ((1 - a) • p) j := mul_nonneg h (hp.1 j)
  refine ⟨⟨hpos, hsum.trans (by linarith only [ha.1])⟩, ?_⟩
  unfold incidentScore
  linarith only [hsum, hpos i]

#find Measure.hausdorffMeasure _ (_ '' _) = _
#find Measure.hausdorffMeasure _ (_ '' _) ≤ _
#find Measure.euclideanHausdorffMeasure _ = _ • _
#find Measure.euclideanHausdorffMeasure _ (_ '' _) = _
```
