```lean
open Set MeasureTheory

private abbrev stripeTriple := (ℝ × ℝ) × ℝ

-- In folded coordinates the four barycentric coordinates are a,b,c,1-a-b-c.
private def stripeBox (h : ℝ) : Set stripeTriple :=
  {p | p.1.1 ∈ Icc 0 h ∧ p.1.2 ∈ Icc 0 h ∧
       p.2 ∈ Icc 0 h ∧ 1-p.1.1-p.1.2-p.2 ∈ Icc 0 h}

private lemma stripeBox_meas (h : ℝ) : MeasurableSet (stripeBox h) := by
  have H (f : stripeTriple → ℝ) (hf : Continuous f) :
      MeasurableSet (f ⁻¹' Icc 0 h) := hf.measurable measurableSet_Icc
  exact (H _ (by fun_prop)).inter ((H _ (by fun_prop)).inter
    ((H _ (by fun_prop)).inter (H _ (by fun_prop))))

private lemma stripeBox_fiber (h a b : ℝ) :
    volume (Prod.mk (a,b) ⁻¹' stripeBox h) =
      if a ∈ Icc 0 h ∧ b ∈ Icc 0 h then
        ENNReal.ofReal (min h (1-a-b) - max 0 (1-a-b-h))
      else 0 := by
  classical
  by_cases H : a ∈ Icc 0 h ∧ b ∈ Icc 0 h
  · rw [if_pos H, ← Real.volume_Icc]
    congr 1
    ext c
    change (_ ∧ _ ∧ (0 ≤ c ∧ c ≤ h) ∧ (0 ≤ 1-a-b-c ∧ 1-a-b-c ≤ h)) ↔
      max 0 (1-a-b-h) ≤ c ∧ c ≤ min h (1-a-b)
    simp only [H.1, H.2, true_and, max_le_iff, le_min_iff]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩
  · rw [if_neg H]
    have he : Prod.mk (a,b) ⁻¹' stripeBox h = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact H ⟨hc.1,hc.2.1⟩
    rw [he,measure_empty]

-- This is the pair-marginal estimate for density 1_T + 1_medial.
private lemma stripeBox_pair_le (a b : ℝ) :
    volume (Prod.mk (a,b) ⁻¹' stripeBox 1) +
      volume (Prod.mk (a,b) ⁻¹' stripeBox (1/2)) ≤ 1 := by
  classical
  have H (h : ℝ) : volume (Prod.mk (a,b) ⁻¹' stripeBox h) ≤
      ENNReal.ofReal (max 0 (min h (1-a-b) - max 0 (1-a-b-h))) := by
    rw [stripeBox_fiber]
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · exact zero_le _
  refine (add_le_add (H 1) (H (1/2))).trans ?_
  rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total (1-a-b) 0 with h|h
  · simp [min_eq_right (show 1-a-b ≤ 1 by linarith),
      min_eq_right (show 1-a-b ≤ 1/2 by linarith),
      max_eq_left (show 1-a-b-1 ≤ 0 by linarith),
      max_eq_left (show 1-a-b-1/2 ≤ 0 by linarith), max_eq_left h]
  · rcases le_total (1-a-b) (1/2) with k|k
    · simp [min_eq_right (show 1-a-b ≤ 1 by linarith), min_eq_right k,
        max_eq_left (show 1-a-b-1 ≤ 0 by linarith),
        max_eq_left (show 1-a-b-1/2 ≤ 0 by linarith), max_eq_right h]
      <;> linarith
    · rcases le_total (1-a-b) 1 with j|j
      · simp [min_eq_right j, min_eq_left k,
          max_eq_left (show 1-a-b-1 ≤ 0 by linarith),
          max_eq_right (show 0 ≤ 1-a-b-1/2 by linarith), max_eq_right h,
          max_eq_right (show 0 ≤ 1/2-(1-a-b-1/2) by linarith)]
        <;> linarith
      · simp [min_eq_left j, min_eq_left k,
          max_eq_right (show 0 ≤ 1-a-b-1 by linarith),
          max_eq_right (show 0 ≤ 1-a-b-1/2 by linarith),
          max_eq_left (show 1/2-(1-a-b-1/2) ≤ 0 by linarith), max_le_iff]
        <;> linarith

private lemma stripeBox_pair_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b ≤ 1/2) :
    volume (Prod.mk (a,b) ⁻¹' stripeBox 1) +
      volume (Prod.mk (a,b) ⁻¹' stripeBox (1/2)) = 1 := by
  have hh : a ∈ Icc (0:ℝ) (1/2) ∧ b ∈ Icc (0:ℝ) (1/2) :=
    ⟨⟨ha,by linarith⟩,hb,by linarith⟩
  have h1 : a ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1 :=
    ⟨⟨ha,by linarith⟩,hb,by linarith⟩
  rw [stripeBox_fiber, stripeBox_fiber, if_pos h1, if_pos hh,
    min_eq_right (show 1-a-b ≤ 1 by linarith),
    min_eq_left (show 1/2 ≤ 1-a-b by linarith),
    max_eq_left (show 1-a-b-1 ≤ 0 by linarith),
    max_eq_right (show 0 ≤ 1-a-b-1/2 by linarith), sub_zero,
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show (1-a-b)+(1/2-(1-a-b-1/2)) = 1 by ring, ENNReal.ofReal_one]
```
