```lean
private noncomputable def menuRect (t : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-((1-t)/2)) ((1-t)/2) ×ˢ Ioo (-(t/2)) (t/2)

private theorem menu_gap (x a l r : ℝ) (ha : 3/4 ≤ |a|) (hlr : l+r = 1/2)
    (hp : x + (1/6-1/2)*a ∈ Ioo (-l) l)
    (hq : x + (5/6-1/2)*a ∈ Ioo (-r) r) : False := by
  obtain ⟨hp₁,hp₂⟩ := hp
  obtain ⟨hq₁,hq₂⟩ := hq
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha
    linarith
  · rw [abs_of_nonpos h] at ha
    linarith

private theorem menu_separated (v : ℝ × ℝ)
    (hv : 3/4 ≤ |v.1| ∨ 3/4 ≤ |v.2|) :
    Disjoint ((fun p => p + (1/6-1/2 : ℝ) • v) ⁻¹' menuRect (1/6))
      ((fun p => p + (5/6-1/2 : ℝ) • v) ⁻¹' menuRect (5/6)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rcases hv with h | h
  · exact menu_gap p.1 v.1 ((1-1/6)/2) ((1-5/6)/2) h (by norm_num) hp.1 hq.1
  · exact menu_gap p.2 v.2 ((1/6)/2) ((5/6)/2) h (by norm_num) hp.2 hq.2

private theorem menu_rect_volume (t : ℝ) (ht : t ≤ 1) :
    volume (menuRect t) = ENNReal.ofReal ((1-t)*t) := by
  rw [menuRect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  rw [show (1-t)/2 - -((1-t)/2) = 1-t by ring, show t/2 - -(t/2) = t by ring,
    ENNReal.ofReal_mul (sub_nonneg.mpr ht)]

theorem menu_two_slice_price {m : ℕ} (v : Fin m → ℝ × ℝ) (F : Fin m → Set (ℝ × ℝ))
    (hv : ∀ i, 3/4 ≤ |(v i).1| ∨ 3/4 ≤ |(v i).2|)
    (hF : ∀ i, MeasurableSet (F i)) (hfin : ∀ i, volume (F i) ≠ ⊤)
    (hc : ∀ t ∈ ({1/6,5/6} : Set ℝ), ∀ p ∈ menuRect t,
      ∃ i, p - (t-1/2) • v i ∈ F i) :
    10/9 ≤ 4 * ∑ i, (volume (F i)).toReal := by
  let B (i : Fin m) (t : ℝ) :=
    F i ∩ (fun p => p + (t-1/2) • v i) ⁻¹' menuRect t
  have hm (i : Fin m) (t : ℝ) : MeasurableSet (B i t) :=
    (hF i).inter (((measurableSet_Ioo.prod measurableSet_Ioo) :
      MeasurableSet (menuRect t)).preimage (measurable_id.add measurable_const))
  have hs (t : ℝ) (ht : t ∈ ({1/6,5/6} : Set ℝ)) :
      volume (menuRect t) ≤ ∑ i, volume (B i t) := by
    let T (i : Fin m) := (fun p => p - (t-1/2) • v i) ⁻¹' B i t
    have hsub : menuRect t ⊆ ⋃ i, T i := by
      intro p hp
      obtain ⟨i, hi⟩ := hc t ht p hp
      exact Set.mem_iUnion.mpr ⟨i, hi, by simpa only [Set.mem_preimage, sub_add_cancel] using hp⟩
    calc
      _ ≤ volume (⋃ i, T i) := measure_mono hsub
      _ ≤ ∑ i, volume (T i) := by simpa only [tsum_fintype] using measure_iUnion_le (μ := volume) T
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp [T, sub_eq_add_neg]
  have hi (i : Fin m) : volume (B i (1/6)) + volume (B i (5/6)) ≤ volume (F i) := by
    have hd : Disjoint (B i (1/6)) (B i (5/6)) :=
      (menu_separated _ (hv i)).mono inter_subset_right inter_subset_right
    rw [← measure_union hd (hm i (5/6))]
    exact measure_mono (union_subset inter_subset_left inter_subset_left)
  have H := calc
    volume (menuRect (1/6)) + volume (menuRect (5/6))
        ≤ (∑ i, volume (B i (1/6))) + ∑ i, volume (B i (5/6)) :=
      add_le_add (hs _ (by simp)) (hs _ (by simp))
    _ = _ := Finset.sum_add_distrib.symm
    _ ≤ ∑ i, volume (F i) := Finset.sum_le_sum (fun i _ => hi i)
  have he : ENNReal.ofReal (∑ i, (volume (F i)).toReal) = ∑ i, volume (F i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hfin i)
  rw [menu_rect_volume _ (by norm_num), menu_rect_volume _ (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← he] at H
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))] at h
  linarith only [h]

theorem menu_four_velocity_exclusion {m : ℕ}
    (v : Fin m → ℝ × ℝ) (F : Fin m → Set (ℝ × ℝ))
    (hv : ∀ i, v i ∈ ({(3/4,1/4), (-3/4,-1/4), (1/4,-3/4), (-1/4,3/4)} :
      Set (ℝ × ℝ)))
    (hF : ∀ i, MeasurableSet (F i)) (hfin : ∀ i, volume (F i) ≠ ⊤)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ Icc (-((1-t)/2)) ((1-t)/2) ×ˢ Icc (-(t/2)) (t/2),
      ∃ i, p - (t-1/2) • v i ∈ F i) :
    9 < 8 * (4 * ∑ i, (volume (F i)).toReal)^2 := by
  have hs (i : Fin m) : 3/4 ≤ |(v i).1| ∨ 3/4 ≤ |(v i).2| := by
    have hi := hv i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h | h | h <;> rw [h] <;> norm_num
  have hprice := menu_two_slice_price v F hs hF hfin (by
    intro t ht p hp
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases Set.mem_insert_iff.mp ht with h | h
      · rw [h]; constructor <;> norm_num
      · rw [Set.mem_singleton_iff.mp h]; constructor <;> norm_num
    exact hc t ht' p ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)
  calc
    (9 : ℝ) < 8 * (10/9 : ℝ)^2 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hprice 2) (by norm_num)
```
