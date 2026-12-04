```lean
theorem notP_of_cyclic_fractional_tiles
    {K : Set Space} (hK : IsConvexBody K)
    {m k : ℕ} [NeZero k] (c : Fin m → Cylinder)
    (start : Fin m → ZMod k) (w : Fin m → ℕ)
    (hcycle : ∀ z ∈ K, ∃ s : Finset (Fin m), s.Nonempty ∧
      (∀ i ∈ s, z ∈ (c i).carrier) ∧
      ∀ i ∈ s, ∃ j ∈ s, ∃ d : ℕ, 0 < d ∧ d ≤ w i ∧
        start j = start i + (d : ZMod k))
    (hbudget : (∑ i, (w i : ℝ) * area (c i).base) <
      (k : ℝ) * (minShadowArea K / 2)) : ¬ P := by
  classical
  let slots (i : Fin m) : Finset (ZMod k) :=
    (Finset.range (w i)).image (fun n : ℕ => start i + (n : ZMod k))
  have hcard (i : Fin m) : (slots i).card ≤ w i := by
    calc
      (slots i).card ≤ (Finset.range (w i)).card := Finset.card_image_le
      _ = w i := Finset.card_range _
  let blank (i : Fin m) : Cylinder :=
    { axis := (c i).axis
      base := ∅
      unit_axis := (c i).unit_axis
      perpendicular := by simp
      measurable := MeasurableSet.empty
      finite_area := by simp }
  let family (t : ZMod k) (i : Fin m) : Cylinder :=
    if t ∈ slots i then c i else blank i
  have hcover (t : ZMod k) : Covers K (family t) := by
    intro z hz
    obtain ⟨s, hs, hmem, hnext⟩ := hcycle z hz
    -- Walk forward among tiles containing z. Each handoff consumes at least
    -- one slot and leaves no gap before the next tile starts.
    have walk (n : ℕ) : ∀ i ∈ s, ∃ j ∈ s,
        start i + (n : ZMod k) ∈ slots j := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro i hi
        by_cases hn : n < w i
        · exact ⟨i, hi, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩⟩
        · obtain ⟨j, hj, d, hd, hdw, he⟩ := hnext i hi
          obtain ⟨l, hl, H⟩ := ih (n - d) (by omega) j hj
          have he' : d + (n - d) = n := by omega
          rw [he, add_assoc, ← Nat.cast_add, he'] at H
          exact ⟨l, hl, H⟩
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj, ht⟩ := walk (t - start i).val i hi
    have he : start i + ((t - start i).val : ZMod k) = t := by
      rw [ZMod.natCast_zmod_val]
      abel
    rw [he] at ht
    exact ⟨j, by simpa [family, ht] using hmem j hj⟩
  have hprice (t : ZMod k) (i : Fin m) :
      area ((family t i).base) =
        if t ∈ slots i then area (c i).base else 0 := by
    by_cases h : t ∈ slots i <;> simp [family, h, blank, area]
  have hsum : (∑ t : ZMod k, totalArea (family t)) ≤
      ∑ i, (w i : ℝ) * area (c i).base := by
    simp only [totalArea, hprice]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    have hf : Finset.univ.filter (fun t : ZMod k => t ∈ slots i) = slots i := by
      ext t
      simp
    calc
      (∑ t : ZMod k, if t ∈ slots i then area (c i).base else 0) =
          ∑ t ∈ Finset.univ.filter (fun t : ZMod k => t ∈ slots i),
            area (c i).base := by rw [Finset.sum_filter]
      _ = ((slots i).card : ℝ) * area (c i).base := by
        rw [hf]
        simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i)
        ENNReal.toReal_nonneg
  intro hP
  have H := (Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod k)))
    (fun t _ => hP K hK m (family t) (hcover t))).trans hsum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at H
  exact (not_le_of_gt hbudget) H
```
