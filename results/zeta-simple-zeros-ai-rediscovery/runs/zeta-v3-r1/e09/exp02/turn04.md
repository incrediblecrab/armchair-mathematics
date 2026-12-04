```lean
namespace SpoiledCells

open Set Filter Topology MeasureTheory

private def positiveSide (F A : ℝ → ℝ) : Set ℝ :=
  interior {x | 0 < F x ∨ 0 ≤ F x ∧ 0 < A x}

private theorem side_of_pos {F A : ℝ → ℝ} (hc : Continuous F)
    {u : ℝ} (hu : 0 < F u) : u ∈ positiveSide F A := by
  apply mem_interior_iff_mem_nhds.mpr
  have hh : ∀ᶠ x in 𝓝 u, 0 < F x := hc.continuousAt (Ioi_mem_nhds hu)
  filter_upwards [hh] with x hx
  exact Or.inl hx

private theorem side_of_curvature {F D A : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : Continuous A) {u : ℝ} (hf : F u = 0) (hd : D u = 0) (ha : 0 < A u) :
    u ∈ positiveSide F A := by
  have hh : ∀ᶠ t in 𝓝 u, 0 < A t := hA.continuousAt (Ioi_mem_nhds ha)
  obtain ⟨d, hdp, hball⟩ := Metric.eventually_nhds_iff.mp hh
  have hpos (t : ℝ) (h₁ : u-d < t) (h₂ : t < u+d) : 0 ≤ A t :=
    (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨d, hdp, ?_⟩
  intro x hx
  refine Or.inr ⟨?_, hball hx⟩
  rw [Real.dist_eq, abs_lt] at hx
  have hprim (t : ℝ) : HasDerivAt (fun v => F v + (x-v)*D v) ((x-t)*A t) t := by
    have hc : HasDerivAt (fun _ : ℝ => x) 0 t := hasDerivAt_const t x
    have hi : HasDerivAt (fun v : ℝ => v) 1 t := hasDerivAt_id t
    have hk : HasDerivAt (fun v : ℝ => x-v) (-1) t := by
      simpa only [Pi.sub_def, zero_sub] using hc.sub hi
    convert (hF t).add (hk.mul (hD t)) using 1 <;> ring
  have hc : Continuous (fun v => (x-v)*A v) := by fun_prop
  have hI : (∫ v in u..x, (x-v)*A v) = F x := by
    simpa [hf, hd] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hprim t) (hc.intervalIntegrable u x)
  rw [← hI]
  rcases le_total u x with h | h
  · apply intervalIntegral.integral_nonneg h
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2)
      (hpos t (by linarith [ht.1]) (by linarith [ht.2, hx.2]))
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg h
    intro t ht
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.1])
      (hpos t (by linarith [ht.1, hx.1]) (by linarith [ht.2])))

theorem sign_cell_witness {F D A : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : Continuous A) {a b : ℝ} (hab : a ≤ b) (hop : F a * F b < 0) :
    ∃ u ∈ Ioo a b, F u = 0 ∧ (D u ≠ 0 ∨ A u = 0) := by
  classical
  by_contra hn
  have hroot {x : ℝ} (hx : x ∈ Icc a b) (hz : F x = 0) : D x = 0 ∧ A x ≠ 0 := by
    have hl : a ≠ x := by rintro rfl; simp [hz] at hop
    have hr : x ≠ b := by rintro rfl; simp [hz] at hop
    have hi : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 hl, lt_of_le_of_ne hx.2 hr⟩
    exact ⟨not_not.mp (fun h => hn ⟨x, hi, hz, Or.inl h⟩),
      fun h => hn ⟨x, hi, hz, Or.inr h⟩⟩
  let p := positiveSide F A
  let n := positiveSide (fun t => -F t) (fun t => -A t)
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hp {x} (hx : 0 < F x) : x ∈ p := side_of_pos hc hx
  have hm {x} (hx : F x < 0) : x ∈ n := side_of_pos hc.neg (neg_pos.mpr hx)
  have hcover : Icc a b ⊆ p ∪ n := by
    intro x hx
    rcases lt_trichotomy (F x) 0 with h | h | h
    · exact Or.inr (hm h)
    · obtain ⟨hz, hne⟩ := hroot hx h
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (side_of_curvature (fun t => (hF t).neg) (fun t => (hD t).neg)
          hA.neg (by simp [h]) (by simp [hz]) (neg_pos.mpr hlt))
      · exact Or.inl (side_of_curvature hF hD hA h hz hgt)
    · exact Or.inl (hp h)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hboth : (Icc a b ∩ p).Nonempty ∧ (Icc a b ∩ n).Nonempty := by
    rcases mul_neg_iff.mp hop with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> first
      | exact ⟨⟨a, ha, hp h₁⟩, ⟨b, hb, hm h₂⟩⟩
      | exact ⟨⟨b, hb, hp h₂⟩, ⟨a, ha, hm h₁⟩⟩
  obtain ⟨x, _, hxp, hxn⟩ := isPreconnected_Icc p n isOpen_interior isOpen_interior
    hcover hboth.1 hboth.2
  have hu : 0 < F x ∨ 0 ≤ F x ∧ 0 < A x := interior_subset hxp
  have hv : 0 < -F x ∨ 0 ≤ -F x ∧ 0 < -A x := interior_subset hxn
  rcases hu with h | ⟨h,h'⟩ <;> rcases hv with k | ⟨k,k'⟩ <;> linarith

#check measureReal_mono
#check Real.volumeReal_Ioc
#check Continuous.integrableOn_Icc
#check Continuous.integrableOn_Ioc
#check measure_Ioc_lt_top
#check Set.Ioc_disjoint_Ioc
#check MeasureTheory.measureReal_def

end SpoiledCells
```
