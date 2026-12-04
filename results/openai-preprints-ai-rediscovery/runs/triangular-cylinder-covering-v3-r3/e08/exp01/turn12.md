```lean
open Set MeasureTheory
open scoped BigOperators

private noncomputable def meshWindow (c h : ℝ) : Set ℝ := Ico (c-h/2) (c+h/2)

private lemma meshWindow_meas (c h : ℝ) : MeasurableSet (meshWindow c h) :=
  measurableSet_Ico

private lemma meshWindow_vol (c h : ℝ) :
    volume (meshWindow c h) = ENNReal.ofReal h := by
  rw [meshWindow, Real.volume_Ico]
  congr 1
  ring

private lemma meshWindow_in_big {c h : ℝ} (hc : c ∈ Icc (-(1/2):ℝ) (1/2)) :
    meshWindow c h ⊆ meshWindow 0 (h+1) := by
  intro z hz
  change c-h/2 ≤ z ∧ z < c+h/2 at hz
  change 0-(h+1)/2 ≤ z ∧ z < 0+(h+1)/2
  constructor <;> linarith [hz.1,hz.2,hc.1,hc.2]

private noncomputable def meshBand (c h : ℝ) := meshWindow 0 (h+1) \ meshWindow c h

private lemma meshBand_meas (c h : ℝ) : MeasurableSet (meshBand c h) :=
  (meshWindow_meas _ _).diff (meshWindow_meas _ _)

private lemma meshBand_vol {c h : ℝ} (hc : c ∈ Icc (-(1/2):ℝ) (1/2))
    (hh : 0 ≤ h) : volume (meshBand c h) = 1 := by
  rw [meshBand, measure_sdiff (meshWindow_in_big hc) (meshWindow_meas _ _).nullMeasurableSet
    (by rw [meshWindow_vol]; exact ENNReal.ofReal_ne_top),meshWindow_vol,meshWindow_vol,
    ← ENNReal.ofReal_sub _ hh]
  norm_num

private noncomputable def meshNeg (l₀ t : ℝ) : Set (ℝ × ℝ) :=
  meshWindow 0 t ×ˢ meshBand (-l₀) (1-t)

private noncomputable def meshPos (k₀ t : ℝ) : Set (ℝ × ℝ) :=
  meshBand k₀ t ×ˢ meshWindow 0 (1-t)

lemma mesh_pair_mass {k₀ l₀ t : ℝ} (hk : k₀ ∈ Icc (-(1/2):ℝ) (1/2))
    (hl : l₀ ∈ Icc (-(1/2):ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) 1) :
    volume (meshNeg l₀ t) + volume (meshPos k₀ t) = 1 := by
  have hn : -l₀ ∈ Icc (-(1/2):ℝ) (1/2) := ⟨by linarith [hl.2],by linarith [hl.1]⟩
  rw [meshNeg,meshPos,Measure.volume_eq_prod,Measure.prod_prod,Measure.prod_prod,
    meshBand_vol hn (sub_nonneg.mpr ht.2),meshBand_vol hk ht.1,
    meshWindow_vol,meshWindow_vol,mul_one,one_mul,
    ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
  norm_num

lemma mesh_pair_disjoint {k₀ l₀ k l t : ℝ} (hd : k = k₀ ∨ l = l₀)
    {z : ℝ × ℝ} (hn : z ∈ meshNeg l₀ t) :
    z+(k,l) ∉ meshPos k₀ t := by
  rcases z with ⟨s,w⟩
  intro hp
  rcases hd with rfl | rfl
  · apply hp.1.2
    have H := hn.1
    change 0-t/2 ≤ s ∧ s < 0+t/2 at H
    change k-t/2 ≤ s+k ∧ s+k < k+t/2
    constructor <;> linarith [H.1,H.2]
  · apply hn.2.2
    have H := hp.2
    change 0-(1-t)/2 ≤ w+l ∧ w+l < 0+(1-t)/2 at H
    change -l-(1-t)/2 ≤ w ∧ w < -l+(1-t)/2
    constructor <;> linarith [H.1,H.2]

-- Measured capture of both sections by a single mixed cylinder, with
-- no polygon or grid restriction on its quotient base.
lemma mesh_pair_mixed_cap {k₀ l₀ k l t : ℝ} (hd : k = k₀ ∨ l = l₀)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    volume (meshNeg l₀ t ∩ (fun z => z - (t-1) • (k,l)) ⁻¹' B) +
    volume (meshPos k₀ t ∩ (fun z => z - t • (k,l)) ⁻¹' B) ≤ volume B := by
  let v : ℝ × ℝ := (k,l)
  let hit (x : ℝ) (D : Set (ℝ × ℝ)) := D ∩ (fun z => z-x • v) ⁻¹' B
  let moved (x : ℝ) (D : Set (ℝ × ℝ)) := (fun z => z+x • v) ⁻¹' D ∩ B
  have move (x : ℝ) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
      volume (hit x D) = volume (moved x D) := by
    have H : MeasurePreserving (fun z : ℝ × ℝ => z+x • v) volume volume := by
      first | exact measurePreserving_add_right volume _ | exact?
    have he : (fun z => z+x • v) ⁻¹' (hit x D) = moved x D := by
      ext z
      simp [hit,moved]
    have hm : MeasurableSet (hit x D) := hD.inter (hB.preimage (by fun_prop))
    rw [← he]
    first | exact (H.measure_preimage hm.nullMeasurableSet).symm |
      exact (H.measure_preimage hm).symm
  have hn : MeasurableSet (meshNeg l₀ t) := (meshWindow_meas ..).prod (meshBand_meas ..)
  have hp : MeasurableSet (meshPos k₀ t) := (meshBand_meas ..).prod (meshWindow_meas ..)
  have hdis : Disjoint (moved (t-1) (meshNeg l₀ t)) (moved t (meshPos k₀ t)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h₁ : z+(t-1) • v ∈ meshNeg l₀ t := hz.1
    have h₂ : z+t • v ∈ meshPos k₀ t := hz'.1
    apply mesh_pair_disjoint hd h₁
    have he : z+(t-1) • v+(k,l) = z+t • v := by
      change z+(t-1) • v+v = z+t • v
      rw [sub_smul,one_smul]
      abel
    rwa [he]
  have hm : MeasurableSet (moved t (meshPos k₀ t)) :=
    (hp.preimage (by fun_prop)).inter hB
  change volume (hit (t-1) _) + volume (hit t _) ≤ _
  rw [move _ hn,move _ hp,← measure_union hdis hm]
  exact measure_mono (union_subset inter_subset_right inter_subset_right)

-- The two edge directions repair a slice by strips. Only the part
-- actually captured inside the rectangle is charged to a mixed base.
lemma mesh_rect_repair {m : ℕ} {I J A B : Set ℝ} (D : Fin m → Set (ℝ × ℝ))
    (hi : volume I ≤ 1) (hj : volume J ≤ 1)
    (hc : ∀ s ∈ I, ∀ w ∈ J, s ∈ A ∨ w ∈ B ∨ ∃ i, (s,w) ∈ D i) :
    volume (I ×ˢ J) ≤ volume A + volume B + ∑ i, volume ((I ×ˢ J) ∩ D i) := by
  let U := ⋃ i, (I ×ˢ J) ∩ D i
  have hsub : I ×ˢ J ⊆ ((A ×ˢ J) ∪ (I ×ˢ B)) ∪ U := by
    rintro ⟨s,w⟩ h
    rcases hc s h.1 w h.2 with ha | hb | ⟨i,hd⟩
    · exact Or.inl (Or.inl ⟨ha,h.2⟩)
    · exact Or.inl (Or.inr ⟨h.1,hb⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i,h,hd⟩)
  have hU : volume U ≤ ∑ i, volume ((I ×ˢ J) ∩ D i) := by
    simpa [U,tsum_fintype] using (measure_iUnion_le (μ := volume)
      (fun i => (I ×ˢ J) ∩ D i))
  have hs : volume (A ×ˢ J) ≤ volume A := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    simpa using mul_le_mul_left' hj (volume A)
  have hw : volume (I ×ˢ B) ≤ volume B := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    simpa using mul_le_mul_right' hi (volume B)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hs hw)) hU))
```
