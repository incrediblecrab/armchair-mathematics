```lean
open Set MeasureTheory

-- Pair the sections x=t-1 and x=t. In the shorter s-section keep all
-- s, and in the longer s-section delete its translate by k₀. Do the
-- reverse in w, using l₀. The two retained rectangles-with-gaps have
-- combined area one, independently of t.
private def meshWindow (c h : ℝ) : Set ℝ := Ico (c-h/2) (c+h/2)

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

private def meshBand (c h : ℝ) := meshWindow 0 (h+1) \ meshWindow c h

private lemma meshBand_meas (c h : ℝ) : MeasurableSet (meshBand c h) :=
  (meshWindow_meas _ _).diff (meshWindow_meas _ _)

private lemma meshBand_vol {c h : ℝ} (hc : c ∈ Icc (-(1/2):ℝ) (1/2))
    (hh : 0 ≤ h) : volume (meshBand c h) = 1 := by
  rw [meshBand, measure_diff (meshWindow_in_big hc) (meshWindow_meas _ _).nullMeasurableSet
    (by rw [meshWindow_vol]; exact ENNReal.ofReal_ne_top),meshWindow_vol,meshWindow_vol,
    ← ENNReal.ofReal_sub _ hh]
  norm_num

private def meshNeg (l₀ t : ℝ) : Set (ℝ × ℝ) :=
  meshWindow 0 t ×ˢ meshBand (-l₀) (1-t)

private def meshPos (k₀ t : ℝ) : Set (ℝ × ℝ) :=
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

-- Every mixed axis in the CROSS {k=k₀} ∪ {l=l₀} sees disjoint
-- translates of the retained pair, regardless of its other slope.
-- In particular any TWO arbitrary mixed slopes can be included at once.
lemma mesh_pair_disjoint {k₀ l₀ k l t : ℝ} (hd : k = k₀ ∨ l = l₀)
    {s w : ℝ} (hn : (s,w) ∈ meshNeg l₀ t) :
    (s+k,w+l) ∉ meshPos k₀ t := by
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
```
