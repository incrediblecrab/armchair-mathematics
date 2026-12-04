```lean
open Set MeasureTheory

def ridgeBand (x : ℝ) : Set ℝ :=
  {t | x ≤ 2 * |t| ∧ 2 * |t| ≤ 1 + x}

-- The proposed density is the indicator of this region.
def ridgeRegion (x s w : ℝ) : Prop :=
  s ∈ ridgeBand x ∧ w ∈ ridgeBand (-x)

lemma ridgeBand_volume_nonpos {x : ℝ} (hx : x ≤ 0) :
    volume (ridgeBand x) = ENNReal.ofReal (1 + x) := by
  have he : ridgeBand x = Icc (-((1+x)/2)) ((1+x)/2) := by
    ext t
    change (x ≤ 2 * |t| ∧ 2 * |t| ≤ 1+x) ↔
      -((1+x)/2) ≤ t ∧ t ≤ (1+x)/2
    rw [← abs_le]
    constructor
    · rintro ⟨_, h⟩
      linarith
    · intro h
      constructor <;> linarith [abs_nonneg t]
  rw [he, Real.volume_Icc]
  congr 1
  ring

lemma ridgeBand_volume_nonneg {x : ℝ} (hx : 0 ≤ x) :
    volume (ridgeBand x) = 1 := by
  rcases eq_or_lt_of_le hx with h | hp
  · subst x
    rw [ridgeBand_volume_nonpos le_rfl]
    norm_num
  let L := Icc (-((1+x)/2)) (-(x/2))
  let R := Icc (x/2) ((1+x)/2)
  have he : ridgeBand x = L ∪ R := by
    ext t
    change (x ≤ 2*|t| ∧ 2*|t| ≤ 1+x) ↔
      (-((1+x)/2) ≤ t ∧ t ≤ -(x/2)) ∨ (x/2 ≤ t ∧ t ≤ (1+x)/2)
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact Or.inr ⟨by linarith, by linarith⟩
      · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
    · rw [abs_of_nonpos ht]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
  have hd : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro t hL hR
    have hl : t ≤ -(x/2) := hL.2
    have hr : x/2 ≤ t := hR.1
    linarith
  rw [he, measure_union hd (show MeasurableSet R from measurableSet_Icc)]
  dsimp only [L, R]
  rw [Real.volume_Icc, Real.volume_Icc,
    show -(x/2) - -((1+x)/2) = 1/2 by ring,
    show (1+x)/2 - x/2 = 1/2 by ring,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma ridgeBand_volume_le_one (x : ℝ) : volume (ridgeBand x) ≤ 1 := by
  rcases le_total 0 x with hx | hx
  · exact (ridgeBand_volume_nonneg hx).le
  · rw [ridgeBand_volume_nonpos hx, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)

lemma ridgeRegion_tiltS (q k w : ℝ) :
    volume {x : ℝ | ridgeRegion x (q+k*x) w} ≤ 1 := by
  calc
    _ ≤ volume (Icc (-(2*|w|)) (1-2*|w|)) := by
      apply measure_mono
      intro x hx
      obtain ⟨h₁,h₂⟩ : -x ≤ 2*|w| ∧ 2*|w| ≤ 1-x := by
        simpa only [sub_eq_add_neg] using hx.2
      exact ⟨by linarith, by linarith⟩
    _ = 1 := by
      rw [Real.volume_Icc, show 1-2*|w| - -(2*|w|) = 1 by ring,
        ENNReal.ofReal_one]

lemma ridgeRegion_tiltW (s q k : ℝ) :
    volume {x : ℝ | ridgeRegion x s (q+k*x)} ≤ 1 := by
  calc
    _ ≤ volume (Icc (2*|s|-1) (2*|s|)) := by
      apply measure_mono
      intro x hx
      obtain ⟨h₁,h₂⟩ : x ≤ 2*|s| ∧ 2*|s| ≤ 1+x := hx.1
      exact ⟨by linarith, h₁⟩
    _ = 1 := by
      rw [Real.volume_Icc, show 2*|s| - (2*|s|-1) = 1 by ring,
        ENNReal.ofReal_one]
```
