```lean
-- A seam whose barycentric velocity has two positive and two negative
-- components transports mass between two pairs. At the half-mass slice
-- the two within-pair coordinates vary independently in [0,1/2].
private lemma fan_pair_fit {h p x₀ x₁ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h₀ : x₀ ∈ Icc (0 : ℝ) h) (h₁ : x₁ ∈ Icc (0 : ℝ) h) :
    p * max (x₁-x₀) 0 ≤ x₀+p*(x₁-x₀) ∧
    (1-p) * max (x₁-x₀) 0 ≤ h-(x₀+p*(x₁-x₀)) := by
  rcases le_total x₀ x₁ with ha | ha
  · rw [max_eq_left (sub_nonneg.mpr ha)]
    constructor <;> linarith only [h₀.1, h₁.2]
  · rw [max_eq_right (sub_nonpos.mpr ha)]
    simp only [mul_zero]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) h₀.1, mul_nonneg hp.1 h₁.1]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h₀.2),
        mul_nonneg hp.1 (sub_nonneg.mpr h₁.2)]

private lemma fan_pair_witness {h p x₀ x₁ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h₀ : x₀ ∈ Icc (0 : ℝ) h) (h₁ : x₁ ∈ Icc (0 : ℝ) h) (c : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ e ≥ 0,
      p*e ≤ x₀+r*(x₁-x₀) ∧ (1-p)*e ≤ h-(x₀+r*(x₁-x₀)) ∧
      max (x₁-x₀+p*c) 0 + max (x₀-x₁+(1-p)*c) 0 ≤ e+r*c := by
  rcases le_total 0 (x₁-x₀+p*c) with hA | hA <;>
    rcases le_total 0 (x₀-x₁+(1-p)*c) with hB | hB
  · rw [max_eq_left hA, max_eq_left hB]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, 0, le_rfl, ?_, ?_, ?_⟩ <;>
      linarith only [h₁.1,h₁.2]
  · rw [max_eq_left hA, max_eq_right hB]
    obtain ⟨hl,hr⟩ := fan_pair_fit hp h₀ h₁
    exact ⟨p,hp,max (x₁-x₀) 0,le_max_right _ _,hl,hr,by linarith only [le_max_left (x₁-x₀) 0]⟩
  · rw [max_eq_right hA, max_eq_left hB]
    obtain ⟨hl,hr⟩ := fan_pair_fit hp h₁ h₀
    have he : x₀+(1-p)*(x₁-x₀) = x₁+p*(x₀-x₁) := by ring
    refine ⟨1-p,⟨sub_nonneg.mpr hp.2,by linarith only [hp.1]⟩,
      max (x₀-x₁) 0,le_max_right _ _,?_,?_,?_⟩
    · rwa [he]
    · rwa [he]
    · linarith only [le_max_left (x₀-x₁) 0]
  · rw [max_eq_right hA, max_eq_right hB]
    refine ⟨0,⟨le_rfl,zero_le_one⟩,0,le_rfl,?_,?_,?_⟩ <;>
      linarith only [h₀.1,h₀.2]

-- Take any segment in the middle rectangle of the quotient by the seam.
-- In its lifted trapezoidal fibers the extrema of transverse shadow height
-- are separated by at least the sum of the positive barycentric velocities
-- of the projection direction. That sum is half its barycentric l1 norm.
lemma fan_balanced_fiber_width {p q x₀ x₁ y₀ y₁ : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) (1/2)) (hx₁ : x₁ ∈ Icc (0 : ℝ) (1/2))
    (hy₀ : y₀ ∈ Icc (0 : ℝ) (1/2)) (hy₁ : y₁ ∈ Icc (0 : ℝ) (1/2)) (c : ℝ) :
    let feasible := fun (r d : ℝ) =>
      0 ≤ x₀+r*(x₁-x₀)+p*d ∧ 0 ≤ 1/2-(x₀+r*(x₁-x₀))+(1-p)*d ∧
      0 ≤ y₀+r*(y₁-y₀)-q*d ∧ 0 ≤ 1/2-(y₀+r*(y₁-y₀))-(1-q)*d
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ∃ d f : ℝ,
      feasible r d ∧ feasible s f ∧
      max (x₁-x₀+p*c) 0 + max (x₀-x₁+(1-p)*c) 0 +
        max (y₁-y₀-q*c) 0 + max (y₀-y₁-(1-q)*c) 0 ≤ (f-s*c)-(d-r*c) := by
  dsimp only
  obtain ⟨r,hr,e,he,hx,hx',hw⟩ := fan_pair_witness hp hx₀ hx₁ c
  obtain ⟨s,hs,f,hf,hy,hy',hv⟩ := fan_pair_witness hq hy₀ hy₁ (-c)
  have interp {a b k : ℝ} (ha : a ∈ Icc (0 : ℝ) (1/2))
      (hb : b ∈ Icc (0 : ℝ) (1/2)) (hk : k ∈ Icc (0 : ℝ) 1) :
      a+k*(b-a) ∈ Icc (0 : ℝ) (1/2) := by
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) ha.1, mul_nonneg hk.1 hb.1]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr ha.2),
        mul_nonneg hk.1 (sub_nonneg.mpr hb.2)]
  have hyr := interp hy₀ hy₁ hr
  have hxs := interp hx₀ hx₁ hs
  refine ⟨r,hr,s,hs,-e,f,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · linarith only [hx]
  · linarith only [hx']
  · nlinarith only [hyr.1,mul_nonneg hq.1 he]
  · nlinarith only [hyr.2,mul_nonneg (sub_nonneg.mpr hq.2) he]
  · nlinarith only [hxs.1,mul_nonneg hp.1 hf]
  · nlinarith only [hxs.2,mul_nonneg (sub_nonneg.mpr hp.2) hf]
  · linarith only [hy]
  · linarith only [hy']
  · simp only [mul_neg, ← sub_eq_add_neg] at hv
    linarith only [hw,hv]
```
