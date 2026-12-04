```lean
namespace SimplexRay

/-- How far one can travel from zero along `p`, up to time one,
before exceeding one of the coordinate ceilings. -/
noncomputable def reach (p H : Fin 4 → ℝ) : ℝ :=
  sInf (Set.range fun i : Fin 4 =>
    if p i = 0 then (1 : ℝ) else min 1 (H i / p i))

def window (p q H x : Fin 4 → ℝ) (L : ℝ) : Set ℝ :=
  {t | t ∈ Icc 0 L ∧ ∀ i, x i + t * (p i - q i) ≤ H i}

private theorem reach_test (p H : Fin 4 → ℝ) (t : ℝ) :
    t ≤ reach p H ↔ ∀ i, t ≤ (if p i = 0 then 1 else min 1 (H i / p i)) := by
  let f := fun i : Fin 4 => if p i = 0 then (1 : ℝ) else min 1 (H i / p i)
  change t ≤ sInf (Set.range f) ↔ ∀ i, t ≤ f i
  constructor
  · intro h i
    exact h.trans (csInf_le (Set.finite_range f).bddBelow ⟨i, rfl⟩)
  · intro h
    apply le_csInf (Set.range_nonempty f)
    rintro _ ⟨i, rfl⟩
    exact h i

private theorem reach_le_one (p H : Fin 4 → ℝ) : reach p H ≤ 1 := by
  have h := (reach_test p H _).mp le_rfl (0 : Fin 4)
  by_cases he : p 0 = 0
  · simpa only [if_pos he] using h
  · rw [if_neg he] at h
    exact h.trans (min_le_left _ _)

private theorem reach_iff (p H : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hH : ∀ i, 0 ≤ H i) (t : ℝ) (ht : t ≤ 1) :
    t ≤ reach p H ↔ ∀ i, t * p i ≤ H i := by
  rw [reach_test]
  constructor
  · intro h i
    by_cases hz : p i = 0
    · simpa only [hz, mul_zero] using hH i
    · have hi := h i
      rw [if_neg hz] at hi
      exact (le_div_iff₀ (lt_of_le_of_ne (hp i) (Ne.symm hz))).mp
        (hi.trans (min_le_right _ _))
  · intro h i
    by_cases hz : p i = 0
    · rwa [if_pos hz]
    · rw [if_neg hz]
      exact le_min ht ((le_div_iff₀ (lt_of_le_of_ne (hp i) (Ne.symm hz))).mpr (h i))

private theorem window_subset (p q H x : Fin 4 → ℝ) (L : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hH : ∀ i, 0 ≤ H i)
    (hL : L ≤ 1) (hx : ∀ i, L * q i ≤ x i) :
    window p q H x L ⊆ Icc (L - reach q H) (reach p H) := by
  rintro t ⟨⟨ht₀, htL⟩, hb⟩
  have hpos : t ≤ reach p H := by
    apply (reach_iff p H hp hH t (htL.trans hL)).mpr
    intro i
    nlinarith only [hx i, hb i, mul_nonneg (sub_nonneg.mpr htL) (hq i)]
  have hneg : L - t ≤ reach q H := by
    apply (reach_iff q H hq hH (L-t) (by linarith only [ht₀, hL])).mpr
    intro i
    nlinarith only [hx i, hb i, mul_nonneg ht₀ (hp i)]
  exact ⟨by linarith only [hneg], hpos⟩

private theorem longest_window (p q H : Fin 4 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hH : ∀ i, 0 ≤ H i)
    (hd : ∀ i, p i = 0 ∨ q i = 0) :
    window p q H q 1 = Icc (1 - reach q H) (reach p H) := by
  apply Set.Subset.antisymm
  · exact window_subset p q H q 1 hp hq hH le_rfl (fun i => by simp)
  · rintro t ⟨hl, hr⟩
    have ht₀ : 0 ≤ t := by linarith only [hl, reach_le_one q H]
    have ht₁ := hr.trans (reach_le_one p H)
    have hpos := (reach_iff p H hp hH t ht₁).mp hr
    have hneg := (reach_iff q H hq hH (1-t) (by linarith only [ht₀])).mp
      (show 1-t ≤ reach q H by linarith only [hl])
    refine ⟨⟨ht₀, ht₁⟩, fun i => ?_⟩
    rcases hd i with hi | hi
    · rw [hi]
      nlinarith only [hneg i]
    · simpa only [hi, sub_zero, zero_add] using hpos i

private theorem interval_price (L a b : ℝ) (hL : 0 ≤ L) :
    ENNReal.ofReal L + volume (Icc (L-b) a) = ENNReal.ofReal (max L (a+b)) := by
  rw [Real.volume_Icc, show a - (L-b) = a+b-L by ring]
  rcases le_total L (a+b) with h | h
  · rw [max_eq_right h, ← ENNReal.ofReal_add hL (sub_nonneg.mpr h)]
    congr 1 <;> ring
  · rw [max_eq_left h, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero]

open scoped ENNReal

/-- On the probability tetrahedron, the longest chord from `q` to `p`
simultaneously maximizes the X-ray of every density `1 + 1_box`,
where the box imposes arbitrary upper bounds on barycentric coordinates.
Thus even for a mixture of boxes the directional price is exact, with
no optimization over transverse offsets. The medial octahedron is the
choice `H j i = 1/2`. -/
theorem box_mixture_peak (p q : Fin 4 → ℝ)
    (hp : (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1)
    (hq : (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1)
    (hd : ∀ i, p i = 0 ∨ q i = 0)
    {m : ℕ} (H : Fin m → Fin 4 → ℝ) (hH : ∀ j i, 0 ≤ H j i)
    (w : Fin m → ℝ≥0∞) :
    IsGreatest {v : ℝ≥0∞ | ∃ (x : Fin 4 → ℝ) (L : ℝ), 0 ≤ L ∧
      (∑ i, x i) = 1 ∧ (∑ i, (x i + L * (p i - q i))) = 1 ∧
      (∀ i, 0 ≤ x i ∧ 0 ≤ x i + L * (p i - q i)) ∧
      v = ∑ j, w j * (ENNReal.ofReal L + volume (window p q (H j) x L))}
      (∑ j, w j * ENNReal.ofReal (max 1 (reach p (H j) + reach q (H j)))) := by
  constructor
  · have he (i : Fin 4) : q i + 1 * (p i - q i) = p i := by ring
    refine ⟨q, 1, zero_le_one, hq.2, by simpa only [he] using hp.2,
      fun i => ⟨hq.1 i, by rw [he]; exact hp.1 i⟩, ?_⟩
    apply Finset.sum_congr rfl
    intro j _
    rw [longest_window p q (H j) hp.1 hq.1 (hH j) hd,
      interval_price _ _ _ zero_le_one]
  · rintro v ⟨x, L, hL, hsum, _, hend, rfl⟩
    have hx (i : Fin 4) : L * q i ≤ x i := by
      rcases hd i with hi | hi
      · have hb := (hend i).2
        rw [hi] at hb
        linarith only [hb]
      · rw [hi, mul_zero]
        exact (hend i).1
    have hL₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
    rw [← Finset.mul_sum, hq.2, mul_one, hsum] at hL₁
    apply Finset.sum_le_sum
    intro j _
    have hs := window_subset p q (H j) x L hp.1 hq.1 (hH j) hL₁ hx
    have hb := add_le_add_left (measure_mono (μ := (volume : Measure ℝ)) hs)
      (ENNReal.ofReal L)
    rw [interval_price _ _ _ hL] at hb
    exact mul_le_mul_left' (hb.trans (ENNReal.ofReal_le_ofReal
      (max_le_max_right _ hL₁))) _

end SimplexRay
```
