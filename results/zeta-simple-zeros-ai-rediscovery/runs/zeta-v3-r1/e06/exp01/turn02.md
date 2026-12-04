```lean
open MeasureTheory
open scoped Interval

theorem crossing_segment {a b c : ℝ} {σ g v : ℝ → ℝ} (hab : a ≤ b)
    (hσ : ∀ x ∈ Set.Ioo a b, σ x = c)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (v x) x)
    (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun x => σ x * v x) volume a b ∧
      (∫ x in a..b, σ x * v x) = c * (g b - g a) := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by simp [ae_iff]
  have heq : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc a b → σ x * v x = c * v x := by
    filter_upwards [hne] with x hxb hx
    have hx' : x ∈ Set.Ioc a b := by simpa [hab] using hx
    rw [hσ x ⟨hx'.1, lt_of_le_of_ne hx'.2 hxb⟩]
  constructor
  · apply (hv.const_mul c).congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards [heq] with x hx hmem
    exact (hx hmem).symm
  · calc
      (∫ x in a..b, σ x * v x) = ∫ x in a..b, c * v x :=
        intervalIntegral.integral_congr_ae heq
      _ = c * (g b - g a) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hg hv]

theorem one_crossing {a p b l r : ℝ} {σ g v : ℝ → ℝ}
    (hap : a ≤ p) (hpb : p ≤ b)
    (hl : ∀ x ∈ Set.Ioo a p, σ x = l) (hr : ∀ x ∈ Set.Ioo p b, σ x = r)
    (hgl : ∀ x ∈ Set.uIcc a p, HasDerivAt g (v x) x)
    (hgr : ∀ x ∈ Set.uIcc p b, HasDerivAt g (v x) x)
    (hvl : IntervalIntegrable v volume a p) (hvr : IntervalIntegrable v volume p b)
    (ha : g a = 0) (hb : g b = 0) :
    -(∫ x in a..b, σ x * v x) = (r - l) * g p := by
  obtain ⟨il, el⟩ := crossing_segment hap hl hgl hvl
  obtain ⟨ir, er⟩ := crossing_segment hpb hr hgr hvr
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir, el, er, ha, hb]
  ring

theorem crossing_telescope (c u : ℕ → ℝ) (n : ℕ) :
    -(∑ i ∈ Finset.range (n + 1), c i * (u (i + 1) - u i)) =
      c 0 * u 0 - c n * u (n + 1) +
        ∑ i ∈ Finset.range n, (c (i + 1) - c i) * u (i + 1) := by
  induction n with
  | zero => simp <;> ring
  | succ n ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    linear_combination ih

#check intervalIntegral.sum_integral_adjacent_intervals
#check hasDerivAt_iff_tendsto_slope
#check Real.sign_of_pos
#check Real.sign_of_neg
#check Set.ncard_le_ncard_of_injOn
```
