```lean
namespace SignedCurvature

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

def squash (L v : ℝ) : ℝ := v / Real.sqrt (L^2 + v^2)

theorem abs_squash_le_one {L : ℝ} (hL : 0 < L) (v : ℝ) :
    |squash L v| ≤ 1 := by
  have hr : 0 < Real.sqrt (L^2 + v^2) := Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hL) (sq_nonneg v))
  rw [squash, abs_div, abs_of_pos hr, div_le_one hr, ← Real.sqrt_sq_eq_abs v]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg L))

theorem signed_piece {a b s : ℝ} (hab : a ≤ b) {F W D : ℝ → ℝ}
    (hs : ∀ x ∈ Ioo a b, Real.sign (F x) = s)
    (hW : ∀ x, HasDerivAt W (D x) x) (hD : Continuous D) :
    (∫ x in a..b, Real.sign (F x) * D x) = s * (W b - W a) := by
  calc
    _ = ∫ x in a..b, s * D x := by
      simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [hs x hx])
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x)
          (hD.intervalIntegrable a b)]

theorem telescope (s w : ℕ → ℝ) (n : ℕ) :
    -(∑ i ∈ Finset.range (n+1), s i * (w (i+1) - w i)) =
      s 0 * w 0 - s n * w (n+1) +
        ∑ i ∈ Finset.range n, (s (i+1) - s i) * w (i+1) := by
  induction n with
  | zero => simp <;> ring
  | succ n ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    linear_combination ih

theorem jump {F : ℝ → ℝ} {a r b sl sr d : ℝ} (L : ℝ)
    (ha : a < r) (hb : r < b) (hz : F r = 0) (hd : HasDerivAt F d r)
    (hl : ∀ x ∈ Ioo a r, Real.sign (F x) = sl)
    (hr : ∀ x ∈ Ioo r b, Real.sign (F x) = sr) :
    (sr - sl) * squash L d = 2 * squash L |d| := by
  by_cases h0 : d = 0
  · simp [h0, squash]
  have ht : Tendsto (fun x => d * slope F r x) (𝓝[≠] r) (𝓝 (d*d)) :=
    tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.mp hd)
  have he := ht.eventually (lt_mem_nhds (mul_self_pos.mpr h0))
  have hlf : 𝓝[<] r ≤ 𝓝[≠] r := nhdsWithin_mono _ (fun _ hx => ne_of_lt hx)
  have hrf : 𝓝[>] r ≤ 𝓝[≠] r := nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
  have h₁ : ∀ᶠ x in 𝓝[<] r, x < r := self_mem_nhdsWithin
  have h₂ : ∀ᶠ x in 𝓝[<] r, a < x := (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ y in 𝓝[>] r, r < y := self_mem_nhdsWithin
  have h₄ : ∀ᶠ y in 𝓝[>] r, y < b := (gt_mem_nhds hb).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx, hxr, hax⟩ := ((he.filter_mono hlf).and (h₁.and h₂)).exists
  obtain ⟨y, hy, hry, hyb⟩ := ((he.filter_mono hrf).and (h₃.and h₄)).exists
  change 0 < d * slope F r x at hx
  change 0 < d * slope F r y at hy
  have hpx := mul_neg_of_pos_of_neg hx (sub_neg.mpr hxr)
  have hpy := mul_pos hy (sub_pos.mpr hry)
  rw [mul_assoc, slope_def_field, hz, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hxr.ne)] at hpx
  rw [mul_assoc, slope_def_field, hz, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hry.ne')] at hpy
  rw [← hl x ⟨hax,hxr⟩, ← hr y ⟨hry,hyb⟩]
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have hfx : 0 < F x := by rcases mul_neg_iff.mp hpx with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
    have hfy : F y < 0 := by rcases mul_pos_iff.mp hpy with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
    simp [Real.sign_of_pos hfx, Real.sign_of_neg hfy, abs_of_neg hn, squash] <;> ring
  · have hfx : F x < 0 := by rcases mul_neg_iff.mp hpx with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
    have hfy : 0 < F y := by rcases mul_pos_iff.mp hpy with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
    rw [Real.sign_of_neg hfx, Real.sign_of_pos hfy, abs_of_pos hp]
    ring

theorem mesh_identity (n : ℕ) (u s : ℕ → ℝ) (L : ℝ) (F V φ D : ℝ → ℝ)
    (hu : ∀ i < n+1, u i < u (i+1))
    (hz : ∀ i < n, F (u (i+1)) = 0)
    (hs : ∀ i < n+1, ∀ x ∈ Ioo (u i) (u (i+1)), Real.sign (F x) = s i)
    (hF : ∀ x, HasDerivAt F (V x) x)
    (hW : ∀ x, HasDerivAt (fun t => φ t * squash L (V t)) (D x) x)
    (hD : Continuous D)
    (hint : ∀ i < n+1,
      IntervalIntegrable (fun x => Real.sign (F x) * D x) volume (u i) (u (i+1)))
    (ha : φ (u 0) = 0) (hb : φ (u (n+1)) = 0) :
    -(∫ x in u 0..u (n+1), Real.sign (F x) * D x) =
      2 * ∑ i ∈ Finset.range n, φ (u (i+1)) * squash L |V (u (i+1))| := by
  let W := fun x => φ x * squash L (V x)
  have hparts : (∫ x in u 0..u (n+1), Real.sign (F x) * D x) =
      ∑ i ∈ Finset.range (n+1), s i * (W (u (i+1)) - W (u i)) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals hint]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact signed_piece (hu i hi').le (hs i hi') hW hD
  rw [hparts, telescope s (fun i => W (u i)) n]
  simp only [W, ha, hb, zero_mul, mul_zero, sub_zero, zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hj := jump L (hu i (by omega)) (hu (i+1) (by omega)) (hz i hi')
    (hF (u (i+1))) (hs i (by omega)) (hs (i+1) (by omega))
  linear_combination φ (u (i+1)) * hj

end
end SignedCurvature
```
