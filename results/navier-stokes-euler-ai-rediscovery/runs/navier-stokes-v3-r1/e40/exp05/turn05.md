```lean
open Set MeasureTheory

namespace ResponseAudit

theorem low_slice_of_primitive {b c I : ℝ} {D U : ℝ → ℝ}
    (hbc : b < c) (hc : ContinuousOn U (Icc b c))
    (hd : ∀ t ∈ Ioo b c, HasDerivAt U (D t) t) (hI : U c - U b ≤ I) :
    ∃ s ∈ Ioo b c, D s ≤ I / (c-b) := by
  obtain ⟨s, hs, hh⟩ := exists_deriv_eq_slope U hbc hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
  refine ⟨s, hs, ?_⟩
  rw [← (hd s hs).deriv, hh]
  exact div_le_div_of_nonneg_right hI (sub_nonneg.mpr hbc.le)

theorem conditional_spend_barrier {s b H : ℝ} {D B : ℝ → ℝ}
    (hsb : s ≤ b) (hDc : Continuous D) (hBc : Continuous B)
    (hd : ∀ x ∈ Ioo s b, D x < H →
      ∃ d : ℝ, HasDerivAt (fun y => D y - B y) d x ∧ d ≤ 0)
    (hbudget : ∀ x ∈ Icc s b, D s + (B x - B s) < H) :
    ∀ x ∈ Icc s b, D x < H := by
  have hstart : D s < H := by simpa using hbudget s ⟨le_rfl, hsb⟩
  intro x hx
  by_contra! hbad
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hx.1 hDc.continuousOn
    (show H ∈ Icc (D s) (D x) from ⟨hstart.le, hbad⟩)
  let K : Set ℝ := Icc s x ∩ (D ⁻¹' ({H} : Set ℝ))
  have hyK : y ∈ K := ⟨hy, hy'⟩
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hDc)
  obtain ⟨m, hmK, hmin⟩ := hK.exists_isMinOn (show K.Nonempty from ⟨y, hyK⟩)
    (continuous_id.continuousOn : ContinuousOn id K)
  have hm : m ∈ Icc s x := hmK.1
  have hmH : D m = H := hmK.2
  have hsm : s < m := lt_of_le_of_ne hm.1 (by
    intro he
    rw [he, hmH] at hstart
    exact (lt_irrefl H) hstart)
  have hder (t : ℝ) (ht : t ∈ Ioo s m) :
      ∃ d : ℝ, HasDerivAt (fun y => D y - B y) d t ∧ d ≤ 0 := by
    apply hd t ⟨ht.1, ht.2.trans_le (hm.2.trans hx.2)⟩
    by_contra! hge
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc ht.1.le hDc.continuousOn
      (show H ∈ Icc (D s) (D t) from ⟨hstart.le, hge⟩)
    have hvK : v ∈ K := ⟨⟨hv.1, hv.2.trans (ht.2.le.trans hm.2)⟩, hv'⟩
    exact (not_le_of_gt (hv.2.trans_lt ht.2)) (hmin hvK)
  have hdiff : DifferentiableOn ℝ (fun y => D y - B y) (Ioo s m) := by
    intro t ht
    obtain ⟨d, hh, _⟩ := hder t ht
    exact hh.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hsl⟩ := exists_deriv_eq_slope (fun y => D y - B y) hsm
    (hDc.sub hBc).continuousOn hdiff
  obtain ⟨d, hh, hn⟩ := hder t ht
  rw [hh.deriv] at hsl
  have hnum := (div_nonpos_iff_of_pos (sub_pos.mpr hsm)).mp (hsl ▸ hn)
  have hb := hbudget m ⟨hm.1, hm.2.trans hx.2⟩
  dsimp only at hnum
  linarith only [hnum, hb, hmH]

theorem critical_product_absorption {M D H ν c η : ℝ}
    (hη : 0 ≤ η) (hν : 0 < ν) (hc : 0 ≤ c) (hM : 0 ≤ M) (hD : D ≤ H)
    (hint : η^4 ≤ c^4 * M * D) (hcap : c^4 * M * H ≤ (ν/4)^4) :
    η ≤ ν/4 := by
  have hh : η^4 ≤ (ν/4)^4 := hint.trans
    ((mul_le_mul_of_nonneg_left hD (mul_nonneg (pow_nonneg hc 4) hM)).trans hcap)
  by_contra! hbad
  exact (not_lt_of_ge hh) (pow_lt_pow_left₀ hbad (by positivity) (by decide))

end ResponseAudit

#check IsCompact.inter_right
#check IsCompact.exists_isMinOn
#check div_nonpos_iff_of_pos
#check pow_lt_pow_left₀
#check MeasureTheory.eLpNorm_mono_ae
```
