```lean
open MeasureTheory Set
open scoped Interval

/-- If terminal shell energy exceeds both a threshold and the discounted old
energy by a factor `q`, there is a terminal interval entirely above threshold
on which signed input, after paying half the dissipation and normalizing by
the instantaneous energy, has integral at least `log q`. -/
theorem terminal_shell_relative_flux_budget
    {a b H q β : ℝ} (hab : a < b) (hH : 0 < H) (hq : 1 < q) (hβ : 0 ≤ β)
    {E E' D J : ℝ → ℝ}
    (hE : ContinuousOn E (Icc a b)) (hE' : ContinuousOn E' (Icc a b))
    (hD : ContinuousOn D (Icc a b)) (hJ : ContinuousOn J (Icc a b))
    (hder : ∀ s ∈ Ioo a b, HasDerivAt E (E' s) s)
    (hbal : ∀ s ∈ Icc a b, E' s + D s ≤ J s)
    (hdamp : ∀ s ∈ Icc a b, β * E s ≤ D s / 2)
    (hend : q * H ≤ E b)
    (hold : q * E a ≤ E b * Real.exp (β * (b - a))) :
    ∃ c ∈ Ico a b, (∀ s ∈ Ioc c b, H < E s) ∧
      Real.log q ≤ ∫ s in c..b, (J s - D s / 2) / E s := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hbH : H < E b := by
    nlinarith only [mul_pos (sub_pos.mpr hq) hH, hend]
  have cross (s : ℝ) (hs : s ∈ Icc a b) (hle : E s ≤ H) :
      ∃ z ∈ Icc s b, E z = H := by
    exact intermediate_value_Icc hs.2 (hE.mono (Icc_subset_Icc hs.1 le_rfl))
      (show H ∈ Icc (E s) (E b) from ⟨hle, hbH.le⟩)

  let S := insert a (Icc a b ∩ E ⁻¹' ({H} : Set ℝ))
  have hroots : IsCompact (Icc a b ∩ E ⁻¹' ({H} : Set ℝ)) := by
    first
    | exact isCompact_Icc.inter_preimage hE isClosed_singleton
    | exact isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter_preimage hE isClosed_singleton) inter_subset_left
    | have hp : IsClosed ((fun y : Icc a b => E (y : ℝ)) ⁻¹' ({H} : Set ℝ)) :=
        isClosed_singleton.preimage (continuousOn_iff_continuous_restrict.mp hE)
      have hi := hp.isCompact.image
        (continuous_subtype_val : Continuous ((↑) : Icc a b → ℝ))
      have heq : ((↑) : Icc a b → ℝ) ''
          ((fun y : Icc a b => E (y : ℝ)) ⁻¹' ({H} : Set ℝ)) =
          Icc a b ∩ E ⁻¹' ({H} : Set ℝ) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.property, hy⟩
        · rintro ⟨hx, hy⟩
          exact ⟨⟨x, hx⟩, hy, rfl⟩
      rwa [heq] at hi
  have hS : IsCompact S := hroots.insert a
  have hne : S.Nonempty := ⟨a, Or.inl rfl⟩
  obtain ⟨c, hc, hlast⟩ := hS.exists_isMaxOn hne
    (continuous_id.continuousOn : ContinuousOn (fun z : ℝ => z) S)
  have hcases : c = a ∨ (c ∈ Icc a b ∧ E c = H) := hc
  have lastRoot (z : ℝ) (hz : z ∈ Icc a b) (he : E z = H) : z ≤ c := by
    have hzS : z ∈ S := Or.inr ⟨hz, he⟩
    first
    | exact hlast hzS
    | exact hlast z hzS
    | exact (isMaxOn_iff.mp hlast) z hzS
  have hac : a ≤ c := hcases.elim (fun h => h.ge) (fun h => h.1.1)
  have hcb : c < b := by
    rcases hcases with h | ⟨hm, he⟩
    · simpa only [h] using hab
    · apply lt_of_le_of_ne hm.2
      intro heq
      rw [heq] at he
      exact hbH.ne he.symm
  have hhigh : ∀ s ∈ Ioc c b, H < E s := by
    intro s hs
    by_contra! hsmall
    have has := hac.trans hs.1.le
    obtain ⟨z, hz, he⟩ := cross s ⟨has, hs.2⟩ hsmall
    exact (not_lt_of_ge (lastRoot z ⟨has.trans hz.1, hz.2⟩ he)) (hs.1.trans_le hz.1)
  have hEc : H ≤ E c := by
    by_contra! hsmall
    obtain ⟨z, hz, he⟩ := cross c ⟨hac, hcb.le⟩ hsmall.le
    have heq := le_antisymm (lastRoot z ⟨hac.trans hz.1, hz.2⟩ he) hz.1
    rw [heq] at he
    exact hsmall.ne he
  have hpos (s : ℝ) (hs : s ∈ Icc c b) : 0 < E s := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · simpa only [← h] using hH.trans_le hEc
    · exact hH.trans (hhigh s ⟨h, hs.2⟩)
  have hnz (s : ℝ) (hs : s ∈ Icc c b) : E s ≠ 0 := (hpos s hs).ne'
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
  have toII {g : ℝ → ℝ} (hg : ContinuousOn g (Icc c b)) :
      IntervalIntegrable g volume c b := by
    first
    | exact hg.intervalIntegrable_of_Icc hcb.le
    | apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hcb.le] using hg
  have hgi : IntervalIntegrable (fun s => E' s / E s + β) volume c b :=
    toII (((hE'.mono hsub).div (hE.mono hsub) hnz).add continuousOn_const)
  have hji : IntervalIntegrable (fun s => (J s - D s / 2) / E s) volume c b := by
    apply toII
    exact ((hJ.mono hsub).sub ((hD.mono hsub).div continuousOn_const
      (fun _ _ => (by norm_num : (2 : ℝ) ≠ 0)))).div (hE.mono hsub) hnz

  have hΦ : ContinuousOn (fun s => Real.log (E s) + β * s) (Icc c b) :=
    ((hE.mono hsub).log hnz).add (continuousOn_const.mul continuousOn_id)
  have hΦ' (s : ℝ) (hs : s ∈ Ioo c b) :
      HasDerivAt (fun r => Real.log (E r) + β * r) (E' s / E s + β) s := by
    have h₁ := (hder s ⟨hac.trans_lt hs.1, hs.2⟩).log (hnz s ⟨hs.1.le, hs.2.le⟩)
    have h₂ : HasDerivAt (fun r : ℝ => β * r) β s := by
      simpa using (hasDerivAt_id s).const_mul β
    convert h₁.add h₂ using 1 <;> ring
  have hFTC : (∫ s in c..b, E' s / E s + β) =
      (Real.log (E b) + β * b) - (Real.log (E c) + β * c) := by
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcb.le hΦ hΦ' hgi
    | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hcb.le hΦ
        (fun s hs => (hΦ' s hs).hasDerivWithinAt) hgi
  refine ⟨c, ⟨hac, hcb⟩, hhigh, ?_⟩
  calc
    Real.log q ≤ (Real.log (E b) + β * b) - (Real.log (E c) + β * c) := by
      rcases hcases with h | ⟨_, he⟩
      · subst c
        have ha0 := hH.trans_le hEc
        have hi := Real.log_le_log (mul_pos hq0 ha0) hold
        rw [Real.log_mul hq0.ne' ha0.ne',
          Real.log_mul (hH.trans hbH).ne' (Real.exp_pos _).ne', Real.log_exp] at hi
        linarith only [hi]
      · have hi := Real.log_le_log (mul_pos hq0 hH) hend
        rw [Real.log_mul hq0.ne' hH.ne'] at hi
        rw [he]
        linarith only [hi, mul_nonneg hβ (sub_nonneg.mpr hcb.le)]
    _ = (∫ s in c..b, E' s / E s + β) := hFTC.symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hcb.le hgi hji
      intro s hs
      apply (le_div_iff₀ (hpos s hs)).2
      rw [add_mul, div_mul_cancel₀ _ (hnz s hs)]
      linarith only [hbal s (hsub hs), hdamp s (hsub hs)]
```
