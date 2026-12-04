```lean
/-- A signed pressure bound is needed only at times when the normalized
vorticity magnitude is increasing. For a nonvanishing Jacobi field `q`,
take `L = log ‖q‖`, `a = L'`, and `K = (‖q‖)'' / ‖q‖`. With `β < 1`,
a bound uniform in paths and terminal times gives a time-integrable
vorticity majorant. -/
theorem signed_pressure_growth_on_increasing_times
    {L a K : ℝ → ℝ} {l b T β C : ℝ}
    (hlb : l ≤ b) (hb : b < T) (hβ : 0 ≤ β)
    (hL : ∀ s ∈ Icc l b, HasDerivAt L (a s) s)
    (ha : ∀ s ∈ Icc l b, HasDerivAt a (K s - a s ^ 2) s)
    (cK : ContinuousOn K (Icc l b))
    (hwork : ∀ t ∈ Ioo l b, β < (T - t) * a t →
      (∫ s in l..t, (T - s) * K s - β * (β + 1) / (T - s)) ≤ C) :
    (2 * β + 1) * (L b - L l + β * (Real.log (T - b) - Real.log (T - l))) ≤
      max 0 (C + (T - l) * a l - β) := by
  let r (s : ℝ) := T - s
  let d := 2 * β + 1
  let F (s : ℝ) := d * (L s - L l + β * (Real.log (r s) - Real.log (r l)))
  let M := max 0 (C + r l * a l - β)
  have hd : 0 < d := by dsimp [d]; linarith
  have hr (s : ℝ) (hs : s ∈ Icc l b) : 0 < r s := sub_pos.mpr (hs.2.trans_lt hb)
  have dr (s : ℝ) : HasDerivAt r (-1) s := by
    convert (hasDerivAt_const s T).sub (hasDerivAt_id s) using 1 <;>
      first | rfl | norm_num [r, Pi.sub_def, id]
  have dF (s : ℝ) (hs : s ∈ Icc l b) :
      HasDerivAt F (d * (a s - β / r s)) s := by
    have hlog := (dr s).log (hr s hs).ne'
    convert (((hL s hs).sub_const (L l)).add
      ((hlog.sub_const (Real.log (r l))).const_mul β)).const_mul d using 1 <;>
      first | rfl | (field_simp [(hr s hs).ne'] <;> ring)
  have cF : ContinuousOn F (Icc l b) :=
    fun s hs => (dF s hs).continuousAt.continuousWithinAt
  have hFl : F l = 0 := by simp [F]
  change F b ≤ M
  by_contra! hbig

  -- After the last time below the proposed bound, some interior time
  -- violates the bound and has strictly positive normalized growth.
  let f : Icc l b → ℝ := fun s => F s
  let Z : Set (Icc l b) := {s | f s ≤ M}
  have cf : Continuous f := continuousOn_iff_continuous_restrict.mp cF
  have hZ : IsCompact Z := (isClosed_le cf continuous_const).isCompact
  have hnZ : Z.Nonempty := by
    refine ⟨⟨l, le_rfl, hlb⟩, ?_⟩
    change F l ≤ M
    rw [hFl]
    exact le_max_left _ _
  obtain ⟨c, hc, hmax⟩ := hZ.exists_isMaxOn hnZ
    (continuous_subtype_val.continuousOn : ContinuousOn (fun s : Icc l b => (s : ℝ)) Z)
  have hcF : F c ≤ M := hc
  have hcb : (c : ℝ) < b := lt_of_le_of_ne c.property.2 (by
    intro he
    rw [he] at hcF
    exact (not_le_of_gt hbig) hcF)
  have hsub : Icc (c : ℝ) b ⊆ Icc l b := Icc_subset_Icc c.property.1 le_rfl
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope F
    (fun s => d * (a s - β / r s)) hcb (cF.mono hsub)
    (fun s hs => dF s (hsub ⟨hs.1.le, hs.2.le⟩))
  have hti : t ∈ Icc l b := hsub ⟨ht.1.le, ht.2.le⟩
  have hFt : M < F t := by
    by_contra! hsmall
    let u : Icc l b := ⟨t, hti⟩
    have hu : u ∈ Z := hsmall
    have hle : (u : ℝ) ≤ (c : ℝ) := by
      first | exact hmax hu | exact hmax u hu | exact (isMaxOn_iff.mp hmax) u hu
    exact (not_le_of_gt ht.1) hle
  have hpos : 0 < d * (a t - β / r t) := by
    rw [hslope]
    exact div_pos (sub_pos.mpr (hcF.trans_lt hbig)) (sub_pos.mpr hcb)
  have hstretch : β < r t * a t := by
    have hh : β / r t < a t := by
      by_contra! hle
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hle))) hpos
    simpa only [mul_comm] using (div_lt_iff₀ (hr t hti)).mp hh

  let e (s : ℝ) := r s * K s - β * (β + 1) / r s
  let cost (s : ℝ) := (r s * a s - β) ^ 2 / r s
  have hW : (∫ s in l..t, e s) ≤ C :=
    hwork t ⟨c.property.1.trans_lt ht.1, ht.2⟩ hstretch
  have hder (s : ℝ) (hs : s ∈ Icc l b) :
      HasDerivAt (fun u => r u * a u + F u) (e s - cost s) s := by
    convert ((dr s).mul (ha s hs)).add (dF s hs) using 1 <;>
      first | rfl | (dsimp only [e, cost, d]; field_simp [(hr s hs).ne'] <;> ring)
  have hlt : uIcc l t ⊆ Icc l b := by
    rw [uIcc_of_le hti.1]
    exact Icc_subset_Icc le_rfl hti.2
  have cr : Continuous r := continuous_const.sub continuous_id
  have ca : ContinuousOn a (uIcc l t) :=
    fun s hs => (ha s (hlt hs)).continuousAt.continuousWithinAt
  have ce : ContinuousOn e (uIcc l t) :=
    (cr.continuousOn.mul (cK.mono hlt)).sub
      (continuousOn_const.div cr.continuousOn (fun s hs => (hr s (hlt hs)).ne'))
  have cc : ContinuousOn cost (uIcc l t) :=
    (((cr.continuousOn.mul ca).sub continuousOn_const).pow 2).div cr.continuousOn
      (fun s hs => (hr s (hlt hs)).ne')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := l) (b := t) (fun s hs => hder s (hlt hs)) (ce.sub cc).intervalIntegrable
  rw [intervalIntegral.integral_sub ce.intervalIntegrable cc.intervalIntegrable] at he
  have hnn : 0 ≤ ∫ s in l..t, cost s :=
    intervalIntegral.integral_nonneg hti.1 (fun s hs =>
      div_nonneg (sq_nonneg _) (hr s ⟨hs.1, hs.2.trans hti.2⟩).le)
  have hMC : C + r l * a l - β ≤ M := le_max_right _ _
  linarith only [he, hW, hnn, hMC, hFt, hstretch, hFl]
```
