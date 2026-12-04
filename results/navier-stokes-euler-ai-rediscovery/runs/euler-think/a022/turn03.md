```lean
-- For a nonvanishing Jacobi field, r = ‖Y‖, α = (log r)', and Q = r'' / r.
-- The same M bounds every label, so its integral controls growth even when
-- the label attaining the largest stretch changes with time.
theorem jacobi_common_integral_majorant
    {ι : Type*} [Nonempty ι] {r α Q : ι → ℝ → ℝ} {W : ℝ → ℝ}
    {a b T R : ℝ} (hab : a ≤ b) (hbT : b < T) (cW : Continuous W)
    (hr : ∀ i t, t ∈ Icc a b → 0 < r i t) (hR : ∀ i, r i a ≤ R)
    (dr : ∀ i t, t ∈ Icc a b → HasDerivAt (r i) (α i t * r i t) t)
    (dα : ∀ i t, t ∈ Icc a b → HasDerivAt (α i) (Q i t - α i t ^ 2) t)
    (cQ : ∀ i, ContinuousOn (Q i) (Icc a b))
    (hwork : ∀ i t, t ∈ Icc a b →
      r i a * Real.exp (((T - a) * α i a - 1 +
        (∫ s in a..t, (T - s) * Q i s) + Real.log ((T - a) / (T - t))) / 3) ≤ W t) :
    ∃ M : ℝ → ℝ, Continuous M ∧
      (∀ i t, t ∈ Icc a b → r i t ≤ M t) ∧
      (∫ t in a..b, M t) ≤ (T - a) * R / 3 + ∫ t in a..b, W t := by
  let S := fun t : ℝ => T - t
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < S t := sub_pos.mpr (ht.2.trans_lt hbT)
  have subI {t : ℝ} (ht : t ∈ Icc a b) : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have cS : Continuous S := continuous_const.sub continuous_id
  have dS (t : ℝ) : HasDerivAt S (-1) t := by
    simpa [S, Pi.sub_def, id] using (hasDerivAt_const t T).sub (hasDerivAt_id t)
  have rate (i : ι) (t : ℝ) (ht : t ∈ Icc a b) :
      S t * (α i t * r i t) + 2 * r i t ≤ 3 * W t := by
    let F := fun s => S s * α i s + 3 * Real.log (r i s) + Real.log (S s)
    let G := fun s => S s * Q i s - S s * (α i s - 1 / S s) ^ 2
    have cα : ContinuousOn (α i) (Icc a b) :=
      fun s hs => (dα i s hs).continuousAt.continuousWithinAt
    have cP : ContinuousOn (fun s => S s * Q i s) (Icc a b) :=
      cS.continuousOn.mul (cQ i)
    have cG : ContinuousOn G (Icc a b) :=
      cP.sub (cS.continuousOn.mul ((cα.sub (continuousOn_const.div cS.continuousOn
        (fun s hs => (hp s hs).ne'))).pow 2))
    have dF (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt F (G s) s := by
      have dl : HasDerivAt (fun u => Real.log (r i u)) (α i s) s := by
        convert (dr i s hs).log (hr i s hs).ne' using 1 <;>
          first | rfl | (field_simp [(hr i s hs).ne'] <;> ring)
      convert (((dS s).mul (dα i s hs)).add (dl.const_mul 3)).add
        ((dS s).log (hp s hs).ne') using 1 <;>
        first | rfl | (dsimp only [G]; field_simp [(hp s hs).ne'] <;> ring)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := t)
      (f := F) (fun s hs => dF s (subI ht hs)) (cG.mono (subI ht)).intervalIntegrable
    have hi : (∫ s in a..t, G s) ≤ ∫ s in a..t, S s * Q i s := by
      apply intervalIntegral.integral_mono_on ht.1 (cG.mono (subI ht)).intervalIntegrable
        (cP.mono (subI ht)).intervalIntegrable
      intro s hs
      exact sub_le_self _ (mul_nonneg (hp s ⟨hs.1, hs.2.trans ht.2⟩).le (sq_nonneg _))
    rw [he] at hi
    let A := (S a * α i a - 1 + (∫ s in a..t, S s * Q i s) +
      Real.log (S a / S t)) / 3
    let L := Real.log (r i t / r i a)
    have hlog : S t * α i t - 1 ≤ 3 * (A - L) := by
      dsimp only [A, L]
      rw [Real.log_div (hp a ha).ne' (hp t ht).ne',
        Real.log_div (hr i t ht).ne' (hr i a ha).ne']
      dsimp only [F] at hi
      linarith only [hi]
    have hx : S t * α i t + 2 ≤ 3 * Real.exp (A - L) := by
      linarith only [hlog, Real.add_one_le_exp (A - L)]
    have hex : Real.exp (A - L) * r i t = r i a * Real.exp A := by
      rw [Real.exp_sub, show Real.exp L = r i t / r i a from
        Real.exp_log (div_pos (hr i t ht) (hr i a ha))]
      field_simp [(hr i t ht).ne', (hr i a ha).ne'] <;> ring
    have hw : r i a * Real.exp A ≤ W t := hwork i t ht
    calc
      _ = (S t * α i t + 2) * r i t := by ring
      _ ≤ (3 * Real.exp (A - L)) * r i t := mul_le_mul_of_nonneg_right hx (hr i t ht).le
      _ = 3 * (r i a * Real.exp A) := by rw [mul_assoc, hex]
      _ ≤ 3 * W t := by linarith only [hw]
  let B := fun s => W s / (max (S b) (S s)) ^ 3
  have hmax (s : ℝ) : 0 < max (S b) (S s) := (hp b hb).trans_le (le_max_left _ _)
  have cB : Continuous B := cW.div ((continuous_const.max cS).pow 3)
    (fun s => pow_ne_zero 3 (hmax s).ne')
  have eB (s : ℝ) (hs : s ∈ Icc a b) : B s = W s / S s ^ 3 := by
    dsimp only [B]
    rw [max_eq_right (show S b ≤ S s from sub_le_sub_left hs.2 T)]
  let J := fun t : ℝ => ∫ s in a..t, B s
  have dJ (t : ℝ) : HasDerivAt J (B t) t := by
    first
    | exact cB.integral_hasDerivAt_right a t
    | exact cB.integral_hasDerivAt a t
    | exact intervalIntegral.integral_hasDerivAt_right (cB.intervalIntegrable a t)
        cB.stronglyMeasurable.stronglyMeasurableAtFilter cB.continuousAt
  have cJ : Continuous J := continuous_iff_continuousAt.2 (fun t => (dJ t).continuousAt)
  have ja : J a = 0 := by simp [J]
  let M := fun t => S t ^ 2 * (R / S a ^ 2 + 3 * J t)
  have cM : Continuous M := (cS.pow 2).mul (continuous_const.add (continuous_const.mul cJ))
  have ma : M a = R := by
    simp only [M, ja, mul_zero, add_zero]
    field_simp [(hp a ha).ne']
  have dom (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : r i t ≤ M t := by
    let F := fun s => r i s / S s ^ 2 - 3 * J s
    let D := fun s => (S s * (α i s * r i s) + 2 * r i s) / S s ^ 3 - 3 * B s
    have dF (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt F (D s) s := by
      have d := ((dr i s hs).div ((dS s).pow 2) (pow_ne_zero 2 (hp s hs).ne')).sub
        ((dJ s).const_mul 3)
      convert d using 1 <;> first | rfl |
        (simp only [D, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
         field_simp [(hp s hs).ne'] <;> ring)
    have nd (s : ℝ) (hs : s ∈ Icc a b) : D s ≤ 0 := by
      dsimp only [D]
      rw [eB s hs, ← mul_div_assoc]
      exact sub_nonpos.mpr (div_le_div_of_nonneg_right (rate i s hs) (by positivity [hp s hs]))
    have hdec : F t ≤ F a := by
      rcases ht.1.eq_or_lt with he | hlt
      · rw [he]
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
      obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F D hlt
        (fun u hu => (dF u (hsub hu)).continuousAt.continuousWithinAt)
        (fun u hu => dF u (hsub ⟨hu.1.le, hu.2.le⟩))
      have hn := nd s (hsub ⟨hs.1.le, hs.2.le⟩)
      rw [he] at hn
      have hh := (div_le_iff₀ (sub_pos.mpr hlt)).1 hn
      linarith only [hh]
    change r i t / S t ^ 2 - 3 * J t ≤ r i a / S a ^ 2 - 3 * J a at hdec
    rw [ja, mul_zero, sub_zero] at hdec
    have h₀ := div_le_div_of_nonneg_right (hR i) (sq_nonneg (S a))
    have hq : r i t / S t ^ 2 ≤ R / S a ^ 2 + 3 * J t := by linarith only [hdec, h₀]
    calc
      _ ≤ (R / S a ^ 2 + 3 * J t) * S t ^ 2 := (div_le_iff₀ (sq_pos_of_pos (hp t ht))).1 hq
      _ = M t := mul_comm _ _
  refine ⟨M, cM, dom, ?_⟩
  have dSM (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun u => S u * M u) (3 * W s - 3 * M s) s := by
    have d := (dS s).mul (((dS s).pow 2).mul
      ((hasDerivAt_const s (R / S a ^ 2)).add ((dJ s).const_mul 3)))
    convert d using 1 <;> first | rfl |
      (simp only [M, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Nat.cast_ofNat,
        Nat.reduceSub, pow_one, eB s hs]
       field_simp [(hp s hs).ne', (hp a ha).ne'] <;> ring)
  have iW : IntervalIntegrable (fun s => 3 * W s) volume a b :=
    (continuous_const.mul cW).intervalIntegrable a b
  have iM : IntervalIntegrable (fun s => 3 * M s) volume a b :=
    (continuous_const.mul cM).intervalIntegrable a b
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun s => S s * M s) (fun s hs => dSM s (subI hb hs)) (iW.sub iM)
  rw [intervalIntegral.integral_sub iW iM, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ma] at he
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hterm := mul_nonneg (hp b hb).le ((hr i b hb).le.trans (dom i b hb))
  change (∫ t in a..b, M t) ≤ S a * R / 3 + ∫ t in a..b, W t
  linarith only [he, hterm]
```
