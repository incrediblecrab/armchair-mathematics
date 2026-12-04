```lean
open Set

/-- The unforced scalar energy and enstrophy inequalities permit finite-time
unbounded enstrophy exactly when `2 * ν ≤ κ * e * x`. In the forward direction
both inequalities hold with equality and `T = 1 / (2 * κ * x^2)`.
The witnesses are scalar functions, not Navier–Stokes solutions. -/
set_option maxHeartbeats 2000000 in
theorem sharp_unforced_scalar_enstrophy_threshold
    {ν κ e x : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (hx : 0 < x) :
    2 * ν ≤ κ * e * x ↔
      ∃ (T : ℝ) (E X : ℝ → ℝ), 0 < T ∧ E 0 = e ∧ X 0 = x ∧
        ContinuousOn E (Ico 0 T) ∧ ContinuousOn X (Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, 0 ≤ E t ∧ 0 ≤ X t) ∧
        (∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ E t ∧ DifferentiableAt ℝ X t ∧
          deriv E t + 2 * ν * X t ≤ 0 ∧ deriv X t ≤ κ * (X t)^3) ∧
        ∀ M : ℝ, ∃ t ∈ Ico 0 T, M < X t := by
  constructor
  · intro hlarge
    let c := 2 * κ * x^2
    let k := 2 * ν / (κ * x)
    let T := 1 / c
    let q : ℝ → ℝ := fun t => Real.sqrt (1 - c*t)
    let E : ℝ → ℝ := fun t => e - k + k * q t
    let X : ℝ → ℝ := fun t => x / q t
    have hc : 0 < c := by dsimp only [c]; positivity
    have hk : 0 < k := div_pos (by positivity) (mul_pos hκ hx)
    have hke : k ≤ e :=
      (div_le_iff₀ (mul_pos hκ hx)).2 (by linarith only [hlarge])
    have hrad {t : ℝ} (ht : t < T) : 0 < 1 - c*t := by
      have hh : t*c < 1 := (lt_div_iff₀ hc).1 ht
      linarith only [hh]
    have hq {t : ℝ} (ht : t < T) : 0 < q t := Real.sqrt_pos.2 (hrad ht)
    have hqd (t : ℝ) (ht : t < T) : HasDerivAt q (-c / (2 * q t)) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_const t c).mul (hasDerivAt_id t))
      change HasDerivAt (fun r : ℝ => 1 - c*r) _ t at h
      have hd : HasDerivAt (fun r : ℝ => 1 - c*r) (-c) t := by simpa using h
      exact hd.sqrt (hrad ht).ne'
    have hdE (t : ℝ) (ht : t < T) : HasDerivAt E (-(2 * ν * X t)) t := by
      have h := (hasDerivAt_const t (e-k)).add
        ((hasDerivAt_const t k).mul (hqd t ht))
      change HasDerivAt E _ t at h
      convert h using 1 <;> dsimp only [X, k, c] <;>
        field_simp [hκ.ne', hx.ne', (hq ht).ne'] <;> ring
    have hdX (t : ℝ) (ht : t < T) : HasDerivAt X (κ * (X t)^3) t := by
      have h := (hasDerivAt_const t x).div (hqd t ht) (hq ht).ne'
      change HasDerivAt X _ t at h
      convert h using 1 <;> dsimp only [X, c] <;>
        field_simp [(hq ht).ne'] <;> ring
    have hq0 : q 0 = 1 := by simp [q]
    refine ⟨T, E, X, one_div_pos.mpr hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [E, hq0]
    · simp [X, hq0]
    · exact fun t ht => (hdE t ht.2).continuousAt.continuousWithinAt
    · exact fun t ht => (hdX t ht.2).continuousAt.continuousWithinAt
    · intro t ht
      exact ⟨add_nonneg (sub_nonneg.mpr hke) (mul_nonneg hk.le (hq ht.2).le),
        (div_pos hx (hq ht.2)).le⟩
    · intro t ht
      refine ⟨(hdE t ht.2).differentiableAt, (hdX t ht.2).differentiableAt,
        ?_, (hdX t ht.2).deriv.le⟩
      linarith only [(hdE t ht.2).deriv]
    · intro M
      let z := x + |M| + 1
      have hz : 0 < z := by dsimp only [z]; linarith only [abs_nonneg M, hx]
      have hxz : x < z := by dsimp only [z]; linarith only [abs_nonneg M]
      have hMz : M < z := by dsimp only [z]; linarith only [le_abs_self M, hx]
      let s := x / z
      have hs : 0 < s := div_pos hx hz
      have hslt : s < 1 := (div_lt_iff₀ hz).2 (by simpa only [one_mul] using hxz)
      have hs2 : s^2 ≤ 1 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hslt.le) (add_nonneg zero_le_one hs.le)]
      let t := (1 - s^2) / c
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs2) hc.le
      have ht : t < T := div_lt_div_of_pos_right (sub_lt_self 1 (pow_pos hs 2)) hc
      have hid : 1 - c*t = s^2 := by dsimp only [t]; field_simp [hc.ne'] <;> ring
      have hqt : q t = s := by
        change Real.sqrt (1 - c*t) = s
        rw [hid, Real.sqrt_sq hs.le]
      have hval : X t = z := by
        change x / q t = z
        rw [hqt]
        dsimp only [s]
        field_simp [hx.ne', hz.ne'] <;> ring
      exact ⟨t, ⟨ht0, ht⟩, hval.symm ▸ hMz⟩
  · rintro ⟨T, E, X, hT, hE0, hX0, hcE, hcX, hn, hode, hpeak⟩
    by_contra! hsmall
    have he0 : 0 ≤ e := by
      simpa only [hE0] using (hn 0 ⟨le_rfl, hT⟩).1
    have hden : 0 < κ*e + 1 := by linarith only [mul_nonneg hκ.le he0]
    let ε := (2*ν - κ*e*x) / (κ*e + 1)
    have hε : 0 < ε := div_pos (sub_pos.mpr hsmall) hden
    have hεeq : ε * (κ*e + 1) = 2*ν - κ*e*x := by
      dsimp only [ε]
      field_simp [hden.ne']
    have hsm : κ*e*(x+ε) < 2*ν := by linarith only [hεeq, hε]
    let Y : ℝ → ℝ := fun t => X t + ε
    have hY (t : ℝ) (ht : t ∈ Ico 0 T) : 0 < Y t :=
      add_pos_of_nonneg_of_pos (hn t ht).2 hε
    let k := κ / (2*ν)
    have hk : 0 ≤ k := div_nonneg hκ.le (by positivity)
    let J : ℝ → ℝ := fun t => 1 / Y t - k * E t
    have hj0 : 0 < J 0 := by
      change 0 < 1 / (X 0 + ε) - κ / (2*ν) * E 0
      rw [hX0, hE0]
      apply sub_pos.mpr
      apply (lt_div_iff₀ (add_pos hx hε)).2
      calc
        κ / (2*ν) * e * (x+ε) = κ*e*(x+ε) / (2*ν) := by ring
        _ < 1 := (div_lt_iff₀ (by positivity : 0 < 2*ν)).2
          (by simpa only [one_mul] using hsm)
    obtain ⟨t, ht, hbad⟩ := hpeak (1 / J 0)
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hcY : ContinuousOn Y (Icc 0 t) := (hcX.mono hsub).add continuousOn_const
    have hcJ : ContinuousOn J (Icc 0 t) :=
      (continuousOn_const.div hcY (fun s hs => (hY s (hsub hs)).ne')).sub
        (continuousOn_const.mul (hcE.mono hsub))
    have hdJ (s : ℝ) (hs : s ∈ Ioo 0 t) :
        ∃ d : ℝ, HasDerivAt J d s ∧ 0 ≤ d := by
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hsC : s ∈ Ico 0 T := ⟨hs.1.le, hsT.2⟩
      obtain ⟨he, hxd, hde, hdx⟩ := hode s hsT
      have hy : HasDerivAt Y (deriv X s) s := by
        have hh := hxd.hasDerivAt.add (hasDerivAt_const s ε)
        change HasDerivAt Y (deriv X s + 0) s at hh
        simpa only [add_zero] using hh
      have hxy : X s ≤ Y s := le_add_of_nonneg_right hε.le
      have hsq := pow_le_pow_left₀ (hn s hsC).2 hxy 2
      have hinv : -(κ * X s) ≤ -deriv X s / (Y s)^2 := by
        apply (le_div_iff₀ (pow_pos (hY s hsC) 2)).2
        linarith only [hdx, mul_le_mul_of_nonneg_left hsq (mul_nonneg hκ.le (hn s hsC).2)]
      have he' : deriv E s ≤ -(2 * ν * X s) := by linarith only [hde]
      have hcancel : k * -(2 * ν * X s) = -(κ * X s) := by
        dsimp only [k]
        field_simp [hν.ne'] <;> ring
      have hm := mul_le_mul_of_nonneg_left he' hk
      rw [hcancel] at hm
      have hh := ((hasDerivAt_const s (1 : ℝ)).div hy (hY s hsC).ne').sub
        ((hasDerivAt_const s k).mul he.hasDerivAt)
      change HasDerivAt J _ s at hh
      refine ⟨_, hh, ?_⟩
      simpa only [zero_mul, mul_zero, one_mul, mul_one, zero_sub, zero_add, add_zero]
        using sub_nonneg.mpr (hm.trans hinv)
    have hmono : MonotoneOn J (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcJ
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨d, hd, _⟩ := hdJ s hs
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨d, hd, hd0⟩ := hdJ s hs
        rwa [hd.deriv]
    have hJle : J 0 ≤ 1 / Y t :=
      (hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1).trans
        (sub_le_self _ (mul_nonneg hk (hn t ht).1))
    have hupper : Y t ≤ 1 / J 0 := (le_div_iff₀ hj0).2 (by
      linarith only [(le_div_iff₀ (hY t ht)).1 hJle])
    exact (not_lt_of_ge ((le_add_of_nonneg_right hε.le : X t ≤ Y t).trans hupper)) hbad
```
