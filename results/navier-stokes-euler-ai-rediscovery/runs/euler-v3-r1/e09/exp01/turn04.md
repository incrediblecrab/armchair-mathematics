```lean
namespace HermiteCover

theorem riccati_weight {e de : ℝ → ℝ} {T β l h : ℝ}
    (hT : 0 < T) (hlh : l < h)
    (ce : ContinuousOn e (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, 0 < e t + h)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt e (de t) t)
    (hr : ∀ t ∈ Ioo 0 T, de t ≤ β * (e t + l) * (e t + h)) :
    (e T + l) / (e T + h) * Real.exp (-(β * (h - l)) * T) ≤
      (e 0 + l) / (e 0 + h) := by
  let c := β * (h - l)
  let F := fun t => (e t + l) / (e t + h) * Real.exp (-c * t)
  let D := fun t => (de t * (h - l) / (e t + h)^2 - c * ((e t + l) / (e t + h))) *
    Real.exp (-c * t)
  have cf : ContinuousOn F (Icc 0 T) :=
    (((ce.add continuousOn_const).div (ce.add continuousOn_const)
      (fun t ht => (hp t ht).ne'))).mul (by fun_prop)
  have df (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (D t) t := by
    have hn := (hp t ⟨ht.1.le, ht.2.le⟩).ne'
    have dq := ((hd t ht).add_const l).div ((hd t ht).add_const h) hn
    have dx : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    convert dq.mul dx.exp using 1 <;>
      first | rfl | (dsimp [D, F]; field_simp [hn] <;> ring)
  have nd (t : ℝ) (ht : t ∈ Ioo 0 T) : D t ≤ 0 := by
    have hn := hp t ⟨ht.1.le, ht.2.le⟩
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (by positivity : 0 < (e t + h)^2)).2
    calc
      de t * (h - l) ≤ (β * (e t + l) * (e t + h)) * (h - l) :=
        mul_le_mul_of_nonneg_right (hr t ht) (sub_nonneg.mpr hlh.le)
      _ = c * ((e t + l) / (e t + h)) * (e t + h)^2 := by
        dsimp [c]
        field_simp [hn.ne'] <;> ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F D hT cf df
  have hn := nd t ht
  rw [he] at hn
  have hs := (div_le_iff₀ (sub_pos.mpr hT)).1 hn
  have hf : F T ≤ F 0 := by linarith only [hs]
  simpa [F, c] using hf

private theorem exp_factor_lower :
    (263/2000 : ℝ) ≤ Real.exp (-(79/1000 * (293/1000 - 37/1000)) * 100) := by
  have h₁ : (46931/50000 : ℝ) ≤ (1 - 79/20000 : ℝ)^16 := by norm_num
  have h₂ : (1 - 79/20000 : ℝ) ≤ Real.exp (-79/20000) := by
    linarith only [Real.add_one_le_exp (-79/20000 : ℝ)]
  calc
    (263/2000 : ℝ) ≤ (46931/50000 : ℝ)^32 := by norm_num
    _ ≤ ((1 - 79/20000 : ℝ)^16)^32 := pow_le_pow_left₀ (by norm_num) h₁ 32
    _ = (1 - 79/20000 : ℝ)^512 := by rw [← pow_mul]
    _ ≤ (Real.exp (-79/20000))^512 := pow_le_pow_left₀ (by norm_num) h₂ 512
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1 <;> norm_num

theorem box_100_bound {e de : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T) (hT : T ≤ 100)
    (ce : ContinuousOn e (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (hi : e 0 ≤ 1/640)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt e (de t) t)
    (hr : ∀ t ∈ Ioo 0 T,
      de t ≤ 79/1000 * (e t + 37/1000) * (e t + 293/1000)) :
    e T ≤ 315699797/5519000 := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    linarith only [hi]
  have pos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < e s + 293/1000 := by
    linarith only [hn s hs]
  have hw := riccati_weight h (by norm_num : (37/1000 : ℝ) < 293/1000) ce pos hd hr
  have hq : (263/2000 : ℝ) ≤ Real.exp (-(79/1000 * (293/1000 - 37/1000)) * T) :=
    exp_factor_lower.trans (Real.exp_le_exp.mpr (by linarith only [hT]))
  have hinit : (e 0 + 37/1000) / (e 0 + 293/1000) ≤
      ((1/640 : ℝ) + 37/1000) / (1/640 + 293/1000) := by
    apply (div_le_iff₀ (pos 0 ⟨le_rfl, h.le⟩)).2
    linarith only [hi]
  have het := hn T ⟨h.le, le_rfl⟩
  have hfrac : 0 ≤ (e T + 37/1000) / (e T + 293/1000) := by positivity
  have hx := (mul_le_mul_of_nonneg_left hq hfrac).trans (hw.trans hinit)
  have hy := (le_div_iff₀ (by norm_num : (0 : ℝ) < 263/2000)).2 hx
  have hz := (div_le_iff₀ (pos T ⟨h.le, le_rfl⟩)).1 hy
  linarith only [hz]

end HermiteCover
```
