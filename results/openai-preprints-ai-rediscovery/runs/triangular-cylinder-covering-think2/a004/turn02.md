```lean
def repairChordFits (p q t h : ℝ) : Prop :=
  0 ≤ h ∧ ∃ x y : ℝ,
    |x - h*p| ≤ 1-t+h ∧ |x + h*p| ≤ 1-t-h ∧
    |y - h*q| ≤ t-h ∧ |y + h*q| ≤ t+h

noncomputable def repairChordMass (t h : ℝ) : ℝ :=
  ∫ s : ℝ in (-1)..1, h / max (t+h*s) (1-(t+h*s))

noncomputable def repairChordPrice (p q : ℝ) : ℝ :=
  ∫ s : ℝ in (-1)..1, 1 / max (max 1 |q| + s) (max 1 |p| - s)

private theorem repairChord_two_ends (r k v : ℝ) :
    (∃ w : ℝ, |w-v| ≤ r+k ∧ |w+v| ≤ r-k) ↔
      |v| ≤ r ∧ |k| ≤ r := by
  simp only [abs_le]
  constructor
  · rintro ⟨w, ⟨h₁,h₂⟩, h₃,h₄⟩
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨h₁,h₂⟩, h₃,h₄⟩
    refine ⟨max (v-(r+k)) (-v-(r-k)), ?_⟩
    rcases le_total (v-(r+k)) (-v-(r-k)) with H | H
    · rw [max_eq_right H]
      constructor <;> constructor <;> linarith
    · rw [max_eq_left H]
      constructor <;> constructor <;> linarith

private theorem repairChord_max_iff {h r v : ℝ} (hh : 0 ≤ h) :
    (|h*v| ≤ r ∧ |h| ≤ r) ↔ h * max 1 |v| ≤ r := by
  rw [abs_mul, abs_of_nonneg hh]
  constructor
  · rintro ⟨hv,hr⟩
    rcases le_total 1 |v| with H | H
    · simpa only [max_eq_right H] using hv
    · simpa only [max_eq_left H, mul_one] using hr
  · intro hr
    constructor
    · exact (mul_le_mul_of_nonneg_left (le_max_right 1 |v|) hh).trans hr
    · simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (le_max_left 1 |v|) hh).trans hr

theorem repairChord_fits_iff (p q t h : ℝ) :
    repairChordFits p q t h ↔
      0 ≤ h ∧ h * max 1 |p| ≤ 1-t ∧ h * max 1 |q| ≤ t := by
  have Y : (∃ y : ℝ, |y-h*q| ≤ t-h ∧ |y+h*q| ≤ t+h) ↔
      |h*q| ≤ t ∧ |h| ≤ t := by
    simpa only [sub_eq_add_neg, neg_neg, abs_neg] using
      repairChord_two_ends t (-h) (h*q)
  constructor
  · rintro ⟨hh,x,y,hxm,hxp,hym,hyp⟩
    exact ⟨hh, (repairChord_max_iff hh).1
      ((repairChord_two_ends (1-t) h (h*p)).1 ⟨x,hxm,hxp⟩),
      (repairChord_max_iff hh).1 (Y.1 ⟨y,hym,hyp⟩)⟩
  · rintro ⟨hh,hp,hq⟩
    obtain ⟨x,hxm,hxp⟩ := (repairChord_two_ends (1-t) h (h*p)).2
      ((repairChord_max_iff hh).2 hp)
    obtain ⟨y,hym,hyp⟩ := Y.2 ((repairChord_max_iff hh).2 hq)
    exact ⟨hh,x,y,hxm,hxp,hym,hyp⟩

theorem repairChord_sharp_tilted_price (p q : ℝ) :
    IsGreatest {v : ℝ | ∃ t h : ℝ, repairChordFits p q t h ∧
      v = repairChordMass t h} (repairChordPrice p q) := by
  let A : ℝ := max 1 |p|
  let B : ℝ := max 1 |q|
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hd : 0 < A+B := by linarith
  have hden (s : ℝ) : 0 < max (B+s) (A-s) := by
    linarith only [hA, hB, le_max_left (B+s) (A-s), le_max_right (B+s) (A-s)]
  constructor
  · let h : ℝ := (A+B)⁻¹
    let t : ℝ := h*B
    have hh : 0 < h := inv_pos.mpr hd
    have he : h*(A+B) = 1 := inv_mul_cancel₀ hd.ne'
    rw [mul_add] at he
    have ha : h*A = 1-t := by dsimp only [t]; linarith only [he]
    have hf : repairChordFits p q t h :=
      (repairChord_fits_iff p q t h).2 ⟨hh.le, ha.le, le_rfl⟩
    refine ⟨t,h,hf,?_⟩
    unfold repairChordPrice repairChordMass
    apply intervalIntegral.integral_congr
    intro s _
    change 1 / max (B+s) (A-s) = h / max (t+h*s) (1-(t+h*s))
    have h₁ : t+h*s = h*(B+s) := by dsimp only [t]; ring
    have h₂ : 1-(t+h*s) = h*(A-s) := by linear_combination -ha
    have hm : max (t+h*s) (1-(t+h*s)) = h * max (B+s) (A-s) := by
      rw [h₂,h₁]
      rcases le_total (B+s) (A-s) with H | H
      · rw [max_eq_right H, max_eq_right (mul_le_mul_of_nonneg_left H hh.le)]
      · rw [max_eq_left H, max_eq_left (mul_le_mul_of_nonneg_left H hh.le)]
    rw [hm]
    field_simp [hh.ne', (hden s).ne'] <;> ring
  · rintro v ⟨t,h,hf,rfl⟩
    obtain ⟨hh,hp,hq⟩ := (repairChord_fits_iff p q t h).1 hf
    change h*A ≤ 1-t at hp
    change h*B ≤ t at hq
    have htime (s : ℝ) : 0 < max (t+h*s) (1-(t+h*s)) := by
      linarith only [le_max_left (t+h*s) (1-(t+h*s)),
        le_max_right (t+h*s) (1-(t+h*s))]
    change (∫ s : ℝ in (-1)..1, h / max (t+h*s) (1-(t+h*s))) ≤
      ∫ s : ℝ in (-1)..1, 1 / max (B+s) (A-s)
    apply intervalIntegral.integral_mono (by norm_num)
    · apply Continuous.intervalIntegrable
      have ht : Continuous (fun s : ℝ => t+h*s) :=
        continuous_const.add (continuous_const.mul continuous_id)
      have hm : Continuous (fun s : ℝ => max (t+h*s) (1-(t+h*s))) :=
        ht.max (continuous_const.sub ht)
      exact continuous_const.div hm (fun s => (htime s).ne')
    · apply Continuous.intervalIntegrable
      have hl : Continuous (fun s : ℝ => B+s) := continuous_const.add continuous_id
      have hr : Continuous (fun s : ℝ => A-s) := continuous_const.sub continuous_id
      exact continuous_const.div (hl.max hr) (fun s => (hden s).ne')
    · intro s
      apply (div_le_div_iff₀ (htime s) (hden s)).2
      rw [one_mul]
      rcases le_total (B+s) (A-s) with H | H
      · rw [max_eq_right H, mul_sub]
        linarith only [hp, le_max_right (t+h*s) (1-(t+h*s))]
      · rw [max_eq_left H, mul_add]
        linarith only [hq, le_max_left (t+h*s) (1-(t+h*s))]
```
