```lean
noncomputable section

def edgeMoment_f (p q : ℝ) : ℝ := (max p 0)^2 * (max q 0)^2

def edgeMoment_shift (ε y p q : ℝ) : ℝ :=
  (edgeMoment_f (p+ε*y) (q-ε*y) + edgeMoment_f (p-ε*y) (q+ε*y))/2

def edgeMoment_strip (ε p q : ℝ) : ℝ := if min p q ≤ ε then 4 else 0

def edgeMoment_mix (f : ℝ → ℝ → ℝ) (s u v : ℝ) : ℝ :=
  (f s u + f s v + 5*f u v)/4

private theorem edgeMoment_loss {p q d ε : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) (hd : |d| ≤ ε) (he : ε ≤ 1) :
    (p+d)^2*(q-d)^2 ≤ edgeMoment_f (p+d) (q-d) + ε^2*edgeMoment_strip ε p q := by
  obtain ⟨hl, hr⟩ := abs_le.mp hd
  have sqbound {a b : ℝ} (h₁ : -b ≤ a) (h₂ : a ≤ b) : a^2 ≤ b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ b+a by linarith only [h₁])]
  have bound {a b : ℝ} (ha : -ε ≤ a) (ha' : a ≤ ε) (hb : -2 ≤ b) (hb' : b ≤ 2) :
      a^2*b^2 ≤ 4*ε^2 := by
    calc
      _ ≤ ε^2*(2:ℝ)^2 :=
        mul_le_mul (sqbound ha ha') (sqbound hb hb') (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hc : 0 ≤ edgeMoment_f (p+d) (q-d) := by unfold edgeMoment_f; positivity
  have he₀ := (abs_nonneg d).trans hd
  unfold edgeMoment_strip
  by_cases h : min p q ≤ ε
  · rw [if_pos h]
    by_cases h₁ : 0 ≤ p+d
    · by_cases h₂ : 0 ≤ q-d
      · rw [edgeMoment_f, max_eq_left h₁, max_eq_left h₂]
        linarith only [sq_nonneg ε]
      · have hb := bound (a := q-d) (b := p+d) (by linarith) (by linarith)
            (by linarith) (by linarith)
        linarith only [hb, hc]
    · have hb := bound (a := p+d) (b := q-d) (by linarith) (by linarith)
          (by linarith) (by linarith)
      linarith only [hb, hc]
  · have h₁ := (lt_of_not_ge h).trans_le (min_le_left p q)
    have h₂ := (lt_of_not_ge h).trans_le (min_le_right p q)
    simp only [if_neg h, mul_zero, add_zero, edgeMoment_f,
      max_eq_left (show 0 ≤ p+d by linarith), max_eq_left (show 0 ≤ q-d by linarith)]
    exact le_rfl

private theorem edgeMoment_chord_gain {p q y ε : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) (hy : |y| ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ε^2*((p^2+q^2-4*p*q)*y^2 - edgeMoment_strip ε p q) ≤
      edgeMoment_shift ε y p q - edgeMoment_f p q := by
  have hd : |ε*y| ≤ ε := by
    rw [abs_mul, abs_of_nonneg he]
    simpa using mul_le_mul_of_nonneg_left hy he
  have h₁ := edgeMoment_loss hp hq hs hd he'
  have h₂ := edgeMoment_loss hp hq hs (d := -(ε*y)) (by simpa using hd) he'
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at h₂
  unfold edgeMoment_shift
  rw [show edgeMoment_f p q = p^2*q^2 by simp [edgeMoment_f,hp,hq]]
  nlinarith only [h₁, h₂, sq_nonneg ((ε*y)^2)]

-- At a point in the tetrahedron, retain one of the two opposite-edge charts
-- for each middle-plane direction. All prices on the omitted charts are
-- nonnegative. V is the quartic computed from the untilted chart alone.
theorem edgeMoment_fractional_chart {s u v y ε : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : s+u+v=1)
    (hy : |y| ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1) (V : ℝ) :
    1 + 8*ε^2*((s^2+2*(u-v)^2-1/2)*y^2-V) ≤
      (1-8*edgeMoment_mix edgeMoment_f s u v +
        8*ε^2*(edgeMoment_mix (edgeMoment_strip ε) s u v-V)) +
      8*edgeMoment_mix (edgeMoment_shift ε y) s u v := by
  have h₁ := edgeMoment_chord_gain hs hu (by linarith) hy he he'
  have h₂ := edgeMoment_chord_gain hs hv (by linarith) hy he he'
  have h₃ := edgeMoment_chord_gain hu hv (by linarith) hy he he'
  have hid : s^2+2*(u-v)^2-1/2 =
      (s^2+u^2-4*s*u)/4 + (s^2+v^2-4*s*v)/4 +
      5*(u^2+v^2-4*u*v)/4 := by
    linear_combination (s+u+v+1)/2 * hsum
  rw [hid]
  unfold edgeMoment_mix
  linarith only [h₁,h₂,h₃]

end
```
