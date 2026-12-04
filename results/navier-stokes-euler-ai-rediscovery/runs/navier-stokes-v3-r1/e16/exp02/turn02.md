```lean
open Set in
theorem pressure_packet_jet_selection
    {β : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {a h d C l r : ℝ}
    (hh : 0 < h) (hd : 0 < d) (hlr : l ≤ r)
    (hc : ContinuousOn β (Icc l r)) (hl : 0 < β l) (hr : β r ≤ 0)
    (hH : ∀ L ≥ 1, ∀ θ ∈ Icc l r, d * L^3 - C * L^2 ≤ H L θ)
    (B : ℝ) :
    ∃ L ≥ 1, ∃ θ ∈ Icc l r,
      B < (a + L^2 * β θ) / h^2 ∧
      B < H L θ / h^2 - 2 * (a + L^2 * β θ)^2 / h^3 := by
  obtain ⟨L, hL⟩ := exists_gt
    (max (max (max (1 : ℝ) |a|) (2 / β l))
      (max (B * h^2) ((h*C + 2 + (|B|+1)*h^3) / (h*d))))
  simp only [max_lt_iff] at hL
  obtain ⟨⟨⟨h1, ha⟩, hp⟩, hB, hD⟩ := hL
  have hLpos : 0 < L := by linarith
  have hL2 : 0 < L^2 := by positivity
  have htarget : (L-a)/L^2 ∈ Icc (β r) (β l) := by
    constructor
    · exact hr.trans (div_nonneg (by linarith [le_abs_self a]) hL2.le)
    · apply (div_le_iff₀ hL2).2
      have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hl).1 hp) hLpos
      nlinarith only [hm, ha, neg_le_abs a]
  obtain ⟨θ, hθ, hv⟩ := intermediate_value_Icc' hlr hc htarget
  have htune : a + L^2 * β θ = L := by
    rw [hv]
    field_simp [hLpos.ne'] <;> ring
  refine ⟨L, h1.le, θ, hθ, ?_, ?_⟩
  · rw [htune]
    exact (lt_div_iff₀ (by positivity)).2 hB
  · rw [htune]
    have hid : H L θ / h^2 - 2*L^2/h^3 = (H L θ*h - 2*L^2)/h^3 := by
      field_simp [hh.ne'] <;> ring
    rw [hid]
    apply (lt_div_iff₀ (by positivity)).2
    have hg : (|B|+1)*h^3 < h*d*L - h*C - 2 := by
      linarith only [(div_lt_iff₀ (mul_pos hh hd)).1 hD]
    have hsq : 1 ≤ L^2 := by nlinarith only [h1, sq_nonneg (L-1)]
    calc
      B*h^3 ≤ (|B|+1)*h^3 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (by positivity)
      _ ≤ (|B|+1)*h^3 * L^2 :=
        le_mul_of_one_le_right (by positivity) hsq
      _ < (h*d*L - h*C - 2)*L^2 := mul_lt_mul_of_pos_right hg hL2
      _ ≤ H L θ*h - 2*L^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right (hH L h1.le θ hθ) hh.le]
```
