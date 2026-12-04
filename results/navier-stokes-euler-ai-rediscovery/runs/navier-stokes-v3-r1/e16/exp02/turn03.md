```lean
open Set in
theorem pressure_packet_ratio_mean {h : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn h (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ h s)
    (hp : ∀ s ∈ Icc 0 T, 0 < h s) :
    ∃ s ∈ Ioo 0 T,
      deriv h s / (h s)^2 = ((h 0)⁻¹ - (h T)⁻¹) / T ∧
      deriv h s / (h s)^2 < (h 0)⁻¹ / T := by
  let F : ℝ → ℝ := fun s => -(h s)⁻¹
  have hFc : ContinuousOn F (Icc 0 T) :=
    (hc.inv₀ fun s hs => (hp s hs).ne').neg
  have hFd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt F (deriv h s / (h s)^2) s := by
    have hn := (hp s ⟨hs.1.le, hs.2.le⟩).ne'
    convert (((hd s hs).hasDerivAt.inv hn).neg) using 1 <;>
      first | rfl | ring
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope F hT hFc
    (fun s hs => (hFd s hs).differentiableAt.differentiableWithinAt)
  rw [(hFd s hs).deriv] at he
  have he' : deriv h s / (h s)^2 = ((h 0)⁻¹ - (h T)⁻¹) / T := by
    simpa [F, sub_eq_add_neg, add_comm] using he
  refine ⟨s, hs, he', ?_⟩
  rw [he']
  exact div_lt_div_of_pos_right
    (sub_lt_self _ (inv_pos.mpr (hp T ⟨hT.le, le_rfl⟩))) hT
```
