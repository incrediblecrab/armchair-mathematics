```lean
namespace CircleDistortion

theorem radius_velocity {L σ W : ℝ → ℝ} {d t l u : ℝ}
    (hL : L t ≠ 0) (hl : HasDerivAt L l t)
    (hs : HasDerivAt σ (1 / L t ^ 2) t)
    (hw : HasDerivAt W u (σ t)) :
    HasDerivAt (fun s => d * (L s * W (σ s)))
      (d * (l * W (σ t) + u / L t)) t := by
  convert (hl.mul (hw.comp t hs)).const_mul d using 1 <;>
    first | rfl | (dsimp <;> field_simp [hL] <;> ring)

theorem radius_acceleration {L l σ W U : ℝ → ℝ} {d t k A : ℝ}
    (hL : L t ≠ 0) (hl : HasDerivAt L (l t) t)
    (hk : HasDerivAt l k t) (hs : HasDerivAt σ (1 / L t ^ 2) t)
    (hw : HasDerivAt W (U (σ t)) (σ t)) (hu : HasDerivAt U A (σ t)) :
    HasDerivAt (fun s => d * (l s * W (σ s) + U (σ s) / L s))
      (d * (k * W (σ t) + A / L t ^ 3)) t := by
  convert ((hk.mul (hw.comp t hs)).add ((hu.comp t hs).div hl hL)).const_mul d
    using 1 <;> first | rfl | (dsimp <;> field_simp [hL] <;> ring)

theorem relative_equation {L l σ W U : ℝ → ℝ} {d t c H Pr A : ℝ}
    (hd : d ≠ 0) (hL : L t ≠ 0) (hW : W (σ t) ≠ 0)
    (hl : HasDerivAt L (l t) t)
    (hk : HasDerivAt l (c ^ 2 / L t ^ 3 - H * L t) t)
    (hs : HasDerivAt σ (1 / L t ^ 2) t)
    (hw : HasDerivAt W (U (σ t)) (σ t)) (hu : HasDerivAt U A (σ t))
    (hr : HasDerivAt (fun s => d * (l s * W (σ s) + U (σ s) / L s))
      ((c * d ^ 2) ^ 2 / (d * L t * W (σ t)) ^ 3 - Pr) t) :
    A + c ^ 2 * (W (σ t) - 1 / W (σ t) ^ 3) =
      -(L t ^ 4) * W (σ t) * (Pr / (d * L t * W (σ t)) - H) := by
  have he := (radius_acceleration (d := d) hL hl hk hs hw hu).unique hr
  linear_combination (norm := (field_simp [hd, hL, hW] <;> ring)) (L t ^ 3 / d) * he

theorem scaled_relative_equation {d L w b a c q : ℝ}
    (hd : d ≠ 0) (hw : w ≠ 0) (hb : w - 1 = d ^ 2 * b)
    (he : d ^ 2 * a + c ^ 2 * (w - 1 / w ^ 3) =
      -(L ^ 4) * w * ((d * L * w) ^ 2 * q)) :
    a + c ^ 2 * ((w + 1) * (w ^ 2 + 1) / w ^ 3) * b =
      -(L ^ 6) * w ^ 3 * q := by
  have hf : w - 1 / w ^ 3 = d ^ 2 * b * ((w + 1) * (w ^ 2 + 1) / w ^ 3) := by
    rw [← hb]
    field_simp [hw] <;> ring
  rw [hf] at he
  linear_combination (norm := (field_simp [hd, hw] <;> ring)) (1 / d ^ 2) * he

end CircleDistortion
```
