```lean
namespace CircleDistortion

private theorem rolle_prefix {f g : ℝ → ℝ} {a R : ℝ} (ha : 0 < a) (haR : a ≤ R)
    (hf : ∀ s ∈ Icc 0 R, HasDerivAt f (g s) s) (hend : f a = f 0) :
    ∃ c ∈ Ioo 0 a, g c = 0 := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 a) := hf s ⟨hs.1, hs.2.trans haR⟩
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g ha
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s ⟨hs.1.le, hs.2.le⟩)
  exact ⟨c, hc, by simpa [hend] using he⟩

theorem pressure_defect_sample {p₁ p₂ p₃ p₄ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h₁ : ∀ s ∈ Icc 0 r, HasDerivAt p₁ (p₂ s) s)
    (h₂ : ∀ s ∈ Icc 0 r, HasDerivAt p₂ (p₃ s) s)
    (h₃ : ∀ s ∈ Icc 0 r, HasDerivAt p₃ (p₄ s) s)
    (hz₁ : p₁ 0 = 0) (hz₃ : p₃ 0 = 0) :
    ∃ c ∈ Ioo 0 r, p₁ r / r - p₂ 0 = r ^ 2 * p₄ c / 6 := by
  let K := (p₁ r / r - p₂ 0) / r ^ 2
  let f := fun s : ℝ => p₁ s - (p₂ 0 * s + K * s ^ 3)
  let g := fun s : ℝ => p₂ s - (p₂ 0 + (3 * K) * s ^ 2)
  let h := fun s : ℝ => p₃ s - (6 * K) * s
  let k := fun s : ℝ => p₄ s - 6 * K
  have df (s : ℝ) (hs : s ∈ Icc 0 r) : HasDerivAt f (g s) s := by
    convert (h₁ s hs).sub (((hasDerivAt_id s).const_mul (p₂ 0)).add
      (((hasDerivAt_id s).pow 3).const_mul K)) using 1 <;>
      first | rfl | (dsimp [f, g]; ring)
  have dg (s : ℝ) (hs : s ∈ Icc 0 r) : HasDerivAt g (h s) s := by
    convert (h₂ s hs).sub ((hasDerivAt_const s (p₂ 0)).add
      (((hasDerivAt_id s).pow 2).const_mul (3 * K))) using 1 <;>
      first | rfl | (dsimp [g, h]; ring)
  have dh (s : ℝ) (hs : s ∈ Icc 0 r) : HasDerivAt h (k s) s := by
    convert (h₃ s hs).sub ((hasDerivAt_id s).const_mul (6 * K)) using 1 <;>
      first | rfl | (dsimp [h, k]; ring)
  have ef : f r = f 0 := by
    simp [f, K, hz₁]
    <;> field_simp [hr.ne'] <;> ring
  obtain ⟨a, ha, ea⟩ := rolle_prefix hr le_rfl df ef
  obtain ⟨b, hb, eb⟩ := rolle_prefix ha.1 ha.2.le dg (by simpa [g] using ea : g a = g 0)
  obtain ⟨c, hc, ec⟩ := rolle_prefix hb.1 (hb.2.trans ha.2).le dh
    (by simpa [h, hz₃] using eb : h b = h 0)
  have eq : p₄ c = 6 * K := sub_eq_zero.mp ec
  refine ⟨c, ⟨hc.1, hc.2.trans (hb.2.trans ha.2)⟩, ?_⟩
  rw [eq]
  dsimp [K]
  field_simp [hr.ne'] <;> ring

theorem pressure_defect_bound {p₁ p₂ p₃ p₄ : ℝ → ℝ} {r M : ℝ} (hr : 0 < r)
    (h₁ : ∀ s ∈ Icc 0 r, HasDerivAt p₁ (p₂ s) s)
    (h₂ : ∀ s ∈ Icc 0 r, HasDerivAt p₂ (p₃ s) s)
    (h₃ : ∀ s ∈ Icc 0 r, HasDerivAt p₃ (p₄ s) s)
    (hz₁ : p₁ 0 = 0) (hz₃ : p₃ 0 = 0)
    (hM : ∀ s ∈ Ioo 0 r, |p₄ s| ≤ M) :
    |p₁ r / r - p₂ 0| ≤ r ^ 2 * M / 6 := by
  obtain ⟨c, hc, he⟩ := pressure_defect_sample hr h₁ h₂ h₃ hz₁ hz₃
  rw [he, abs_div, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM c hc) (sq_nonneg r))
    (by norm_num)

end CircleDistortion
```
