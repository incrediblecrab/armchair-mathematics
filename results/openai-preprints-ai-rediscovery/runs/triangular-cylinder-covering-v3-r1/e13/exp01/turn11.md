```lean
-- Move to a smaller face of a brightness sign cone without losing a price
-- inequality. This works for either denominator: Euclidean norm or body brightness.
theorem mesh_price_face_step {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] (f : ι → E →ₗ[ℝ] ℝ) (g : E → ℝ)
    (gadd : ∀ a b, g (a+b) ≤ g a + g b)
    (ghom : ∀ (k : ℝ) (a : E), 0 ≤ k → g (k • a) = k * g a)
    (sep : ∀ a, (∀ i, f i a = 0) → a = 0)
    (p : ℝ) (x y : E) (hx : x ≠ 0)
    (hprice : p * (∑ i, |f i x|) ≤ g x)
    (hker : ∀ i, f i x = 0 → f i y = 0)
    (hind : ∀ t : ℝ, y ≠ t • x) :
    ∃ z : E, z ≠ 0 ∧ p * (∑ i, |f i z|) ≤ g z ∧
      (∀ i, f i x = 0 → f i z = 0) ∧ ∃ i, f i x ≠ 0 ∧ f i z = 0 := by
  classical
  let s := Finset.univ.filter (fun i => f i x ≠ 0)
  have mem (i : ι) : i ∈ s ↔ f i x ≠ 0 := by simp [s]
  have hs : s.Nonempty := by
    by_contra hempty
    apply hx
    apply sep
    intro i
    by_contra hi
    exact hempty ⟨i, (mem i).2 hi⟩
  let r (i : ι) := f i y / f i x
  have hr (i : ι) : r i * f i x = f i y := by
    by_cases h : f i x = 0
    · simp [h, hker i h]
    · exact div_mul_cancel₀ _ h
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image s r hs
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image s r hs
  let a := y - r l • x
  let b := r u • x - y
  have ha (i : ι) : f i a = (r i - r l) * f i x := by
    dsimp only [a]
    rw [map_sub, map_smul, smul_eq_mul, sub_mul, hr]
  have hb (i : ι) : f i b = (r u - r i) * f i x := by
    dsimp only [b]
    rw [map_sub, map_smul, smul_eq_mul, sub_mul, hr]
  have hab : a + b = (r u - r l) • x := by
    dsimp only [a,b]
    module
  have H : (∑ i, |f i a|) + (∑ i, |f i b|) = (r u-r l) * ∑ i, |f i x| := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ha, hb, abs_mul, abs_mul]
    by_cases hi : f i x = 0
    · simp [hi]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmin i ((mem i).2 hi))),
          abs_of_nonneg (sub_nonneg.mpr (hmax i ((mem i).2 hi)))]
      ring
  have hk := sub_nonneg.mpr (hmin u hu)
  have hg := gadd a b
  rw [hab, ghom _ _ hk] at hg
  have hboth : p * (∑ i, |f i a|) + p * (∑ i, |f i b|) ≤ g a + g b := by
    rw [← mul_add, H, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hprice hk).trans hg
  by_cases h : p * (∑ i, |f i a|) ≤ g a
  · refine ⟨a, sub_ne_zero.mpr (hind _), h, ?_, l, (mem l).1 hl, ?_⟩
    · intro i hi
      rw [ha, hi, mul_zero]
    · rw [ha, sub_self, zero_mul]
  · refine ⟨b, sub_ne_zero.mpr (hind _).symm, by linarith only [h,hboth],
        ?_, u, (mem u).1 hu, ?_⟩
    · intro i hi
      rw [hb, hi, mul_zero]
    · rw [hb, sub_self, zero_mul]
```
