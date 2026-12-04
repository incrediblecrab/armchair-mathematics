```lean
private theorem fibre_null_cross {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hp : ∀ v, 0 ≤ B v v)
    (u v : E) (hu : B u u = 0) : B u v + B v u = 0 := by
  by_contra hn
  let t := -(B v v + 1) / (B u v + B v u)
  have ht : t * (B u v + B v u) = -(B v v + 1) := div_mul_cancel₀ _ hn
  have hh := hp (t • u + v)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hu, mul_zero, zero_add] at hh
  nlinarith only [hh, ht]

theorem fibre_trace_saturation {E J : Type*} [AddCommGroup E] [Module ℝ E] [Fintype J]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hp : ∀ v, 0 ≤ B v v)
    (F : J → E) (c : J → ℝ) (y : E)
    (hy : ∑ i, c i • F i = y) (hc : ∑ i, c i ^ 2 = 1)
    (htr : ∑ i, B (F i) (F i) = B y y) (z : J → ℝ) :
    B (∑ i, z i • F i) (∑ i, z i • F i) = B y y * (∑ i, z i * c i)^2 := by
  classical
  have hL (v : E) (d : J → ℝ) :
      B (∑ i, d i • F i) v = ∑ i, d i * B (F i) v := by
    simp [map_sum, LinearMap.sum_apply]
  have hR (v : E) (d : J → ℝ) :
      B v (∑ i, d i • F i) = ∑ i, d i * B v (F i) := by
    simp [map_sum]
  let R (i : J) := F i - c i • y
  have hterm (i : J) : B (R i) (R i) =
      B (F i) (F i) - c i * B (F i) y - c i * B y (F i) + c i^2 * B y y := by
    simp only [R, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hzero : ∑ i, B (R i) (R i) = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← hL y c, ← hR y c, hy, htr, ← Finset.sum_mul, hc]
    ring
  have hnull (i : J) : B (R i) (R i) = 0 := by
    have hle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hp (R j))
      (Finset.mem_univ i)
    exact le_antisymm (hzero ▸ hle) (hp _)
  have hcross (i : J) (v : E) :
      B (F i) v + B v (F i) = c i * (B y v + B v y) := by
    have hh := fibre_null_cross B hp (R i) v (hnull i)
    simp only [R, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul] at hh
    linear_combination hh
  let a := ∑ i, z i • F i
  have hmix (v : E) :
      B a v + B v a = (∑ i, z i * c i) * (B y v + B v y) := by
    dsimp only [a]
    rw [hL, hR, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add, hcross i v, mul_assoc]
  change B a a = _
  linear_combination (hmix a + (∑ i, z i * c i) * hmix y) / 2
```
