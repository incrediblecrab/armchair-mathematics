```lean
namespace FourGeneratorBall

def coord (x y z : ℝ) : Fin 4 → ℝ :=
  ![(x+y+z)/4, (x-y-z)/4, (-x+y-z)/4, (-x-y+z)/4]

theorem shift_test (g w : Fin 4 → ℝ) :
    (∃ t : ℝ, ∀ i, g i + t ∈ Icc (-w i) (w i)) ↔
      ∀ i j, g i - g j ≤ w i + w j := by
  constructor
  · rintro ⟨t, ht⟩ i j
    linarith only [(ht i).2, (ht j).1]
  · intro h
    let b (i : Fin 4) := w i - g i
    let t := min (min (b 0) (b 1)) (min (b 2) (b 3))
    have ht (i : Fin 4) : t ≤ b i := by
      fin_cases i
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    have low (i j : Fin 4) : -w i - g i ≤ b j := by
      dsimp only [b]
      linarith only [h j i]
    refine ⟨t, fun i => ⟨?_, ?_⟩⟩
    · have hb : -w i - g i ≤ t :=
        le_min (le_min (low i 0) (low i 1)) (le_min (low i 2) (low i 3))
      linarith only [hb]
    · have hb := ht i
      dsimp only [b] at hb
      linarith only [hb]

theorem weighted_lift (w : Fin 4 → ℝ) (x y z : ℝ) :
    (∃ a : Fin 4 → ℝ, (∀ i, a i ∈ Icc (-w i) (w i)) ∧
      a 0+a 1-a 2-a 3 = x ∧ a 0-a 1+a 2-a 3 = y ∧ a 0-a 1-a 2+a 3 = z) ↔
    ∀ i j, coord x y z i - coord x y z j ≤ w i + w j := by
  constructor
  · rintro ⟨a, ha, hx, hy, hz⟩
    apply (shift_test (coord x y z) w).mp
    let t := (a 0+a 1+a 2+a 3)/4
    refine ⟨t, fun i => ?_⟩
    have he : coord x y z i + t = a i := by
      rw [← hx, ← hy, ← hz]
      fin_cases i <;> simp [coord, t] <;> ring
    rw [he]
    exact ha i
  · intro h
    obtain ⟨t, ht⟩ := (shift_test (coord x y z) w).mpr h
    refine ⟨fun i => coord x y z i + t, ht, ?_, ?_, ?_⟩ <;> simp [coord] <;> ring

theorem ball_lifts_pointwise (x y z : ℝ) (hr : x^2+y^2+z^2 ≤ 8) :
    ∃ a : Fin 4 → ℝ, (∀ i, a i ∈ Icc (-1 : ℝ) 1) ∧
      a 0+a 1-a 2-a 3 = x ∧ a 0-a 1+a 2-a 3 = y ∧ a 0-a 1-a 2+a 3 = z := by
  apply (weighted_lift (fun _ => 1) x y z).mpr
  have pair (u v : ℝ) (h : u^2+v^2 ≤ 8) : |u|+|v| ≤ 4 := by
    have hh : (|u|+|v|)^2 ≤ (4:ℝ)^2 := by
      nlinarith only [sq_abs u, sq_abs v, sq_nonneg (|u|-|v|), h]
    simpa [abs_of_nonneg (add_nonneg (abs_nonneg u) (abs_nonneg v))] using sq_le_sq.mp hh
  have hxy := pair x y (by linarith [sq_nonneg z])
  have hxz := pair x z (by linarith [sq_nonneg y])
  have hyz := pair y z (by linarith [sq_nonneg x])
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [coord] <;>
    linarith only [hxy,hxz,hyz,le_abs_self x,le_abs_self y,le_abs_self z,
      neg_le_abs x,neg_le_abs y,neg_le_abs z]

theorem sorted_shadow_comparison (x y z : ℝ) (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 ≤ z) :
    let brightness := 8*(|x+y|+|x-y|+|x+z|+|x-z|+|y+z|+|y-z|)
    Real.pi/(2*Real.sqrt 5)*brightness ≤ 8*Real.pi*Real.sqrt (x^2+y^2+z^2) := by
  dsimp only
  rw [abs_of_nonneg (by linarith : 0 ≤ x+y), abs_of_nonneg (by linarith : 0 ≤ x-y),
    abs_of_nonneg (by linarith : 0 ≤ x+z), abs_of_nonneg (by linarith : 0 ≤ x-z),
    abs_of_nonneg (by linarith : 0 ≤ y+z), abs_of_nonneg (by linarith : 0 ≤ y-z)]
  have hs : (2*x+y)^2 ≤ 5*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-2*y), sq_nonneg z]
  have h := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)] at h
  have hd : 0 < Real.sqrt 5 := by positivity
  calc
    _ = (8*Real.pi) * ((2*x+y)/Real.sqrt 5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr (by linarith only [h]))
      (by positivity)

end FourGeneratorBall

theorem cylinder_measure_certificate {K : Set Space} {m : ℕ} {c : Fin m → Cylinder}
    (hcover : Covers K c) (μ : Measure Space)
    (hcap : ∀ i, μ.map (projection (c i).axis) (c i).base ≤
      Measure.euclideanHausdorffMeasure 2 (c i).base) :
    (μ K).toReal ≤ totalArea c := by
  classical
  let S (i : Fin m) := projection (c i).axis ⁻¹' (c i).base
  have hsub : K ⊆ ⋃ i, S i := by
    intro z hz
    obtain ⟨i, b, hb, r, rfl⟩ := hcover z hz
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hu : inner ℝ (c i).axis (c i).axis = 1 := by
      rw [real_inner_self_eq_norm_sq, (c i).unit_axis]
      norm_num
    change projection (c i).axis (b + r • (c i).axis) ∈ (c i).base
    simpa [projection, inner_add_right, inner_smul_right, (c i).perpendicular b hb, hu]
      using hb
  have hi (i : Fin m) : μ (S i) ≤ Measure.euclideanHausdorffMeasure 2 (c i).base := by
    have hm : Measurable (projection (c i).axis) := by unfold projection; fun_prop
    simpa only [Measure.map_apply hm (c i).measurable, S] using hcap i
  have h : μ K ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base :=
    (measure_mono hsub).trans ((measure_iUnion_fintype_le μ S).trans
      (Finset.sum_le_sum fun i _ => hi i))
  have hf (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) :
      Measure.euclideanHausdorffMeasure 2 (c i).base ≠ ⊤ := (c i).finite_area
  have hfin : (∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base) ≠ ⊤ := by
    first | exact ENNReal.sum_ne_top.mpr hf | exact ENNReal.sum_ne_top hf
          | simp [(c _).finite_area]
  simpa only [ENNReal.toReal_sum hf, totalArea, area] using ENNReal.toReal_mono hfin h
```
