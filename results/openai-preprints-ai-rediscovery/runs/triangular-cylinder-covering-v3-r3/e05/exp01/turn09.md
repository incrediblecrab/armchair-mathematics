```lean
noncomputable def sheetMap (a b c d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ((a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
   (c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ))

lemma sheetMap_det (a b c d : ℝ) :
    LinearMap.det (sheetMap a b c d) = a*d-b*c := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, sheetMap,
    LinearEquiv.finTwoArrow]

lemma sheet_preimage (a b c d p q : ℝ) (S : Set (ℝ × ℝ)) (hd : a*d-b*c ≠ 0) :
    volume ((fun z : ℝ × ℝ => (a*z.1+b*z.2+p,c*z.1+d*z.2+q)) ⁻¹' S) =
      ENNReal.ofReal |(a*d-b*c)⁻¹| * volume S := by
  change volume ((sheetMap a b c d) ⁻¹' ((fun h => h+(p,q)) ⁻¹' S)) = _
  rw [Measure.addHaar_preimage_linearMap volume (by rwa [sheetMap_det]),
    sheetMap_det, measure_preimage_add_right]

lemma sheet_three_maps_bound {D A B E : Set (ℝ × ℝ)} {e f k l : ℝ}
    (he : |e| = 1) (hf : |f| = 1) (hj : f+e*k-l ≠ 0)
    (hcover : ∀ z ∈ D,
      let s := e*f*z.1-e*f/2*z.2-e*f/2
      let w := f*z.1+f/2*z.2-f/2
      (z.2,s) ∈ A ∨ (z.2,w) ∈ B ∨ (s-k*z.2,w-l*z.2) ∈ E) :
    volume D ≤ volume A + volume B + ENNReal.ofReal |(f+e*k-l)⁻¹| * volume E := by
  let S := (fun z : ℝ × ℝ => (0*z.1+1*z.2+0, e*f*z.1+(-e*f/2)*z.2+(-e*f/2))) ⁻¹' A
  let W := (fun z : ℝ × ℝ => (0*z.1+1*z.2+0, f*z.1+(f/2)*z.2+(-f/2))) ⁻¹' B
  let T := (fun z : ℝ × ℝ =>
    (e*f*z.1+(-e*f/2-k)*z.2+(-e*f/2), f*z.1+(f/2-l)*z.2+(-f/2))) ⁻¹' E
  have H : D ⊆ S ∪ W ∪ T := by
    intro z hz
    obtain h | h | h := hcover z hz
    · left; left; simpa [S,sub_eq_add_neg] using h
    · left; right; simpa [W,sub_eq_add_neg] using h
    · right
      change (_,_) ∈ E
      convert h using 2 <;> ring
  have h₁ : e ≠ 0 := by intro h; simp [h] at he
  have h₂ : f ≠ 0 := by intro h; simp [h] at hf
  have H₁ : volume S = volume A := by
    dsimp only [S]
    rw [sheet_preimage (hd := by simpa using mul_ne_zero h₁ h₂)]
    simp [abs_inv,abs_mul,he,hf]
  have H₂ : volume W = volume B := by
    dsimp only [W]
    rw [sheet_preimage (hd := by simpa using h₂)]
    simp [abs_inv,hf]
  have he2 : e^2 = 1 := by rw [← sq_abs,he]; norm_num
  have hdet : e*f*(f/2-l)-(-e*f/2-k)*f = e*f*(f+e*k-l) := by
    linear_combination -f*k*(he2)
  have H₃ : volume T = ENNReal.ofReal |(f+e*k-l)⁻¹| * volume E := by
    dsimp only [T]
    rw [sheet_preimage (hd := by rw [hdet]; exact mul_ne_zero (mul_ne_zero h₁ h₂) hj), hdet]
    simp [abs_inv,abs_mul,he,hf]
  calc
    volume D ≤ volume ((S ∪ W) ∪ T) := measure_mono H
    _ ≤ volume (S ∪ W) + volume T := measure_union_le _ _
    _ ≤ (volume S + volume W) + volume T := add_le_add_left (measure_union_le _ _) _
    _ = _ := by rw [H₁,H₂,H₃]
```
