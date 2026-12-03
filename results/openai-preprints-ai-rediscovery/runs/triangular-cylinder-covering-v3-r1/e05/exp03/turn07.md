```lean
abbrev CutPlane := Fin 2 → ℝ

noncomputable def cutMatrix (a b c d : ℝ) : CutPlane →ₗ[ℝ] CutPlane :=
  Matrix.toLin' !![a, b; c, d]

theorem cutMatrix_det (a b c d : ℝ) :
    LinearMap.det (cutMatrix a b c d) = a*d-b*c := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  change LinearMap.det (Matrix.toLin' M) = _
  calc
    _ = M.det := by simp
    _ = _ := by simp [M, Matrix.det_fin_two]

theorem cutMatrix_apply (a b c d : ℝ) (w : CutPlane) :
    cutMatrix a b c d w = ![a*w 0+b*w 1, c*w 0+d*w 1] := by
  ext i
  fin_cases i <;> simp [cutMatrix, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]

noncomputable def cutSheet (k h : ℝ) : Set CutPlane :=
  {w | |w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0}

theorem cutSheet_volume {k h : ℝ} (hk : 0 ≤ k) (hh : |h| ≤ 2) :
    volume (cutSheet k h) = ENNReal.ofReal (2*k^2) := by
  let D : Set CutPlane := {w | |w 1| ≤ k+w 0 ∧ |w 1| ≤ k-w 0}
  let H : Set CutPlane := {w | 0 ≤ w 0}
  let G := cutMatrix 1 0 (-h) 1
  have G₀ (w : CutPlane) : G w 0 = w 0 := by simp [G, cutMatrix_apply]
  have G₁ (w : CutPlane) : G w 1 = w 1 - h*w 0 := by
    simp [G,cutMatrix_apply]; ring
  have hdet : LinearMap.det G = 1 := by simp [G,cutMatrix_det]
  have hpos (x z : ℝ) (hz : 0 ≤ z) (hu : |h*z-x| ≤ k-z) : |x| ≤ k+z := by
    have Hx : |x| ≤ |h*z| + |h*z-x| := by
      calc
        |x| = |h*z-(h*z-x)| := by rw [sub_sub_cancel]
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_nonneg hz] at Hx
    linarith only [Hx,hu,mul_le_mul_of_nonneg_right hh hz]
  have hneg (x z : ℝ) (hz : z ≤ 0) (hu : |x| ≤ k+z) : |h*z-x| ≤ k-z := by
    have Hx := abs_sub (h*z) x
    rw [abs_mul,abs_of_nonpos hz] at Hx
    linarith only [Hx,hu,mul_le_mul_of_nonneg_right hh (neg_nonneg.mpr hz)]
  have he₁ : cutSheet k h ∩ H = G ⁻¹' (D ∩ H) := by
    ext w
    change ((|w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0) ∧ 0 ≤ w 0) ↔
      ((|G w 1| ≤ k+G w 0 ∧ |G w 1| ≤ k-G w 0) ∧ 0 ≤ G w 0)
    rw [G₀,G₁,abs_sub_comm (w 1) (h*w 0)]
    constructor
    · rintro ⟨⟨_,hu⟩,hz⟩
      exact ⟨⟨by linarith,hu⟩,hz⟩
    · rintro ⟨⟨_,hu⟩,hz⟩
      exact ⟨⟨hpos _ _ hz hu,hu⟩,hz⟩
  have he₂ : cutSheet k h \ H = D \ H := by
    ext w
    change ((|w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0) ∧ ¬0 ≤ w 0) ↔
      ((|w 1| ≤ k+w 0 ∧ |w 1| ≤ k-w 0) ∧ ¬0 ≤ w 0)
    constructor
    · rintro ⟨⟨hu,_⟩,hz⟩
      exact ⟨⟨hu, by linarith⟩,hz⟩
    · rintro ⟨⟨hu,_⟩,hz⟩
      exact ⟨⟨hu,hneg _ _ (le_of_not_ge hz) hu⟩,hz⟩
  have hmH : MeasurableSet H := (isClosed_le continuous_const (continuous_apply 0)).measurableSet
  have he : volume (cutSheet k h) = volume D := by
    rw [← measure_inter_add_diff (cutSheet k h) hmH, he₁, he₂,
      Measure.addHaar_preimage_linearMap volume (show LinearMap.det G ≠ 0 by rw [hdet]; norm_num),
      hdet]
    simpa using (measure_inter_add_diff (μ := volume) D hmH)
  let M := cutMatrix 1 1 1 (-1)
  let Q : Set CutPlane := univ.pi (fun _ => Icc (-k) k)
  have heD : D = M ⁻¹' Q := by
    ext w
    change (|w 1| ≤ k+w 0 ∧ |w 1| ≤ k-w 0) ↔
      ∀ i ∈ (univ : Set (Fin 2)), M w i ∈ Icc (-k) k
    simp only [abs_le]
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ i _
      fin_cases i <;> simp [M, cutMatrix_apply, Set.mem_Icc] <;> constructor <;> linarith
    · intro hw
      have ha := hw 0 (mem_univ _)
      have hb := hw 1 (mem_univ _)
      simp [M,cutMatrix_apply,Set.mem_Icc] at ha hb
      obtain ⟨a,b⟩ := ha
      obtain ⟨c,d⟩ := hb
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hM : LinearMap.det M = -2 := by norm_num [M,cutMatrix_det]
  have hQ : volume Q = ENNReal.ofReal (2*k) * ENNReal.ofReal (2*k) := by
    rw [volume_pi, Measure.pi_pi]
    simp [Fin.prod_univ_succ,Real.volume_Icc,two_mul]
  rw [he, heD, Measure.addHaar_preimage_linearMap volume
    (show LinearMap.det M ≠ 0 by rw [hM]; norm_num), hM, hQ,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring
```
