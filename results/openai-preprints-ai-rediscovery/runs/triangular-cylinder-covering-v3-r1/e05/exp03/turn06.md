```lean
abbrev CutPlane := Fin 2 → ℝ

noncomputable def cutMatrix (a b c d : ℝ) : CutPlane →ₗ[ℝ] CutPlane :=
  Matrix.toLin' !![a, b; c, d]

theorem cutMatrix_det (a b c d : ℝ) :
    LinearMap.det (cutMatrix a b c d) = a*d-b*c := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  change LinearMap.det (Matrix.toLin' M) = _
  calc
    _ = M.det := by first | solve | simp | exact?
    _ = _ := by simp [M, Matrix.det_fin_two]

theorem cutMatrix_apply (a b c d : ℝ) (w : CutPlane) :
    cutMatrix a b c d w = ![a*w 0+b*w 1, c*w 0+d*w 1] := by
  ext i
  fin_cases i <;> simp [cutMatrix, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]

-- In coordinates (z,x) the test sheet is y=h*z-x. X,Y are arbitrary
-- completing edge bases (z,x) and (z,y); the T_i are horizontal traces.
noncomputable def cutSheet (k h : ℝ) : Set CutPlane :=
  {w | |w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0}

theorem cutSheet_budget {k h : ℝ} {m : ℕ} (p q : Fin m → ℝ)
    (X Y : Set CutPlane) (T : Fin m → Set CutPlane)
    (hn : ∀ i, p i + q i - h ≠ 0)
    (hc : ∀ z x y : ℝ, |x| ≤ k+z → |y| ≤ k-z →
      ![z,x] ∈ X ∨ ![z,y] ∈ Y ∨ ∃ i, ![x-p i*z,y-q i*z] ∈ T i) :
    volume (cutSheet k h) ≤ volume X + volume Y +
      ∑ i, ENNReal.ofReal |(p i + q i - h)⁻¹| * volume (T i) := by
  let G := cutMatrix 1 0 h (-1)
  let L (i : Fin m) := cutMatrix (-(p i)) 1 (h-q i) (-1)
  have hg : LinearMap.det G = -1 := by simp [G, cutMatrix_det]
  have hl (i : Fin m) : LinearMap.det (L i) = p i + q i - h := by
    simp only [L, cutMatrix_det]
    ring
  have hs : cutSheet k h ⊆ (X ∪ G ⁻¹' Y) ∪ ⋃ i, L i ⁻¹' T i := by
    intro w hw
    obtain ⟨hx,hy⟩ := hw
    rcases hc (w 0) (w 1) (h*w 0-w 1) hx hy with H | H | ⟨i,H⟩
    · left; left
      have he : ![w 0,w 1] = w := by ext j; fin_cases j <;> rfl
      rwa [he] at H
    · left; right
      change G w ∈ Y
      simpa [G,cutMatrix_apply,sub_eq_add_neg] using H
    · right
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change L i w ∈ T i
      rw [show L i w = ![w 1-p i*w 0,h*w 0-w 1-q i*w 0] by
        rw [show L i = cutMatrix (-(p i)) 1 (h-q i) (-1) from rfl, cutMatrix_apply]
        congr 1 <;> first | ring | (congr 1 <;> ring)]
      exact H
  have hG : volume (G ⁻¹' Y) = volume Y := by
    rw [Measure.addHaar_preimage_linearMap volume (hg ▸ (by norm_num : (-1:ℝ) ≠ 0)), hg]
    simp
  have hL (i : Fin m) : volume (L i ⁻¹' T i) =
      ENNReal.ofReal |(p i + q i - h)⁻¹| * volume (T i) := by
    rw [Measure.addHaar_preimage_linearMap volume ((hl i) ▸ hn i), hl]
  calc
    _ ≤ _ := measure_mono hs
    _ ≤ volume (X ∪ G ⁻¹' Y) + volume (⋃ i, L i ⁻¹' T i) := measure_union_le _ _
    _ ≤ (volume X + volume (G ⁻¹' Y)) + ∑ i, volume (L i ⁻¹' T i) := by
      exact add_le_add (measure_union_le _ _)
        (by simpa only [tsum_fintype] using
          (measure_iUnion_le (μ := volume) (fun i => L i ⁻¹' T i)))
    _ = _ := by simp only [hG,hL]

#check MeasureTheory.measure_inter_add_diff
#check MeasureTheory.measure_union
#check MeasureTheory.Measure.addHaar_image_linearMap
#check MeasureTheory.Measure.pi_pi
#check ENNReal.ofReal_add
```
