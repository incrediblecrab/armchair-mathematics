```lean
open scoped ENNReal Matrix

abbrev NeedlePlane := Fin 2 → ℝ

private theorem needle_triangle_mass :
    let T : Set NeedlePlane := {z | 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 ≤ 1}
    (1 : ℝ≥0∞) ≤ volume T + volume T := by
  intro T
  let Q : Set NeedlePlane := Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1)
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
  have hdet : LinearMap.det A.toLin' = -1 := by
    norm_num [LinearMap.det_toLin', Matrix.det_fin_two, A]
  have hswap (z : NeedlePlane) : A.toLin' z = ![z 1, z 0] := by
    ext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A]
  have hQ : volume Q = 1 := by
    dsimp only [Q]
    rw [volume_pi, Measure.pi_pi]
    norm_num [Real.volume_Icc]
  have hsub : Q ⊆ T ∪ A.toLin' ⁻¹' T := by
    intro z hz
    have h₀ : z 0 ∈ Set.Icc (0:ℝ) 1 := hz 0 (Set.mem_univ _)
    have h₁ : z 1 ∈ Set.Icc (0:ℝ) 1 := hz 1 (Set.mem_univ _)
    rcases le_total (z 1) (z 0) with h | h
    · exact Or.inl ⟨h₁.1, h, h₀.2⟩
    · right
      change A.toLin' z ∈ T
      rw [hswap]
      exact ⟨h₀.1, h, h₁.2⟩
  have he := Measure.addHaar_preimage_linearMap (volume : Measure NeedlePlane)
    (f := A.toLin') (by rw [hdet]; norm_num) T
  rw [hdet] at he
  norm_num at he
  calc
    (1:ℝ≥0∞) = volume Q := hQ.symm
    _ ≤ volume (T ∪ A.toLin' ⁻¹' T) := measure_mono hsub
    _ ≤ volume T + volume (A.toLin' ⁻¹' T) := measure_union_le _ _
    _ = _ := by rw [he]

private theorem needle_affine_chart_charge {m : ℕ} (T : Set NeedlePlane)
    (L : Fin m → NeedlePlane →ₗ[ℝ] NeedlePlane) (d : Fin m → NeedlePlane)
    (B : Fin m → Set NeedlePlane) (hdet : ∀ i, LinearMap.det (L i) ≠ 0)
    (hcov : ∀ z ∈ T, ∃ i, L i z + d i ∈ B i) :
    volume T ≤ ∑ i, ENNReal.ofReal |(LinearMap.det (L i))⁻¹| * volume (B i) := by
  let S (i : Fin m) : Set NeedlePlane := (fun z => z + d i) ⁻¹' B i
  have he (i : Fin m) : volume (S i) = volume (B i) := by
    dsimp only [S]
    first
    | exact measure_preimage_add_right _ _ _
    | exact measure_preimage_add_right _ _
    | exact?
  calc
    volume T ≤ volume (⋃ i, (L i) ⁻¹' S i) :=
      measure_mono (fun z hz => Set.mem_iUnion.mpr (hcov z hz))
    _ ≤ ∑ i, volume ((L i) ⁻¹' S i) := by
      simpa only [tsum_fintype] using (measure_iUnion_le (μ := volume) (fun i => (L i) ⁻¹' S i))
    _ = _ := Finset.sum_congr rfl fun i _ => by
      rw [Measure.addHaar_preimage_linearMap _ (hdet i), he i]

theorem needle_moving_footprint_x_test {m : ℕ} (v : Fin m → NeedlePlane)
    (B : Fin m → Set NeedlePlane) (hn : ∀ i, v i 0 ≠ 0)
    (hc : ∀ s : ℝ, |s| ≤ 1/2 → ∀ x y : ℝ, |x| ≤ 1/4+s/2 → |y| ≤ 1/4-s/2 →
      ∃ i, ![x-s*v i 0, y-s*v i 1] ∈ B i) :
    (1 : ℝ≥0∞) ≤ 2 * ∑ i, ENNReal.ofReal |(v i 0)⁻¹| * volume (B i) := by
  let T : Set NeedlePlane := {z | 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 ≤ 1}
  let A (i : Fin m) : Matrix (Fin 2) (Fin 2) ℝ := !![v i 0,0; v i 1-1/2,1]
  let d (i : Fin m) : NeedlePlane := ![-(v i 0)/2, -(v i 1)/2]
  have hdet (i : Fin m) : LinearMap.det (A i).toLin' = v i 0 := by
    simp [LinearMap.det_toLin', Matrix.det_fin_two, A]
  have H := needle_affine_chart_charge T (fun i => (A i).toLin') d B
    (fun i => (hdet i) ▸ hn i) (by
      intro z hz
      rcases hz with ⟨h₁,h₂,h₃⟩
      obtain ⟨i,hi⟩ := hc (1/2-z 0) (abs_le.mpr ⟨by linarith, by linarith⟩)
        0 (z 1-z 0/2) (by rw [abs_zero]; linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
      refine ⟨i, ?_⟩
      have he : (A i).toLin' z + d i =
          ![0-(1/2-z 0)*v i 0, z 1-z 0/2-(1/2-z 0)*v i 1] := by
        ext j
        fin_cases j <;> simp [A, d, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> ring
      rwa [he])
  simp_rw [hdet] at H
  rw [two_mul]
  exact needle_triangle_mass.trans (add_le_add H H)

#check measure_preimage_add_right
#check measure_preimage_add
```
