```lean
open scoped ENNReal Matrix

abbrev NeedlePlane := Fin 2 → ℝ

private def needleFlip (z : NeedlePlane) : NeedlePlane := ![z 1, z 0]

private theorem needle_flip_measure (S : Set NeedlePlane) :
    volume (needleFlip ⁻¹' S) = volume S := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
  have hdet : LinearMap.det A.toLin' = -1 := by
    norm_num [LinearMap.det_toLin', Matrix.det_fin_two, A]
  have he : (A.toLin' : NeedlePlane → NeedlePlane) = needleFlip := by
    funext z i
    fin_cases i <;> simp [needleFlip, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, A]
  have H := Measure.addHaar_preimage_linearMap (volume : Measure NeedlePlane)
    (f := A.toLin') (by rw [hdet]; norm_num) S
  rw [he, hdet] at H
  simpa using H

private theorem needle_triangle_mass :
    let T : Set NeedlePlane := {z | 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 ≤ 1}
    (1 : ℝ≥0∞) ≤ volume T + volume T := by
  intro T
  let Q : Set NeedlePlane := Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1)
  have hQ : volume Q = 1 := by
    dsimp only [Q]
    rw [volume_pi, Measure.pi_pi]
    norm_num [Real.volume_Icc]
  have hsub : Q ⊆ T ∪ needleFlip ⁻¹' T := by
    intro z hz
    have h₀ : z 0 ∈ Set.Icc (0:ℝ) 1 := hz 0 (Set.mem_univ _)
    have h₁ : z 1 ∈ Set.Icc (0:ℝ) 1 := hz 1 (Set.mem_univ _)
    rcases le_total (z 1) (z 0) with h | h
    · exact Or.inl ⟨h₁.1, h, h₀.2⟩
    · exact Or.inr ⟨h₀.1, h, h₁.2⟩
  calc
    (1:ℝ≥0∞) = volume Q := hQ.symm
    _ ≤ volume (T ∪ needleFlip ⁻¹' T) := measure_mono hsub
    _ ≤ volume T + volume (needleFlip ⁻¹' T) := measure_union_le _ _
    _ = _ := by rw [needle_flip_measure]

private theorem needle_affine_chart_charge {m : ℕ} (T : Set NeedlePlane)
    (L : Fin m → NeedlePlane →ₗ[ℝ] NeedlePlane) (d : Fin m → NeedlePlane)
    (B : Fin m → Set NeedlePlane) (hdet : ∀ i, LinearMap.det (L i) ≠ 0)
    (hcov : ∀ z ∈ T, ∃ i, L i z + d i ∈ B i) :
    volume T ≤ ∑ i, ENNReal.ofReal |(LinearMap.det (L i))⁻¹| * volume (B i) := by
  let S (i : Fin m) : Set NeedlePlane := (fun z => z + d i) ⁻¹' B i
  have he (i : Fin m) : volume (S i) = volume (B i) :=
    measure_preimage_add_right _ _ _
  calc
    volume T ≤ volume (⋃ i, (L i) ⁻¹' S i) :=
      measure_mono (fun z hz => Set.mem_iUnion.mpr (hcov z hz))
    _ ≤ ∑ i, volume ((L i) ⁻¹' S i) := by
      simpa only [tsum_fintype] using (measure_iUnion_le (μ := volume) (fun i => (L i) ⁻¹' S i))
    _ = _ := Finset.sum_congr rfl fun i _ => by
      rw [Measure.addHaar_preimage_linearMap _ (hdet i), he i]

private theorem needle_tilted_x {m : ℕ} (v : Fin m → NeedlePlane)
    (B : Fin m → Set NeedlePlane) (t : ℝ) (ht : |t| ≤ 1/2) (hn : ∀ i, v i 0 ≠ t)
    (hc : ∀ s : ℝ, |s| ≤ 1/2 → ∀ x y : ℝ, |x| ≤ 1/4+s/2 → |y| ≤ 1/4-s/2 →
      ∃ i, ![x-s*v i 0, y-s*v i 1] ∈ B i) :
    (1 : ℝ≥0∞) ≤ 2 * ∑ i, ENNReal.ofReal |(v i 0-t)⁻¹| * volume (B i) := by
  let T : Set NeedlePlane := {z | 0 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 ≤ 1}
  let A (i : Fin m) : Matrix (Fin 2) (Fin 2) ℝ := !![v i 0-t,0; v i 1-1/2,1]
  let d (i : Fin m) : NeedlePlane := ![t-(v i 0)/2, -(v i 1)/2]
  have hdet (i : Fin m) : LinearMap.det (A i).toLin' = v i 0-t := by
    simp [LinearMap.det_toLin', Matrix.det_fin_two, A]
  have H := needle_affine_chart_charge T (fun i => (A i).toLin') d B
    (fun i => (hdet i) ▸ sub_ne_zero.mpr (hn i)) (by
      intro z hz
      rcases hz with ⟨h₁,h₂,h₃⟩
      have hw : |(1-z 0)*t| ≤ 1/4+(1/2-z 0)/2 := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₃)]
        linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h₃)]
      obtain ⟨i,hi⟩ := hc (1/2-z 0) (abs_le.mpr ⟨by linarith, by linarith⟩)
        ((1-z 0)*t) (z 1-z 0/2) hw (abs_le.mpr ⟨by linarith, by linarith⟩)
      refine ⟨i, ?_⟩
      have he : (A i).toLin' z + d i =
          ![(1-z 0)*t-(1/2-z 0)*v i 0, z 1-z 0/2-(1/2-z 0)*v i 1] := by
        ext j
        fin_cases j <;> simp [A, d, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> ring
      rwa [he])
  simp_rw [hdet] at H
  rw [two_mul]
  exact needle_triangle_mass.trans (add_le_add H H)

theorem needle_tilted_sections {m : ℕ} (v : Fin m → NeedlePlane)
    (B : Fin m → Set NeedlePlane)
    (hc : ∀ s : ℝ, |s| ≤ 1/2 → ∀ x y : ℝ, |x| ≤ 1/4+s/2 → |y| ≤ 1/4-s/2 →
      ∃ i, ![x-s*v i 0, y-s*v i 1] ∈ B i)
    (j : Fin 2) (t : ℝ) (ht : |t| ≤ 1/2) (hn : ∀ i, v i j ≠ t) :
    (1 : ℝ≥0∞) ≤ 2 * ∑ i, ENNReal.ofReal |(v i j-t)⁻¹| * volume (B i) := by
  fin_cases j
  · exact needle_tilted_x v B t ht hn hc
  · let V (i : Fin m) : NeedlePlane := ![-v i 1,-v i 0]
    have hn' (i : Fin m) : V i 0 ≠ -t := by
      change -v i 1 ≠ -t
      exact fun he => hn i (neg_inj.mp he)
    have H := needle_tilted_x V (fun i => needleFlip ⁻¹' B i) (-t)
      (by simpa only [abs_neg] using ht) hn' (by
        intro s hs x y hx hy
        obtain ⟨i,hi⟩ := hc (-s) (by simpa only [abs_neg] using hs) y x
          (by linarith only [hy]) (by linarith only [hx])
        refine ⟨i, ?_⟩
        change ![y-s*(-v i 0), x-s*(-v i 1)] ∈ B i
        simpa only [mul_neg, neg_mul] using hi)
    have hid (i : Fin m) : |(V i 0-(-t))⁻¹| = |(v i 1-t)⁻¹| := by
      change |(-v i 1-(-t))⁻¹| = _
      rw [show -v i 1-(-t) = -(v i 1-t) by ring, inv_neg, abs_neg]
    simpa only [hid, needle_flip_measure] using H

theorem needle_tilt_imbalance (a p n : ℝ) (ha : 0 < a)
    (hgap : |p-n|/4 < a) (hsize : |p-n| ≤ 2)
    (h : ∀ t : ℝ, |t| ≤ 1/2 → |t| < a → 2 ≤ p/(a-t)+n/(a+t)) :
    (p-n)^2 ≤ 8*a*(p+n-2*a) := by
  let t := (n-p)/4
  have hat : |t| = |p-n|/4 := by
    dsimp [t]
    rw [abs_div, abs_sub_comm n p, abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hs : |t| < a := hat ▸ hgap
  have H := h t (by rw [hat]; linarith only [hsize]) hs
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : 0 < a-t := by linarith
  have h₂ : 0 < a+t := by linarith
  have HB := mul_le_mul_of_nonneg_right H (mul_pos h₁ h₂).le
  have he : (p/(a-t)+n/(a+t))*((a-t)*(a+t)) = p*(a+t)+n*(a-t) := by
    field_simp [h₁.ne',h₂.ne'] <;> ring
  rw [he] at HB
  dsimp [t] at HB
  nlinarith only [HB]

theorem needle_exact_sign_balance (p n : ℝ) (hp : 0 ≤ p) (hn : 0 ≤ n) (hm : p+n=1)
    (h : ∀ t : ℝ, |t| ≤ 1/2 → |t| < 1/2 → 2 ≤ p/(1/2-t)+n/(1/2+t)) :
    p = 1/2 ∧ n = 1/2 := by
  have hab : |p-n| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have H := needle_tilt_imbalance (1/2) p n (by norm_num)
    (by linarith only [hab]) (by linarith only [hab]) h
  rw [hm] at H
  have he : p-n=0 := by
    by_contra hf
    nlinarith only [H,sq_pos_of_ne_zero hf]
  constructor <;> linarith only [he,hm]
```
