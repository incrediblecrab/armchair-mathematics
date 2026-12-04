```lean
open scoped ENNReal NNReal

private theorem netShadow_lipschitz_area
    (k : ℝ≥0) (f : Space → Space) (hf : LipschitzWith k f) (s : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (f '' s) ≤
      (k : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 s := by
  have h : Measure.hausdorffMeasure 2 (f '' s) ≤
      (k : ℝ≥0∞)^(2 : ℝ) * Measure.hausdorffMeasure 2 s := by
    apply hf.hausdorffMeasure_image_le <;> norm_num
  have he : (k : ℝ≥0∞)^(2 : ℝ) = (k : ℝ≥0∞)^2 := by norm_num
  rw [he] at h
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply]
  rw [mul_smul_comm]
  gcongr <;> exact h

private theorem netShadow_contraction (u : Space) (hu : ‖u‖ = 1) (x : Space) :
    ‖projection u x‖ ≤ ‖x‖ := by
  have h : ‖projection u x‖^2 ≤ ‖x‖^2 := by
    simp only [projection, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, hu, mul_one, sq_abs]
    rw [real_inner_comm x u]
    nlinarith only [sq_nonneg (inner ℝ u x)]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h

private theorem netShadow_smul (u x : Space) (b : ℝ) :
    projection u (b • x) = b • projection u x := by
  simp only [projection, real_inner_smul_right, smul_sub, smul_smul]

private theorem netShadow_add_axis (u x : Space) (hu : ‖u‖ = 1) (b : ℝ) :
    projection u (x + b • u) = projection u x := by
  simp only [projection, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, add_smul]
  abel

private theorem netShadow_transport
    {K : Set Space} (hK : Convex ℝ K) {r R t : ℝ}
    (hR : 0 ≤ R) (ht : 0 < t) (ht' : t < 1)
    (hin : ∀ x : Space, ‖x‖ ≤ r → x ∈ K) (hout : ∀ x ∈ K, ‖x‖ ≤ R)
    (u v : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hd : dist v u ≤ 1) (hbudget : t*(2*R*dist v u) ≤ (1-t)*r) :
    let k : ℝ≥0 := ⟨t⁻¹, (inv_pos.mpr ht).le⟩
    Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≤
      (k : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 (projection v '' K) := by
  intro k
  let a := inner ℝ v u
  have hnorm : ‖v-u‖ ≤ 1 := by simpa only [dist_eq_norm] using hd
  have hsq := pow_le_pow_left₀ (norm_nonneg (v-u)) hnorm 2
  rw [norm_sub_sq_real, hv, hu] at hsq
  have ha : 1/2 ≤ a := by dsimp [a]; linarith
  have ha' : 0 < a := by linarith
  have ht₁ : 0 < 1-t := sub_pos.mpr ht'
  let f (z : Space) := t⁻¹ • projection u z
  have hf : LipschitzWith k f := LipschitzWith.of_dist_le_mul fun x y => by
    have hsub : projection u x - projection u y = projection u (x-y) := by
      simp only [projection, inner_sub_right, sub_smul]
      abel
    change dist (t⁻¹ • projection u x) (t⁻¹ • projection u y) ≤ t⁻¹ * dist x y
    rw [dist_eq_norm, ← smul_sub, hsub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht), dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (netShadow_contraction u hu _) (inv_pos.mpr ht).le
  have hsub : projection u '' K ⊆ f '' (projection v '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    let q := inner ℝ v x / a
    have hqeq : q*a = inner ℝ v x := div_mul_cancel₀ _ ha'.ne'
    have hq : |q| ≤ 2*R := by
      change |inner ℝ v x / a| ≤ 2*R
      rw [abs_div, abs_of_pos ha', div_le_iff₀ ha']
      have hab : |inner ℝ v x| ≤ ‖x‖ := by
        simpa only [hv, one_mul] using abs_real_inner_le_norm v x
      nlinarith only [hab, hout x hx, mul_nonneg hR (sub_nonneg.mpr ha)]
    let e := q • (v-u)
    have hte : t * ‖e‖ ≤ (1-t)*r := by
      have he : ‖e‖ = |q| * dist v u := by
        simp only [e, norm_smul, Real.norm_eq_abs, dist_eq_norm]
      rw [he]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hq (dist_nonneg : 0 ≤ dist v u)) ht.le).trans hbudget
    have hsmall : (t/(1-t)) • e ∈ K := by
      apply hin
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht ht₁), div_mul_eq_mul_div,
        div_le_iff₀ ht₁]
      linarith only [hte]
    have hw : t • (x+e) ∈ K := by
      have h := hK hx hsmall ht.le ht₁.le (show t + (1-t) = 1 by ring)
      have he : (1-t)*(t/(1-t)) = t := by field_simp [ht₁.ne']
      rwa [smul_smul, he, ← smul_add] at h
    refine ⟨_, ⟨_, hw, rfl⟩, ?_⟩
    have heq : x+e = (x + (-q) • u) + q • v := by dsimp only [e]; module
    have hperp : inner ℝ v (x + (-q) • u) = 0 := by
      rw [inner_add_right, real_inner_smul_right]
      change inner ℝ v x + -q*a = 0
      linarith only [hqeq]
    have hfix : projection v (x + (-q) • u) = x + (-q) • u := by
      simp [projection, hperp]
    change t⁻¹ • projection u (projection v (t • (x+e))) = projection u x
    rw [netShadow_smul, netShadow_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      heq, netShadow_add_axis v _ hv, hfix, netShadow_add_axis u _ hu]
  exact (measure_mono hsub).trans (netShadow_lipschitz_area k f hf _)

/-- Certificate for a negative witness using only sampled shadow prices. The
cylinder bases are the actual projected clusters, which need not be convex or
connected. A direction at distance `d ≤ 1` from a sample costs a factor of at
most `1/t²` when `2*t*R*d ≤ (1-t)*r`. -/
theorem strictDeficit_of_sampled_shadows
    {K : Set Space} (hK : IsConvexBody K) {r R t B : ℝ} (hR : 0 ≤ R)
    (ht : 0 < t) (ht' : t < 1)
    (hin : ∀ x : Space, ‖x‖ ≤ r → x ∈ K) (hout : ∀ x ∈ K, ‖x‖ ≤ R)
    {n : ℕ} (u : Fin n → Space) (hu : ∀ j, ‖u j‖ = 1)
    (hnet : ∀ v : Space, ‖v‖ = 1 → ∃ j, dist v (u j) ≤ 1 ∧
      t*(2*R*dist v (u j)) ≤ (1-t)*r)
    (hlower : ∀ j, B ≤ shadowArea K (u j))
    {m : ℕ} (G : Fin m → Set Space) (hcompact : ∀ i, IsCompact (G i))
    (hcover : K ⊆ ⋃ i, G i) (d : Fin m → Space) (hd : ∀ i, ‖d i‖ = 1)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hupper : ∀ i, Measure.euclideanHausdorffMeasure 2 (projection (d i) '' G i) ≤
      ENNReal.ofReal (b i))
    (hgap : 2*(∑ i, b i) < t^2*B) : ¬ P := by
  classical
  have hpos : 0 < B := by
    by_contra! h
    linarith only [hgap, Finset.sum_nonneg (s := Finset.univ) (fun i _ => hb i),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h]
  let c (i : Fin m) : Cylinder :=
    { axis := d i
      base := projection (d i) '' G i
      unit_axis := hd i
      perpendicular := by
        rintro _ ⟨x, _, rfl⟩
        simp [projection, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hd i]
      measurable := ((hcompact i).image (show Continuous (projection (d i)) by
        unfold projection; fun_prop)).isClosed.measurableSet
      finite_area := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hupper i) }
  have hc : Covers K c := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    refine ⟨i, ?_⟩
    rw [quarterGrid_carrier_eq_preimage]
    exact ⟨x, hi, rfl⟩
  have hcost : totalArea c ≤ ∑ i, b i := by
    apply Finset.sum_le_sum
    intro i _
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hupper i)).trans_eq
      (ENNReal.toReal_ofReal (hb i))
  have hsample (v : Space) (hv : ‖v‖ = 1) : t^2*B ≤ shadowArea K v := by
    obtain ⟨j, h₁, h₂⟩ := hnet v hv
    let k : ℝ≥0 := ⟨t⁻¹, (inv_pos.mpr ht).le⟩
    have hfor := netShadow_transport hK.2.1 hR ht ht' hin hout (u j) v (hu j) hv h₁ h₂
    have hrev := netShadow_transport hK.2.1 hR ht ht' hin hout v (u j) hv (hu j)
      (by rwa [dist_comm]) (by rwa [dist_comm (u j) v])
    have hjfin : Measure.euclideanHausdorffMeasure 2 (projection (u j) '' K) ≠ ⊤ := by
      intro h
      have := hlower j
      simp [shadowArea, area, h] at this
      linarith
    have hkfin : (k : ℝ≥0∞)^2 ≠ ⊤ := by finiteness
    have hvfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top hkfin hjfin) hrev
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hkfin hvfin) hfor
    have hk : (k : ℝ≥0∞).toReal = t⁻¹ := rfl
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, hk] at h
    have hh : B ≤ t⁻¹^2 * shadowArea K v := (hlower j).trans h
    calc
      _ ≤ t^2 * (t⁻¹^2 * shadowArea K v) := mul_le_mul_of_nonneg_left hh (sq_nonneg t)
      _ = _ := by field_simp [ht.ne']
  obtain ⟨x,hx⟩ := hK.2.2
  obtain ⟨i,_⟩ := hc x (interior_subset hx)
  have hmin : t^2*B ≤ minShadowArea K := by
    unfold minShadowArea
    apply le_csInf (show {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}.Nonempty from
      ⟨_, d i, hd i, rfl⟩)
    rintro _ ⟨v, hv, rfl⟩
    exact hsample v hv
  intro hP
  linarith only [hP K hK m c hc, hgap, hcost, hmin]
```
