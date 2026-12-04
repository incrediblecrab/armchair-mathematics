```lean
open scoped ENNReal NNReal

private theorem deficit_lipschitz_area_bound
    (k : ℝ≥0) (f : Space → Space) (hf : LipschitzWith k f) (s : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (f '' s) ≤
      (k : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 s := by
  have h : Measure.hausdorffMeasure 2 (f '' s) ≤
      (k : ℝ≥0∞)^(2 : ℝ) * Measure.hausdorffMeasure 2 s := by
    first
    | apply hf.hausdorffMeasure_image_le <;> norm_num
    | exact?
  have he : (k : ℝ≥0∞)^(2 : ℝ) = (k : ℝ≥0∞)^2 := by norm_num
  rw [he] at h
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply]
  first
  | change _ * Measure.hausdorffMeasure 2 (f '' s) ≤
      (k : ℝ≥0∞)^2 * (_ * Measure.hausdorffMeasure 2 s)
    rw [mul_left_comm ((k : ℝ≥0∞)^2)]
    exact mul_le_mul_of_nonneg_left h (zero_le _)
  | rw [mul_smul_comm]
    gcongr <;> exact h

private theorem deficit_inscribed_shadow
    {K C : Set Space} {t : ℝ} (ht : 0 < t) (p : Space)
    (hCK : C ⊆ K) (hshrink : ∀ x ∈ K, (1-t) • p + t • x ∈ C)
    (u₀ : Space) (hu₀ : ‖u₀‖ = 1) :
    t^2 * minShadowArea K ≤ minShadowArea C := by
  have hlo (u : Space) (hu : ‖u‖ = 1) : minShadowArea K ≤ shadowArea K u := by
    let T := {a : ℝ | ∃ v : Space, ‖v‖ = 1 ∧ a = shadowArea K v}
    have hb : BddBelow T := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      exact ENNReal.toReal_nonneg
    exact csInf_le hb (show shadowArea K u ∈ T from ⟨u, hu, rfl⟩)
  unfold minShadowArea at ⊢
  apply le_csInf (show {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea C u}.Nonempty from
    ⟨_, u₀, hu₀, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  by_cases hinf : Measure.euclideanHausdorffMeasure 2 (projection u '' K) = ⊤
  · have h₀ : minShadowArea K ≤ 0 := by
      simpa [shadowArea, area, hinf] using hlo u hu
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h₀).trans ENNReal.toReal_nonneg
  have hfin : Measure.euclideanHausdorffMeasure 2 (projection u '' C) ≠ ⊤ :=
    ne_top_of_le_ne_top hinf (measure_mono (Set.image_mono hCK))
  let k : ℝ≥0 := ⟨t⁻¹, (inv_pos.mpr ht).le⟩
  let f (z : Space) := t⁻¹ • (z - (1-t) • projection u p)
  have hf : LipschitzWith k f := LipschitzWith.of_dist_le_mul fun x y => by
    change dist (t⁻¹ • (x - _)) (t⁻¹ • (y - _)) ≤ t⁻¹ * dist x y
    simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have himg : projection u '' K ⊆ f '' (projection u '' C) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨_, hshrink x hx, rfl⟩, ?_⟩
    have he : projection u ((1-t) • p + t • x) =
        (1-t) • projection u p + t • projection u x := by
      simp only [projection, inner_add_right, real_inner_smul_right, add_smul, mul_smul, smul_sub]
      abel
    simp [f, he, smul_smul, ht.ne']
  have hmeasure := (measure_mono (μ := Measure.euclideanHausdorffMeasure 2) himg).trans
    (deficit_lipschitz_area_bound k f hf _)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hfin) hmeasure
  have hk : (k : ℝ≥0∞).toReal = t⁻¹ := by first | rfl | exact ENNReal.coe_toReal k
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, hk] at hr
  have hprice : shadowArea K u ≤ t⁻¹^2 * shadowArea C u := hr
  calc
    t^2 * minShadowArea K ≤ t^2 * (t⁻¹^2 * shadowArea C u) :=
      mul_le_mul_of_nonneg_left ((hlo u hu).trans hprice) (sq_nonneg t)
    _ = shadowArea C u := by field_simp [ht.ne']

/-- A strict counterexample has an inscribed polytope counterexample, using the
same cylinders and vertices from any prescribed relatively dense set of tags. -/
theorem strictDeficit_tagged_polytope_witness
    {K D : Set Space} (hK : IsConvexBody K) (htags : K ⊆ closure (K ∩ D))
    {m : ℕ} {c : Fin m → Cylinder} (hc : Covers K c)
    (hgap : totalArea c < minShadowArea K / 2) :
    ∃ V : Finset Space, (↑V : Set Space) ⊆ K ∩ D ∧
      IsConvexBody (convexHull ℝ (↑V : Set Space)) ∧
      Covers (convexHull ℝ (↑V : Set Space)) c ∧
      totalArea c < minShadowArea (convexHull ℝ (↑V : Set Space)) / 2 := by
  classical
  let A := minShadowArea K
  let S := totalArea c
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  change S < A / 2 at hgap
  have hg : 2*S < A := by linarith
  have hA : 0 < A := by linarith
  let t := (3*A + 2*S)/(4*A)
  have hd₀ : 0 < 4*A := by positivity
  have ht : 0 < t := div_pos (by linarith) hd₀
  have ht₁ : t < 1 := (div_lt_one hd₀).2 (by linarith)
  have hprice : S < t^2*A/2 := by
    have he : t*(4*A) = 3*A+2*S := div_mul_cancel₀ _ hd₀.ne'
    nlinarith only [he, hg, mul_nonneg (sq_nonneg (t-1)) hA.le]
  obtain ⟨p, hp⟩ := hK.2.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have ht' : 0 < 1-t := sub_pos.mpr ht₁
  let δ := (1-t)*r/2
  have hδ : 0 < δ := div_pos (mul_pos ht' hr) (by norm_num)
  have hcov : K ⊆ ⋃ v : ↥(K ∩ D), Metric.ball (v : Space) δ := by
    intro x hx
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (htags hx) δ hδ
    exact Set.mem_iUnion.mpr ⟨⟨v,hv⟩, Metric.mem_ball.mpr hdist⟩
  obtain ⟨I, hI⟩ := hK.1.elim_finite_subcover
    (fun v : ↥(K ∩ D) => Metric.ball (v : Space) δ) (fun _ => Metric.isOpen_ball) hcov
  let V := I.image (fun v : ↥(K ∩ D) => (v : Space))
  have hV : (↑V : Set Space) ⊆ K ∩ D := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact v.property
  have hnet (x : Space) (hx : x ∈ K) : ∃ v ∈ V, dist x v < δ := by
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hI hx)
    obtain ⟨hi, hdist⟩ := Set.mem_iUnion.mp hv
    exact ⟨v, Finset.mem_image.mpr ⟨v,hi,rfl⟩, Metric.mem_ball.mp hdist⟩
  let H := convexHull ℝ (↑V : Set Space)
  have hconv : Convex ℝ H := convex_convexHull ℝ _
  have hHK : H ⊆ K := convexHull_min (fun x hx => (hV hx).1) hK.2.1
  have hcompact : IsCompact H := by
    change IsCompact (convexHull ℝ (↑V : Set Space))
    have hfinite := V.finite_toSet
    first
    | exact hfinite.isCompact_convexHull
    | exact hfinite.isCompact_convexHull ℝ
    | exact hfinite.isCompact.convexHull
    | exact?
  have hne : H.Nonempty := by
    obtain ⟨v,hv,_⟩ := hnet p (interior_subset hp)
    exact ⟨v, subset_convexHull ℝ _ hv⟩
  have hshrink (x : Space) (hx : x ∈ K) : (1-t) • p + t • x ∈ H := by
    let z := (1-t) • p + t • x
    change z ∈ H
    have hpad (e : Space) (he : ‖e‖ ≤ δ) : z + e ∈ K := by
      have hnorm : ‖e‖ / (1-t) < r := (div_lt_iff₀ ht').2 (by
        dsimp [δ] at he
        nlinarith only [he, mul_pos ht' hr])
      have hq : p + (1-t)⁻¹ • e ∈ K := hball (Metric.mem_ball.mpr (by
        simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht',
          div_eq_mul_inv, mul_comm] using hnorm))
      have hh := hK.2.1 hq hx ht'.le ht.le (show 1-t+t=1 by ring)
      rwa [smul_add, smul_smul, mul_inv_cancel₀ ht'.ne', one_smul, add_right_comm] at hh
    by_contra hz
    obtain ⟨y,hy,hymin⟩ := hcompact.exists_isMinOn hne
      (f := fun y => dist z y) (by fun_prop)
    let d := dist z y
    have hd : 0 < d := dist_pos.mpr (fun he => hz (he ▸ hy))
    let e := (δ/d) • (z-y)
    have hen : ‖e‖ = δ := by
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hd), ← dist_eq_norm]
      exact div_mul_cancel₀ _ hd.ne'
    obtain ⟨v,hv,hvnear⟩ := hnet (z+e) (hpad e hen.le)
    let b := d/(d+δ)
    have hdδ := add_pos hd hδ
    have hb : 0 < b := div_pos hd hdδ
    have hb' : b ≤ 1 := (div_le_one hdδ).2 (by linarith)
    have hid : (1-b) • y + b • (z+e) = z := by
      have he : b*(δ/d) = 1-b := by
        dsimp [b]
        field_simp [hd.ne', hdδ.ne'] <;> ring
      dsimp only [e]
      rw [smul_add, smul_smul, he, smul_sub]
      module
    have hw := hconv hy (subset_convexHull ℝ _ hv) (sub_nonneg.mpr hb') hb.le
      (show 1-b+b=1 by ring)
    have hbest : d ≤ dist z ((1-b) • y + b • v) := by
      first | exact hymin hw | exact hymin _ hw | exact (isMinOn_iff.mp hymin) _ hw
    have hdst : dist z ((1-b) • y + b • v) = b * dist (z+e) v := by
      calc
        _ = dist ((1-b) • y + b • (z+e)) ((1-b) • y + b • v) := by rw [hid]
        _ = _ := by
          have he : ((1-b) • y + b • (z+e)) - ((1-b) • y + b • v) =
              b • ((z+e)-v) := by rw [smul_sub]; abel
          simp only [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    have hbd : b*δ ≤ d := by
      dsimp only [b]
      rw [div_mul_eq_mul_div, div_le_iff₀ hdδ]
      nlinarith only [sq_nonneg d]
    rw [hdst] at hbest
    exact (not_lt_of_ge hbest) ((mul_lt_mul_of_pos_left hvnear hb).trans_le hbd)
  have hinter : p ∈ interior H := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Metric.mem_nhds_iff.mpr
    refine ⟨t*r, mul_pos ht hr, ?_⟩
    intro z hz
    have hnorm : ‖z-p‖ / t < r := (div_lt_iff₀ ht).2 (by
      simpa [dist_eq_norm, mul_comm] using Metric.mem_ball.mp hz)
    have hx : p + t⁻¹ • (z-p) ∈ K := hball (Metric.mem_ball.mpr (by
      simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        div_eq_mul_inv, mul_comm] using hnorm))
    have he : (1-t) • p + t • (p + t⁻¹ • (z-p)) = z := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      module
    exact he ▸ hshrink _ hx
  obtain ⟨i, _⟩ := hc p (interior_subset hp)
  have hmin := deficit_inscribed_shadow ht p hHK hshrink (c i).axis (c i).unit_axis
  exact ⟨V, hV, ⟨hcompact, hconv, p, hinter⟩, fun x hx => hc x (hHK hx),
    hprice.trans_le (div_le_div_of_nonneg_right hmin (by norm_num))⟩
```
