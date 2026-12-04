```lean
namespace FiniteShadowWitness

private theorem proj_smul (v x : Space) (s : ℝ) :
    projection v (s • x) = s • projection v x := by
  simp only [projection, real_inner_smul_right, smul_sub, smul_smul]

private theorem proj_along (u z : Space) (hu : ‖u‖ = 1) (q : ℝ) :
    projection u (z - q • u) = projection u z := by
  simp only [projection, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_smul]
  abel

private theorem proj_lip (u : Space) (hu : ‖u‖ = 1) :
    LipschitzWith 1 (projection u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have he : projection u x - projection u y = projection u (x-y) := by
    unfold projection
    rw [inner_sub_right, sub_smul]
    abel
  rw [he]
  let z := x-y
  change ‖z - inner ℝ u z • u‖ ≤ ‖z‖
  have H := norm_sub_sq_real z (inner ℝ u z • u)
  have hc : inner ℝ z u = inner ℝ u z := real_inner_comm _ _
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
    real_inner_smul_right, hc] at H
  nlinarith only [H, sq_nonneg (inner ℝ u z), norm_nonneg z,
    norm_nonneg (z - inner ℝ u z • u)]

private theorem image_area_le {f : Space → Space} (hf : LipschitzWith 1 f)
    (S : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (f '' S) ≤
      Measure.euclideanHausdorffMeasure 2 S := by
  have hd : (0 : ℝ) ≤ 2 := by norm_num
  have H : Measure.hausdorffMeasure 2 (f '' S) ≤ Measure.hausdorffMeasure 2 S := by
    first
    | simpa using hf.hausdorffMeasure_image_le hd S
    | simpa using hf.hausdorffMeasure_image_le S hd
    | simpa [hd] using hf.hausdorffMeasure_image_le (d := 2) (s := S)
    | simpa using hf.hausdorffMeasure_image_le (d := 2) S
    | have H' : Measure.hausdorffMeasure 2 (f '' S) ≤
          (1 : ℝ≥0∞) ^ (2 : ℝ) * Measure.hausdorffMeasure 2 S := by exact?
      simpa using H'
    | exact?
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply]
  first
  | gcongr 1 <;> exact H
  | exact mul_le_mul_of_nonneg_left H (by positivity)
  | generalize Measure.hausdorffMeasure 2 (f '' S) = a at H ⊢
    generalize Measure.hausdorffMeasure 2 S = b at H ⊢
    gcongr

private theorem shrink {K : Set Space} (hK : Convex ℝ K)
    {r R η t : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hin : Metric.closedBall (0 : Space) r ⊆ K) (hout : ∀ z ∈ K, ‖z‖ ≤ R)
    (hη : η^2 < 2) (ht : 0 < t) (ht' : t < 1)
    (hbudget : t*R*η ≤ (1-t)*r*(1-η^2/2))
    (u v : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hnear : ‖v-u‖ ≤ η) :
    projection u '' ((fun z : Space => t • z) '' K) ⊆
      projection u '' (projection v '' K) := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hsep : 1-η^2/2 ≤ inner ℝ v u := by
    have H := norm_sub_sq_real v u
    rw [hv, hu] at H
    linarith only [H, pow_le_pow_left₀ (norm_nonneg _) hnear 2]
  have hpos : 0 < inner ℝ v u := by linarith only [hsep, hη]
  have hden : 0 < 1-t := sub_pos.mpr ht'
  let q := inner ℝ v z / inner ℝ v u
  let w := q • (v-u)
  have hq : q * inner ℝ v u = inner ℝ v z := div_mul_cancel₀ _ hpos.ne'
  have hqR : |q| * inner ℝ v u ≤ R := by
    calc
      _ = |q * inner ℝ v u| := by rw [abs_mul, abs_of_pos hpos]
      _ = |inner ℝ v z| := by rw [hq]
      _ ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ R := by simpa only [hv, one_mul] using hout z hz
  have hw : t * ‖w‖ ≤ (1-t)*r := by
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    calc
      t * ‖w‖ * inner ℝ v u = t * (|q| * inner ℝ v u) * ‖v-u‖ := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs]
        ring
      _ ≤ t * R * ‖v-u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqR ht.le) (norm_nonneg _)
      _ ≤ t * R * η := mul_le_mul_of_nonneg_left hnear (mul_nonneg ht.le hR)
      _ ≤ (1-t)*r*(1-η^2/2) := hbudget
      _ ≤ (1-t)*r*inner ℝ v u := mul_le_mul_of_nonneg_left hsep (mul_nonneg hden.le hr)
  have he : (t/(1-t)) • w ∈ K := by
    apply hin
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ht.le hden.le)]
    calc
      t/(1-t) * ‖w‖ = (t*‖w‖)/(1-t) := by ring
      _ ≤ r := (div_le_iff₀ hden).mpr (by linarith only [hw])
  have hy : t • (z+w) ∈ K := by
    have H := hK hz he ht.le hden.le (show t+(1-t)=1 by ring)
    have hcancel : (1-t)*(t/(1-t)) = t := by field_simp
    simpa only [smul_add, smul_smul, hcancel] using H
  have hp : projection v (z+w) = z-q • u := by
    have hinner : inner ℝ v (z+w) = q := by
      dsimp only [w]
      rw [inner_add_right, real_inner_smul_right, inner_sub_right, hvv]
      linarith only [hq]
    change z+w-inner ℝ v (z+w) • v = _
    rw [hinner]
    dsimp only [w]
    rw [smul_sub]
    abel
  refine ⟨_, ⟨_, hy, rfl⟩, ?_⟩
  simp only [proj_smul, hp, proj_along u z hu q]

private theorem of_samples
    {K : Set Space} (hK : IsConvexBody K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) {r R η t A : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hin : Metric.closedBall (0 : Space) r ⊆ K) (hout : ∀ z ∈ K, ‖z‖ ≤ R)
    (hη : η^2 < 2) (ht : 0 < t) (ht' : t < 1)
    (hbudget : t*R*η ≤ (1-t)*r*(1-η^2/2))
    (hs : ∀ v : Space, ‖v‖ = 1 → ∃ u : Space, ‖u‖ = 1 ∧ ‖v-u‖ ≤ η ∧
      Measure.euclideanHausdorffMeasure 2
        (projection u '' ((fun z : Space => t⁻¹ • z) '' K)) ≠ ⊤ ∧
      A ≤ shadowArea ((fun z : Space => t • z) '' K) u)
    (hprofit : 2 * totalArea c < A) : ¬ P := by
  intro hP
  obtain ⟨p, hp⟩ := hK.2.2
  obtain ⟨i, _⟩ := hc p (interior_subset hp)
  have hmin : A ≤ minShadowArea K := by
    unfold minShadowArea
    apply le_csInf
    · exact ⟨_, (c i).axis, (c i).unit_axis, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, hj, hlarge, hsmall⟩ := hs v hv
      have hj' : ‖u-v‖ ≤ η := by rw [norm_sub_rev]; exact hj
      have hforward := shrink hK.2.1 hr hR hin hout hη ht ht' hbudget u v hu hv hj
      have hreverse := shrink hK.2.1 hr hR hin hout hη ht ht' hbudget v u hv hu hj'
      have hupper : projection v '' K ⊆
          projection v '' (projection u '' ((fun z : Space => t⁻¹ • z) '' K)) := by
        rintro _ ⟨z, hz, rfl⟩
        have htz : projection v (t • z) ∈
            projection v '' ((fun y : Space => t • y) '' K) :=
          ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hreverse htz
        refine ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
        simp only [proj_smul] at he ⊢
        rw [he, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      have hfin : Measure.euclideanHausdorffMeasure 2 (projection v '' K) ≠ ⊤ :=
        ne_top_of_le_ne_top hlarge
          ((measure_mono hupper).trans (image_area_le (proj_lip v hv) _))
      exact hsmall.trans (ENNReal.toReal_mono hfin
        ((measure_mono hforward).trans (image_area_le (proj_lip u hu) _)))
  linarith only [hP K hK m c hc, hmin, hprofit]

theorem notP_of_finite_shadow_test
    {K : Set Space} (hK : IsConvexBody K) {m n : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (d : Fin (n+1) → Space) (hd : ∀ j, ‖d j‖ = 1)
    {r R η t A : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hin : Metric.closedBall (0 : Space) r ⊆ K) (hout : ∀ z ∈ K, ‖z‖ ≤ R)
    (hnet : ∀ v : Space, ‖v‖ = 1 → ∃ j, ‖v-d j‖ ≤ η)
    (hη : η^2 < 2) (ht : 0 < t) (ht' : t < 1)
    (hbudget : t*R*η ≤ (1-t)*r*(1-η^2/2))
    (hlarge : ∀ j, Measure.euclideanHausdorffMeasure 2
      (projection (d j) '' ((fun z : Space => t⁻¹ • z) '' K)) ≠ ⊤)
    (hsmall : ∀ j, A ≤ shadowArea ((fun z : Space => t • z) '' K) (d j))
    (hprofit : 2 * totalArea c < A) : ¬ P := by
  refine of_samples hK c hc hr hR hin hout hη ht ht' hbudget ?_ hprofit
  intro v hv
  obtain ⟨j, hj⟩ := hnet v hv
  exact ⟨d j, hd j, hj, hlarge j, hsmall j⟩

noncomputable def gridVector (q : Fin 3 → ℤ) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => (q i : ℝ))

noncomputable def gridDirection (q : Fin 3 → ℤ) : Space :=
  ‖gridVector q‖⁻¹ • gridVector q

private theorem coord_sq (z : Space) : ‖z‖^2 = ∑ i, (z i)^2 := by
  first
  | simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq z
  | rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [Real.inner_apply, pow_two]

theorem integer_grid_net (N : ℕ) (hN : 2 ≤ N) (v : Space) (hv : ‖v‖ = 1) :
    ∃ q : Fin 3 → ℤ, (∀ i, |q i| ≤ (N : ℤ)) ∧ ‖gridDirection q‖ = 1 ∧
      ‖v - gridDirection q‖ ≤ 2/(N : ℝ) := by
  let a : ℝ := N
  have ha₂ : (2 : ℝ) ≤ a := by exact_mod_cast hN
  have ha : 0 < a := by linarith
  let q (i : Fin 3) : ℤ := ⌊a*v i+1/2⌋
  let z := gridVector q
  have hc (i : Fin 3) : |v i| ≤ 1 := by
    have H : (v i)^2 ≤ ∑ j : Fin 3, (v j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    rw [← coord_sq v, hv] at H
    nlinarith only [H, sq_abs (v i), sq_nonneg (|v i|-1)]
  have he (i : Fin 3) : |a*v i - (q i : ℝ)| ≤ 1/2 := by
    have hl := Int.floor_le (a*v i+1/2)
    have hu := Int.lt_floor_add_one (a*v i+1/2)
    dsimp only [q]
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hq (i : Fin 3) : |q i| ≤ (N : ℤ) := by
    have H : |(q i : ℝ)| ≤ 1/2+a*1 := by
      calc
        _ = |((q i : ℝ)-a*v i) + a*v i| := by rw [sub_add_cancel]
        _ ≤ |(q i : ℝ)-a*v i| + |a*v i| := abs_add_le _ _
        _ = |a*v i-(q i : ℝ)| + a*|v i| := by
          rw [abs_sub_comm (q i : ℝ), abs_mul, abs_of_pos ha]
        _ ≤ _ := add_le_add (he i) (mul_le_mul_of_nonneg_left (hc i) ha.le)
    have H' : |(q i : ℝ)| < (N : ℝ)+1 := by change _ < a+1; linarith only [H]
    have H'' : |q i| < (N : ℤ)+1 := by exact_mod_cast H'
    omega
  have herr : ‖a • v - z‖^2 ≤ 3/4 := by
    rw [coord_sq]
    calc
      _ ≤ ∑ _i : Fin 3, (1/2 : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        change (a * v i - (q i : ℝ))^2 ≤ _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i) 2
      _ = _ := by norm_num
  have hdist : ‖a • v - z‖ ≤ 1 := by
    nlinarith only [herr, sq_nonneg (‖a • v-z‖-1)]
  have hav : ‖a • v‖ = a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hv, mul_one]
  have hrad : |a-‖z‖| ≤ ‖a • v - z‖ := by
    simpa only [hav] using abs_norm_sub_norm_le (a • v) z
  have hz : 0 < ‖z‖ := by linarith only [ha₂, hrad, hdist, le_abs_self (a-‖z‖)]
  have hnorm : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']
  have hcorr : ‖z - a • (‖z‖⁻¹ • z)‖ = |a-‖z‖| := by
    calc
      _ = ‖(1-a*‖z‖⁻¹) • z‖ := by rw [sub_smul, one_smul, smul_smul]
      _ = |(1-a*‖z‖⁻¹)*‖z‖| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z)]
      _ = _ := by
        rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hz.ne', mul_one, abs_sub_comm]
  have H : a * ‖v - ‖z‖⁻¹ • z‖ ≤ 2 := by
    calc
      _ = ‖a • v - a • (‖z‖⁻¹ • z)‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      _ ≤ ‖a • v - z‖ + ‖z - a • (‖z‖⁻¹ • z)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (a • v) z (a • (‖z‖⁻¹ • z))
      _ ≤ 2 := by rw [hcorr]; linarith only [hrad, hdist]
  refine ⟨q, hq, hnorm, (le_div_iff₀ ha).mpr ?_⟩
  change ‖v - ‖z‖⁻¹ • z‖ * a ≤ 2
  rwa [mul_comm]

/-- A fixed integer grid discharges the direction-net condition. For a proposed
body and cover, both shadow hypotheses now concern at most `(2*N+1)^3` triples. -/
theorem notP_of_integer_shadow_grid
    {K : Set Space} (hK : IsConvexBody K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (N : ℕ) (hN : 2 ≤ N)
    {r R t A : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hin : Metric.closedBall (0 : Space) r ⊆ K) (hout : ∀ z ∈ K, ‖z‖ ≤ R)
    (ht : 0 < t) (ht' : t < 1)
    (hbudget : t*R*(2/(N : ℝ)) ≤ (1-t)*r*(1-(2/(N : ℝ))^2/2))
    (hs : ∀ q : Fin 3 → ℤ, (∀ i, |q i| ≤ (N : ℤ)) → ‖gridDirection q‖ = 1 →
      Measure.euclideanHausdorffMeasure 2
        (projection (gridDirection q) '' ((fun z : Space => t⁻¹ • z) '' K)) ≠ ⊤ ∧
      A ≤ shadowArea ((fun z : Space => t • z) '' K) (gridDirection q))
    (hprofit : 2 * totalArea c < A) : ¬ P := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N : ℝ) := by linarith
  have hle : 2/(N : ℝ) ≤ 1 := (div_le_one hn').mpr hn
  have hlo : 0 ≤ 2/(N : ℝ) := by positivity
  have hη : (2/(N : ℝ))^2 < 2 := by
    nlinarith only [hle, mul_nonneg hlo (sub_nonneg.mpr hle)]
  refine of_samples hK c hc hr hR hin hout hη ht ht' hbudget ?_ hprofit
  intro v hv
  obtain ⟨q, hq, hu, hnear⟩ := integer_grid_net N hN v hv
  exact ⟨gridDirection q, hu, hnear, (hs q hq hu).1, (hs q hq hu).2⟩

end FiniteShadowWitness
```
