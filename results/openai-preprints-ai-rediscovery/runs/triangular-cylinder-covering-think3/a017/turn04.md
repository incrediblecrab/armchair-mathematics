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
      simp only [projection, hperp, zero_smul, sub_zero]
    change t⁻¹ • projection u (projection v (t • (x+e))) = projection u x
    rw [netShadow_smul, netShadow_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      heq, netShadow_add_axis v _ hv, hfix, netShadow_add_axis u _ hu]
  exact (measure_mono hsub).trans (netShadow_lipschitz_area k f hf _)

theorem strictDeficit_of_sampled_shadows
    {K : Set Space} (hK : IsConvexBody K) {r R t B : ℝ} (hR : 0 ≤ R)
    (ht : 0 < t) (ht' : t < 1)
    (hin : ∀ x : Space, ‖x‖ ≤ r → x ∈ K) (hout : ∀ x ∈ K, ‖x‖ ≤ R)
    {J : Type*} (u : J → Space) (hu : ∀ j, ‖u j‖ = 1)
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

noncomputable def netShadow_latticePoint (z : Fin 3 → ℤ) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => (z i : ℝ))

private theorem netShadow_sq (x : Space) : ‖x‖^2 = ∑ i : Fin 3, (x i)^2 := by
  first
  | exact EuclideanSpace.real_norm_sq_eq x
  | simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
  | rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
  | rw [← real_inner_self_eq_norm_sq]
    simp [PiLp.inner_apply, Real.inner_apply, pow_two]

private theorem netShadow_lattice_net (N : ℕ) (hN : 2 ≤ N)
    (v : Space) (hv : ‖v‖ = 1) :
    ∃ z : Fin 3 → ℤ, (∀ i, |(z i : ℝ)| ≤ (N : ℝ)+1) ∧
      netShadow_latticePoint z ≠ 0 ∧ |(N : ℝ)-‖netShadow_latticePoint z‖| ≤ 1 ∧
      dist v (‖netShadow_latticePoint z‖⁻¹ • netShadow_latticePoint z) ≤ 2/(N : ℝ) := by
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : 0 < (N : ℝ) := by linarith
  let z (i : Fin 3) : ℤ := ⌊(N : ℝ)*v i + 1/2⌋
  let w := netShadow_latticePoint z
  have hdel (i : Fin 3) :
      -(1/2 : ℝ) ≤ (N : ℝ)*v i - (z i : ℝ) ∧
      (N : ℝ)*v i - (z i : ℝ) ≤ 1/2 := by
    dsimp only [z]
    have hl := Int.floor_le ((N : ℝ)*v i + 1/2)
    have hh := Int.lt_floor_add_one ((N : ℝ)*v i + 1/2)
    constructor <;> linarith only [hl, hh]
  have hbox (i : Fin 3) : |(z i : ℝ)| ≤ (N : ℝ)+1 := by
    have H : (v i)^2 ≤ ∑ j : Fin 3, (v j)^2 :=
      Finset.single_le_sum (fun (j : Fin 3) _ => sq_nonneg (v j)) (Finset.mem_univ i)
    rw [← netShadow_sq v, hv, one_pow] at H
    have hvi : |v i| ≤ 1 := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_one] using Real.sqrt_le_sqrt H
    obtain ⟨hl, hh⟩ := abs_le.mp hvi
    obtain ⟨ha, hb⟩ := hdel i
    apply abs_le.mpr
    constructor
    · nlinarith only [hb, mul_le_mul_of_nonneg_left hl hN'.le]
    · nlinarith only [ha, mul_le_mul_of_nonneg_left hh hN'.le]
  have hs : ‖(N : ℝ) • v - w‖^2 ≤ 3/4 := by
    rw [netShadow_sq]
    calc
      _ ≤ ∑ _i : Fin 3, (1/4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change ((N : ℝ)*v i - (z i : ℝ))^2 ≤ 1/4
        obtain ⟨hl, hh⟩ := hdel i
        nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]
      _ = _ := by norm_num [Fin.sum_univ_succ]
  have herr : ‖(N : ℝ) • v - w‖ ≤ 1 := by
    nlinarith only [hs, sq_nonneg (‖(N : ℝ) • v - w‖-1)]
  have hNv : ‖(N : ℝ) • v‖ = (N : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN', hv, mul_one]
  have hw : w ≠ 0 := by
    intro hw
    rw [hw, sub_zero, hNv] at herr
    linarith only [herr, hN₂]
  have hlen : |(N : ℝ)-‖w‖| ≤ 1 := by
    calc
      _ = |‖(N : ℝ) • v‖-‖w‖| := by rw [hNv]
      _ ≤ ‖(N : ℝ) • v - w‖ := by
        first
        | exact abs_norm_sub_norm_le _ _
        | simpa only [Real.dist_eq, dist_eq_norm] using (dist_norm_norm_le ((N : ℝ) • v) w)
      _ ≤ _ := herr
  let q := ‖w‖⁻¹ • w
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖q‖ = 1 := by
    dsimp only [q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have he : ‖w‖ • q = w := by
    dsimp only [q]
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hlast : ‖w - (N : ℝ) • q‖ ≤ 1 := by
    calc
      _ = ‖‖w‖ • q - (N : ℝ) • q‖ := by rw [he]
      _ = |‖w‖-(N : ℝ)| := by rw [← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]
      _ ≤ _ := by simpa only [abs_sub_comm (N : ℝ) ‖w‖] using hlen
  refine ⟨z, hbox, hw, hlen, ?_⟩
  change dist v q ≤ 2/(N : ℝ)
  rw [dist_eq_norm, le_div_iff₀ hN']
  have h := dist_triangle ((N : ℝ) • v) w ((N : ℝ) • q)
  simp only [dist_eq_norm] at h
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hN'] at h
  linarith only [h, herr, hlast]

/-- A compact-cluster counterexample certificate with an explicit finite list of
shadow tests: only normalize integer triples in the indicated shell. -/
theorem strictDeficit_of_lattice_shadows
    {K : Set Space} (hK : IsConvexBody K) {r R t B : ℝ} (hR : 0 ≤ R)
    (ht : 0 < t) (ht' : t < 1)
    (hin : ∀ x : Space, ‖x‖ ≤ r → x ∈ K) (hout : ∀ x ∈ K, ‖x‖ ≤ R)
    (N : ℕ) (hN : 2 ≤ N) (hmesh : t*(2*R*(2/(N : ℝ))) ≤ (1-t)*r)
    (hlower : ∀ z : Fin 3 → ℤ, (∀ i, |(z i : ℝ)| ≤ (N : ℝ)+1) →
      netShadow_latticePoint z ≠ 0 → |(N : ℝ)-‖netShadow_latticePoint z‖| ≤ 1 →
      B ≤ shadowArea K (‖netShadow_latticePoint z‖⁻¹ • netShadow_latticePoint z))
    {m : ℕ} (G : Fin m → Set Space) (hcompact : ∀ i, IsCompact (G i))
    (hcover : K ⊆ ⋃ i, G i) (d : Fin m → Space) (hd : ∀ i, ‖d i‖ = 1)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hupper : ∀ i, Measure.euclideanHausdorffMeasure 2 (projection (d i) '' G i) ≤
      ENNReal.ofReal (b i))
    (hgap : 2*(∑ i, b i) < t^2*B) : ¬ P := by
  let J := {z : Fin 3 → ℤ // (∀ i, |(z i : ℝ)| ≤ (N : ℝ)+1) ∧
    netShadow_latticePoint z ≠ 0 ∧ |(N : ℝ)-‖netShadow_latticePoint z‖| ≤ 1}
  let u (j : J) := ‖netShadow_latticePoint j.val‖⁻¹ • netShadow_latticePoint j.val
  have hu (j : J) : ‖u j‖ = 1 := by
    have hp : 0 < ‖netShadow_latticePoint j.val‖ := norm_pos_iff.mpr j.property.2.1
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  refine strictDeficit_of_sampled_shadows hK hR ht ht' hin hout u hu ?_ ?_
    G hcompact hcover d hd b hb hupper hgap
  · intro v hv
    obtain ⟨z, hz, hw, hs, hdv⟩ := netShadow_lattice_net N hN v hv
    let j : J := ⟨z, hz, hw, hs⟩
    have hh : dist v (u j) ≤ 2/(N : ℝ) := hdv
    have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN' : 0 < (N : ℝ) := by linarith
    refine ⟨j, hh.trans ((div_le_one hN').mpr hN₂), ?_⟩
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*R)) ht.le).trans hmesh
  · intro j
    exact hlower j.val j.property.1 j.property.2.1 j.property.2.2
```
