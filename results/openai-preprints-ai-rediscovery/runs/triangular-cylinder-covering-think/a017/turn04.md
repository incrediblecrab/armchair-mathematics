```lean
private theorem polyhedral_abs_sum_two_planes
    {n : ℕ} (F : Fin n → Space →ₗ[ℝ] ℝ)
    (hsep : ∀ x : Space, (∀ i, F i x = 0) → x = 0) :
    ∃ (s : Finset (Fin n)) (u : Space),
      s.card ≤ 2 ∧ ‖u‖ = 1 ∧ (∀ i ∈ s, F i u = 0) ∧
      (∀ v : Space, (∀ i ∈ s, F i v = 0) → ∃ a : ℝ, v = a • u) ∧
      (∀ x : Space, ‖x‖ = 1 → (∑ i, |F i u|) ≤ ∑ i, |F i x|) := by
  classical
  let H (x : Space) := ∑ i, |F i x|
  have hcF (i : Fin n) : Continuous (F i) := (F i).continuous_of_finiteDimensional
  have hc : Continuous H := by
    dsimp only [H]
    fun_prop
  have hom (a : ℝ) (x : Space) : H (a • x) = |a| * H x := by
    simp [H, smul_eq_mul, abs_mul, Finset.mul_sum]
  have unit (x : Space) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    have h := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  obtain ⟨w, hw⟩ := exists_ne (0 : Space)
  have hne : (Metric.sphere (0 : Space) 1).Nonempty :=
    ⟨_, by simpa [Metric.mem_sphere] using unit w hw⟩
  obtain ⟨u, huS, hmin⟩ :=
    (isCompact_sphere (0 : Space) 1).exists_isMinOn hne hc.continuousOn
  have hu : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using huS
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have minimal (x : Space) (hx : ‖x‖ = 1) : H u ≤ H x := by
    have hxS : x ∈ Metric.sphere (0 : Space) 1 := by simpa [Metric.mem_sphere] using hx
    exact (isMinOn_iff.mp hmin) x hxS
  obtain ⟨k, hk⟩ : ∃ k, F k u ≠ 0 := by
    by_contra! h
    exact hu0 (hsep u h)
  have hHu : 0 < H u :=
    (abs_pos.mpr hk).trans_le
      (Finset.single_le_sum (fun j _ => abs_nonneg (F j u)) (Finset.mem_univ k))
  have low (x : Space) : H u * ‖x‖ ≤ H x := by
    by_cases hx : x = 0
    · simp [hx, H]
    · have hn := norm_pos_iff.mpr hx
      calc
        H u * ‖x‖ ≤ H (‖x‖⁻¹ • x) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (minimal _ (unit x hx)) hn.le
        _ = H x := by
          rw [hom, abs_of_pos (inv_pos.mpr hn)]
          field_simp [hn.ne']
  have tangent (v : Space) (hz : ∀ i, F i u = 0 → F i v = 0)
      (ho : inner ℝ u v = 0) : v = 0 := by
    by_contra hv
    let R : ℝ := 1 + ∑ i, |F i v| / |F i u|
    have hnon (i : Fin n) : 0 ≤ |F i v| / |F i u| :=
      div_nonneg (abs_nonneg _) (abs_nonneg _)
    have hR : 0 < R := by
      dsimp only [R]
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hnon i)]
    have dom (i : Fin n) : |F i v| ≤ R * |F i u| := by
      by_cases hi : F i u = 0
      · simp [hi, hz i hi]
      · apply (div_le_iff₀ (abs_pos.mpr hi)).mp
        dsimp only [R]
        linarith [Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)]
    have aff (i : Fin n) :
        |F i (R • u + v)| + |F i (R • u - v)| = 2 * R * |F i u| := by
      simp only [map_add, map_sub, map_smul, smul_eq_mul]
      have h := abs_le.mp (dom i)
      by_cases hi : 0 ≤ F i u
      · rw [abs_of_nonneg hi] at h ⊢
        rw [abs_of_nonneg (show 0 ≤ R * F i u + F i v by linarith only [h.1]),
          abs_of_nonneg (show 0 ≤ R * F i u - F i v by linarith only [h.2])]
        ring
      · rw [abs_of_nonpos (lt_of_not_ge hi).le] at h ⊢
        rw [abs_of_nonpos (show R * F i u + F i v ≤ 0 by linarith only [h.2]),
          abs_of_nonpos (show R * F i u - F i v ≤ 0 by linarith only [h.1])]
        ring
    have hsum : H (R • u + v) + H (R • u - v) = 2 * R * H u := by
      dsimp only [H]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => aff i
    have hRu : ‖R • u‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hu, mul_one]
    have hor : inner ℝ (R • u) v = 0 := by simp [real_inner_smul_left, ho]
    have bigger (z : Space) (he : ‖z‖ ^ 2 = R ^ 2 + ‖v‖ ^ 2) : R < ‖z‖ := by
      by_contra! hh
      have hh' := pow_le_pow_left₀ (norm_nonneg z) hh 2
      have hp : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
      linarith only [he, hh', hp]
    have hp := bigger (R • u + v) (by rw [norm_add_sq_real, hRu, hor]; ring)
    have hm := bigger (R • u - v) (by rw [norm_sub_sq_real, hRu, hor]; ring)
    have h₁ := (mul_lt_mul_of_pos_left hp hHu).trans_le (low (R • u + v))
    have h₂ := (mul_lt_mul_of_pos_left hm hHu).trans_le (low (R • u - v))
    nlinarith only [hsum, h₁, h₂]
  have line (v : Space) (hz : ∀ i, F i u = 0 → F i v = 0) :
      ∃ a : ℝ, v = a • u := by
    have hself : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have h := tangent (v - (inner ℝ u v) • u)
      (fun i hi => by simp [hz i hi, hi])
      (by rw [inner_sub_right, real_inner_smul_right, hself]; ring)
    exact ⟨_, sub_eq_zero.mp h⟩
  let ker (s : Finset (Fin n)) : Submodule ℝ Space :=
    { carrier := {x | ∀ i ∈ s, F i x = 0}
      zero_mem' := fun i _ => map_zero _
      add_mem' := by
        intro x y hx hy i hi
        rw [map_add, hx i hi, hy i hi, add_zero]
      smul_mem' := by
        intro a x hx i hi
        rw [map_smul, hx i hi, smul_zero] }
  have htop : ker ∅ = ⊤ := by
    apply top_unique
    intro x _ i hi
    simp at hi
  let choices := Finset.univ.filter fun s : Finset (Fin n) =>
    (∀ i ∈ s, F i u = 0) ∧ s.card + Module.finrank ℝ (ker s) ≤ 3
  have seed : ∅ ∈ choices := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp
    · change 0 + Module.finrank ℝ (ker (∅ : Finset (Fin n))) ≤ 3
      rw [zero_add, htop]
      simp [Space]
  obtain ⟨s, hs, hbest⟩ := Finset.exists_min_image choices
    (fun s => Module.finrank ℝ (ker s)) ⟨∅, seed⟩
  have hs' : (∀ i ∈ s, F i u = 0) ∧ s.card + Module.finrank ℝ (ker s) ≤ 3 :=
    (Finset.mem_filter.mp hs).2
  have hnker : ker s ≠ ⊥ := by
    intro he
    have huK : u ∈ ker s := hs'.1
    rw [he] at huK
    exact hu0 (by simpa using huK)
  have hrank : 0 < Module.finrank ℝ (ker s) := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hnker)
  have budget := hs'.2
  refine ⟨s, u, by omega, hu, hs'.1, ?_, minimal⟩
  intro v hv
  by_contra hn
  obtain ⟨i, hi, hbad⟩ : ∃ i, F i u = 0 ∧ F i v ≠ 0 := by
    by_contra! h
    exact hn (line v h)
  have hlt : ker (insert i s) < ker s := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx j hj
      exact hx j (Finset.mem_insert_of_mem hj)
    · intro he
      have hvK : v ∈ ker s := hv
      have hv' : v ∈ ker (insert i s) := he.symm ▸ hvK
      exact hbad (hv' i (Finset.mem_insert_self _ _))
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  have hnot : i ∉ s := fun h => hbad (hv i h)
  have hcard : (insert i s).card = s.card + 1 := by simp [hnot]
  have hnew : insert i s ∈ choices := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, by omega⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hs'.1 j hj
  exact (not_lt_of_ge (hbest _ hnew)) hd

theorem polyhedral_shadow_two_plane_minimum
    {n : ℕ} (K : Set Space) (F : Fin n → Space →ₗ[ℝ] ℝ)
    (hsep : ∀ x : Space, (∀ i, F i x = 0) → x = 0)
    (hshadow : ∀ x : Space, ‖x‖ = 1 → shadowArea K x = ∑ i, |F i x|) :
    ∃ (s : Finset (Fin n)) (u : Space),
      s.card ≤ 2 ∧ ‖u‖ = 1 ∧ (∀ i ∈ s, F i u = 0) ∧
      (∀ v : Space, (∀ i ∈ s, F i v = 0) → ∃ a : ℝ, v = a • u) ∧
      minShadowArea K = ∑ i, |F i u| := by
  obtain ⟨s,u,hs,hu,hz,hl,hm⟩ := polyhedral_abs_sum_two_planes F hsep
  refine ⟨s,u,hs,hu,hz,hl,?_⟩
  let S := {r : ℝ | ∃ x : Space, ‖x‖ = 1 ∧ r = shadowArea K x}
  have hmem : (∑ i, |F i u|) ∈ S := ⟨u, hu, (hshadow u hu).symm⟩
  have hlo : ∀ r ∈ S, (∑ i, |F i u|) ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    rw [hshadow x hx]
    exact hm x hx
  change sInf S = ∑ i, |F i u|
  exact le_antisymm (csInf_le ⟨_, fun _ hr => hlo _ hr⟩ hmem)
    (le_csInf ⟨_, hmem⟩ fun _ hr => hlo _ hr)

theorem polyhedral_cell_refutation
    {m n : ℕ} (K : Set Space) (hK : IsConvexBody K)
    (S : Fin m → Set Space) (hS : ∀ i, IsCompact (S i))
    (hcov : K ⊆ ⋃ i, S i) (axis : Fin m → Space) (haxis : ∀ i, ‖axis i‖ = 1)
    (hfin : ∀ i, Measure.euclideanHausdorffMeasure 2 (projection (axis i) '' S i) ≠ ⊤)
    (F : Fin n → Space →ₗ[ℝ] ℝ)
    (hsep : ∀ x : Space, (∀ i, F i x = 0) → x = 0)
    (hlower : ∀ x : Space, ‖x‖ = 1 → (∑ k, |F k x|) ≤ shadowArea K x)
    (W : Finset (Fin n) → Space)
    (hW : ∀ s, s.card ≤ 2 → ∀ k ∈ s, F k (W s) = 0)
    (hgap : ∀ s, s.card ≤ 2 →
      (2 * ∑ i, shadowArea (S i) (axis i)) * ‖W s‖ < ∑ k, |F k (W s)|) :
    ¬ P := by
  classical
  obtain ⟨s,u,hs,hu,_,hline,hmin⟩ := polyhedral_abs_sum_two_planes F hsep
  obtain ⟨a, ha⟩ := hline (W s) (hW s hs)
  have hn : ‖W s‖ = |a| := by rw [ha, norm_smul, Real.norm_eq_abs, hu, mul_one]
  have hval : (∑ k, |F k (W s)|) = |a| * ∑ k, |F k u| := by
    simp [ha, smul_eq_mul, abs_mul, Finset.mul_sum]
  have gap := hgap s hs
  rw [hn, hval] at gap
  let A := {r : ℝ | ∃ x : Space, ‖x‖ = 1 ∧ r = shadowArea K x}
  have hA : A.Nonempty := ⟨shadowArea K u, u, hu, rfl⟩
  have hbound : (∑ k, |F k u|) ≤ minShadowArea K := by
    change (∑ k, |F k u|) ≤ sInf A
    refine le_csInf hA ?_
    rintro r ⟨x, hx, rfl⟩
    exact (hmin x hx).trans (hlower x hx)
  have hc (i : Fin m) : Continuous (projection (axis i)) := by
    unfold projection
    fun_prop
  let c : Fin m → Cylinder := fun i =>
    { axis := axis i
      base := projection (axis i) '' S i
      unit_axis := haxis i
      perpendicular := by
        rintro _ ⟨y, _, rfl⟩
        simp [projection, inner_sub_right, real_inner_smul_right, haxis i]
      measurable := ((hS i).image (hc i)).isClosed.measurableSet
      finite_area := hfin i }
  have cover : Covers K c := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hz)
    exact ⟨i, projection (axis i) z, ⟨z, hi, rfl⟩, inner ℝ (axis i) z,
      (sub_add_cancel _ _).symm⟩
  intro hP
  have h := hP K hK m c cover
  change minShadowArea K / 2 ≤ ∑ i, shadowArea (S i) (axis i) at h
  have hcost : (∑ k, |F k u|) ≤ 2 * ∑ i, shadowArea (S i) (axis i) := by
    linarith only [hbound, h]
  nlinarith only [gap, mul_le_mul_of_nonneg_left hcost (abs_nonneg a)]

theorem polyhedral_support_patches_shadow_lower
    {n : ℕ} (K : Set Space) (D : Fin n → Set Space)
    (hcompact : ∀ i, IsCompact (D i))
    (hsub : ∀ i, D i ⊆ K)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (F : Fin n → Space →ₗ[ℝ] ℝ) (b : Fin n → ℝ)
    (hsupport : ∀ i, ∀ y ∈ K, F i y ≤ b i)
    (hface : ∀ i, ∀ x ∈ D i, F i x = b i)
    (u : Space)
    (hfin : Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≠ ⊤)
    (hprice : ∀ i, 2 * |F i u| ≤ shadowArea (D i) u) :
    (∑ i, |F i u|) ≤ shadowArea K u := by
  classical
  let B (i : Fin n) := projection u '' D i
  let μ : Measure Space := Measure.euclideanHausdorffMeasure 2
  have hc : Continuous (projection u) := by unfold projection; fun_prop
  have hmeas (i : Fin n) : MeasurableSet (B i) :=
    ((hcompact i).image hc).isClosed.measurableSet
  have sep (i j : Fin n) (hne : i ≠ j)
      (hs : (0 < F i u ∧ 0 < F j u) ∨ (F i u < 0 ∧ F j u < 0)) :
      Disjoint (B i) (B j) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have H : projection u x = projection u y := hxz.trans hyz.symm
    let d := inner ℝ u x - inner ℝ u y
    have hxy : x = y + d • u := by
      calc
        x = projection u x + (inner ℝ u x) • u := (sub_add_cancel _ _).symm
        _ = projection u y + (inner ℝ u x) • u := by rw [H]
        _ = y + d • u := by simp only [projection, d, sub_smul]; abel
    have he (k : Fin n) : F k x = F k y + d * F k u := by
      calc
        F k x = F k (y + d • u) := congrArg (F k) hxy
        _ = _ := by simp [smul_eq_mul]
    have hi : 0 ≤ d * F i u := by
      linarith only [he i, hface i x hx, hsupport i y (hsub j hy)]
    have hj : d * F j u ≤ 0 := by
      linarith only [he j, hface j y hy, hsupport j x (hsub i hx)]
    have hd : d = 0 := by
      rcases lt_trichotomy d 0 with h | h | h
      · rcases hs with hs | hs
        · exact ((not_lt_of_ge hi) (mul_neg_of_neg_of_pos h hs.1)).elim
        · exact ((not_lt_of_ge hj) (mul_pos_of_neg_of_neg h hs.2)).elim
      · exact h
      · rcases hs with hs | hs
        · exact ((not_lt_of_ge hj) (mul_pos h hs.2)).elim
        · exact ((not_lt_of_ge hi) (mul_neg_of_pos_of_neg h hs.1)).elim
    have heq : x = y := by simpa only [hd, zero_smul, add_zero] using hxy
    exact Set.disjoint_left.mp (hdis hne) (heq ▸ hx) hy
  have group (sel : Fin n → Prop)
      (hsel : ∀ i j, i ≠ j → sel i → sel j → Disjoint (B i) (B j)) :
      (∑ i, if sel i then 2 * |F i u| else 0) ≤ shadowArea K u := by
    let T (i : Fin n) := if sel i then B i else ∅
    have hT (i : Fin n) : T i ⊆ projection u '' K := by
      by_cases hi : sel i
      · dsimp only [T]
        rw [if_pos hi]
        exact Set.image_mono (hsub i)
      · simp [T, hi]
    have hTm (i : Fin n) : MeasurableSet (T i) := by
      by_cases hi : sel i
      · simpa only [T, if_pos hi] using hmeas i
      · simp [T, hi]
    have hTd : Pairwise fun i j => Disjoint (T i) (T j) := by
      intro i j hij
      by_cases hi : sel i <;> by_cases hj : sel j
      · simpa only [T, if_pos hi, if_pos hj] using hsel i j hij hi hj
      all_goals simp [T, hi, hj]
    have hTf (i : Fin n) : μ (T i) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (hT i))
    have hpoint (i : Fin n) : (if sel i then 2 * |F i u| else 0) ≤ (μ (T i)).toReal := by
      by_cases hi : sel i
      · simpa only [T, if_pos hi, μ, B, shadowArea, area] using hprice i
      · simp [T, hi]
    have he : ENNReal.ofReal (∑ i, (μ (T i)).toReal) = ∑ i, μ (T i) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hTf i)
      · exact fun i _ => ENNReal.toReal_nonneg
    calc
      _ ≤ ∑ i, (μ (T i)).toReal := Finset.sum_le_sum fun i _ => hpoint i
      _ = (∑ i, μ (T i)).toReal := by
        rw [← he, ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))]
      _ = (μ (⋃ i, T i)).toReal := by rw [measure_iUnion hTd hTm, tsum_fintype]
      _ ≤ shadowArea K u := ENNReal.toReal_mono hfin (measure_mono (Set.iUnion_subset hT))
  have hp := group (fun i => 0 < F i u) (fun i j hij hi hj => sep i j hij (.inl ⟨hi,hj⟩))
  have hm := group (fun i => F i u < 0) (fun i j hij hi hj => sep i j hij (.inr ⟨hi,hj⟩))
  have hsum :
      (∑ i, if 0 < F i u then 2 * |F i u| else 0) +
        (∑ i, if F i u < 0 then 2 * |F i u| else 0) = 2 * ∑ i, |F i u| := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (F i u) 0 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  linarith only [hp, hm, hsum]

theorem polyhedral_shadow_front_faces
    {n : ℕ} (K : Set Space) (hK : IsCompact K)
    (F : Fin n → Space →ₗ[ℝ] ℝ) (b : Fin n → ℝ)
    (hdesc : ∀ x : Space, x ∈ K ↔ ∀ i, F i x ≤ b i)
    (u : Space) (hu : ‖u‖ = 1) :
    projection u '' K =
      ⋃ i : Fin n, if 0 < F i u then projection u '' (K ∩ {x | F i x = b i}) else ∅ := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hpos : ∃ i, 0 < F i u := by
      by_contra! hn
      have hc : Continuous (fun y : Space => inner ℝ u y) := by fun_prop
      obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hc.continuousOn
      have hnext : p + u ∈ K := (hdesc _).2 fun i => by
        rw [map_add]
        linarith only [(hdesc p).1 hp i, hn i]
      have hh := (isMaxOn_iff.mp hmax) (p + u) hnext
      change inner ℝ u (p + u) ≤ inner ℝ u p at hh
      rw [inner_add_right, real_inner_self_eq_norm_sq, hu, one_pow] at hh
      linarith only [hh]
    let J := Finset.univ.filter fun i : Fin n => 0 < F i u
    let t (i : Fin n) := (b i - F i x) / F i u
    have hJ : J.Nonempty := by
      obtain ⟨j, hj⟩ := hpos
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image J t hJ
    have hiu : 0 < F i u := (Finset.mem_filter.mp hi).2
    have ht : 0 ≤ t i := div_nonneg (sub_nonneg.mpr ((hdesc x).1 hx i)) hiu.le
    let y := x + t i • u
    have he (j : Fin n) : F j y = F j x + t i * F j u := by
      simp [y, smul_eq_mul]
    have hy : y ∈ K := (hdesc _).2 fun j => by
      rw [he]
      by_cases hj : 0 < F j u
      · have hab : t i ≤ (b j - F j x) / F j u :=
          hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        linarith only [(le_div_iff₀ hj).mp hab]
      · linarith only [(hdesc x).1 hx j, mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hj)]
    have hyface : F i y = b i := by
      rw [he]
      dsimp only [t]
      rw [div_mul_cancel₀ _ hiu.ne']
      ring
    have hyproj : projection u y = projection u x := by
      simp only [y, projection, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, one_mul, add_smul] <;> abel
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [if_pos hiu]
    exact ⟨y, ⟨hy, hyface⟩, hyproj⟩
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    by_cases hp : 0 < F i u
    · rw [if_pos hp] at hi
      obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hi
      exact ⟨x, hx, rfl⟩
    · rw [if_neg hp] at hi
      exact False.elim hi
```
