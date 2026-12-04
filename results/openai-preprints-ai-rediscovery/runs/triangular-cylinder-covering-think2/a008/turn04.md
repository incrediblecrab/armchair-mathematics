```lean
theorem axial_shadow_price_of_quadratic_chords
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ]
    (K : Set (E × ℝ)) (hK : IsCompact K) (hc : Convex ℝ K)
    (L : ℝ) (hL : 0 < L)
    (hmax : ∀ (y : E) (a b : ℝ), (y,a) ∈ K → (y,b) ∈ K → b-a ≤ L)
    (hshadow : ∀ t ∈ Icc (0 : ℝ) L,
      μ {y : E | ∃ a : ℝ, (y,a) ∈ K ∧ (y,a+t) ∈ K} =
        μ (Prod.fst '' K) * ENNReal.ofReal ((1-t/L)^2)) :
    (μ.prod volume) K = μ (Prod.fst '' K) * ENNReal.ofReal (L/3) := by
  classical
  let Z : Set (E × ℝ) :=
    {p | 0 ≤ p.2 ∧ ∃ a : ℝ, (p.1,a) ∈ K ∧ (p.1,a+p.2) ∈ K}
  have hZ : IsCompact Z := by
    let A : Set ((E × ℝ) × (E × ℝ)) :=
      {w | w.1.1 = w.2.1 ∧ w.1.2 ≤ w.2.2}
    let f : ((E × ℝ) × (E × ℝ)) → E × ℝ :=
      fun w => (w.1.1, w.2.2-w.1.2)
    have h₁ : IsClosed {w : (E × ℝ) × (E × ℝ) | w.1.1 = w.2.1} :=
      isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
    have h₂ : IsClosed {w : (E × ℝ) × (E × ℝ) | w.1.2 ≤ w.2.2} :=
      isClosed_le (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)
    have hA : IsClosed A := h₁.inter h₂
    have he : f '' ((K ×ˢ K) ∩ A) = Z := by
      apply Subset.antisymm
      · rintro _ ⟨⟨⟨x,a⟩,⟨y,b⟩⟩, ⟨⟨ha,hb⟩,hh⟩, rfl⟩
        change x = y ∧ a ≤ b at hh
        obtain ⟨rfl, hab⟩ := hh
        exact ⟨sub_nonneg.mpr hab, a, ha, by simpa [f] using hb⟩
      · rintro ⟨y,t⟩ ⟨ht,a,ha,hb⟩
        refine ⟨((y,a),(y,a+t)), ⟨⟨ha,hb⟩,rfl,?_⟩, ?_⟩
        · change a ≤ a+t
          change 0 ≤ t at ht
          linarith
        · simp [f]
    rw [← he]
    exact ((hK.prod hK).inter_right hA).image (by dsimp [f]; fun_prop)
  have hvert (y : E) :
      volume (Prod.mk y ⁻¹' Z) = volume (Prod.mk y ⁻¹' K) := by
    let C : Set ℝ := Prod.mk y ⁻¹' K
    have hmem (t : ℝ) : t ∈ C ↔ (y,t) ∈ K := Iff.rfl
    by_cases hn : C.Nonempty
    · have hcomp : IsCompact C := by
        have he : Prod.snd '' (K ∩ {p : E × ℝ | p.1 = y}) = C := by
          apply Subset.antisymm
          · rintro _ ⟨⟨x,t⟩,⟨hk,hx⟩,rfl⟩
            change x = y at hx
            change (y,t) ∈ K
            rwa [← hx]
          · intro t ht
            exact ⟨(y,t),⟨ht,rfl⟩,rfl⟩
        rw [← he]
        exact (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image
          continuous_snd
      obtain ⟨a, ha, hlo⟩ := hcomp.exists_isMinOn hn
        (continuousOn_id : ContinuousOn id C)
      obtain ⟨b, hb, hhi⟩ := hcomp.exists_isMaxOn hn
        (continuousOn_id : ContinuousOn id C)
      have lo (t : ℝ) (ht : t ∈ C) : a ≤ t := by
        first | exact hlo ht | exact hlo t ht | exact (isMinOn_iff.mp hlo) t ht
      have hi (t : ℝ) (ht : t ∈ C) : t ≤ b := by
        first | exact hhi ht | exact hhi t ht | exact (isMaxOn_iff.mp hhi) t ht
      have hconv : Convex ℝ C := by
        intro s hs t ht α β hα hβ hab
        have H := hc ((hmem s).mp hs) ((hmem t).mp ht) hα hβ hab
        change (α • y + β • y, α • s + β • t) ∈ K at H
        rwa [← add_smul, hab, one_smul] at H
      have he : C = Icc a b := by
        apply Subset.antisymm
        · intro t ht
          exact ⟨lo t ht, hi t ht⟩
        · exact hconv.ordConnected.out ha hb
      have hmm (t : ℝ) : (y,t) ∈ K ↔ t ∈ Icc a b := by
        rw [← hmem t, he]
      have hgap : Prod.mk y ⁻¹' Z = Icc 0 (b-a) := by
        ext t
        constructor
        · rintro ⟨ht,s,hs,hst⟩
          refine ⟨ht, ?_⟩
          have h₁ := ((hmm s).mp hs).1
          have h₂ := ((hmm (s+t)).mp hst).2
          linarith
        · rintro ⟨ht,ht'⟩
          exact ⟨ht, a, (hmem a).mp ha, (hmm (a+t)).mpr ⟨by linarith, by linarith⟩⟩
      change volume (Prod.mk y ⁻¹' Z) = volume C
      rw [hgap, he, Real.volume_Icc, Real.volume_Icc, sub_zero]
    · have he : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      have hgap : Prod.mk y ⁻¹' Z = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro t ⟨_,s,hs,_⟩
        exact hn ⟨s,(hmem _).mpr hs⟩
      change volume (Prod.mk y ⁻¹' Z) = volume C
      rw [hgap, he]
  let g : ℝ → ℝ := fun t => (1-t/L)^2
  have hhor (t : ℝ) :
      μ ((fun y : E => (y,t)) ⁻¹' Z) =
        (Icc (0 : ℝ) L).indicator
          (fun s => μ (Prod.fst '' K) * ENNReal.ofReal (g s)) t := by
    by_cases ht : t ∈ Icc (0 : ℝ) L
    · rw [indicator_of_mem ht, ← hshadow t ht]
      congr 1
      ext y
      change (0 ≤ t ∧ _) ↔ _
      exact and_iff_right ht.1
    · rw [indicator_of_notMem ht]
      have he : (fun y : E => (y,t)) ⁻¹' Z = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro y ⟨hn,s,hs,hst⟩
        have hh := hmax y s (s+t) hs hst
        exact ht ⟨hn, by linarith⟩
      simp [he]
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgi : IntegrableOn g (Icc 0 L) volume := hg.continuousOn.integrableOn_Icc
  have hint : (∫ t in Icc 0 L, g t) = L/3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    calc
      _ = ∫ t : ℝ in 0..L, (1 - (2/L)*t^1 + (1/L^2)*t^2) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp [g]
        ring
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
          [intervalIntegral.integral_add, intervalIntegral.integral_sub,
           intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
           integral_pow, smul_eq_mul]
        field_simp [hL.ne'] <;> ring
  have hmg : Measurable (fun t : ℝ => ENNReal.ofReal (g t)) :=
    ENNReal.measurable_ofReal.comp hg.measurable
  have hn : ∀ᵐ t ∂volume.restrict (Icc 0 L), 0 ≤ g t :=
    Filter.Eventually.of_forall fun t => sq_nonneg (1-t/L)
  have hi : ENNReal.ofReal (∫ t in Icc 0 L, g t) =
      ∫⁻ t in Icc 0 L, ENNReal.ofReal (g t) :=
    ofReal_integral_eq_lintegral_ofReal hgi hn
  calc
    (μ.prod volume) K = ∫⁻ y, volume (Prod.mk y ⁻¹' K) ∂μ :=
      Measure.prod_apply hK.isClosed.measurableSet
    _ = ∫⁻ y, volume (Prod.mk y ⁻¹' Z) ∂μ := lintegral_congr fun y => (hvert y).symm
    _ = (μ.prod volume) Z := (Measure.prod_apply hZ.isClosed.measurableSet).symm
    _ = ∫⁻ t : ℝ, μ ((fun y : E => (y,t)) ⁻¹' Z) := by
      first | exact Measure.prod_apply_symm hZ.isClosed.measurableSet | exact?
    _ = ∫⁻ t : ℝ, (Icc (0 : ℝ) L).indicator
        (fun s => μ (Prod.fst '' K) * ENNReal.ofReal (g s)) t :=
      lintegral_congr hhor
    _ = ∫⁻ t in Icc 0 L, μ (Prod.fst '' K) * ENNReal.ofReal (g t) := by
      rw [lintegral_indicator measurableSet_Icc]
    _ = μ (Prod.fst '' K) * (∫⁻ t in Icc 0 L, ENNReal.ofReal (g t)) :=
      lintegral_const_mul _ hmg
    _ = _ := by rw [← hi, hint]

/-- In a tetrahedral chart, a vertical chord between disjoint barycentric
supports determines every chord-level shadow, including the last one at `L`.
Thus quadratic area scaling in the horizontal chart suffices for the price
formula; no tetrahedral slice-area assumption is needed. -/
theorem tetra_axial_chord_formula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : (Fin 4 → ℝ) →ₗ[ℝ] E × ℝ)
    (hcoord : ∀ v w : Fin 4 → ℝ, (∑ i, v i) = 1 → (∑ i, w i) = 1 →
      F v = F w → v = w)
    (a b : Fin 4 → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (has : (∑ j, a j) = 1) (hbs : (∑ j, b j) = 1)
    (hab : ∀ j, a j = 0 ∨ b j = 0)
    (L : ℝ) (hL : 0 < L) (hdir : F (b-a) = (0,L)) :
    let Δ : Set (Fin 4 → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1}
    let K := F '' Δ
    (∀ t ∈ Icc (0 : ℝ) L,
      {y : E | ∃ r : ℝ, (y,r) ∈ K ∧ (y,r+t) ∈ K} =
        (fun z : E => (t/L) • (F a).1 + (1-t/L) • z) '' (Prod.fst '' K)) ∧
    ∀ (μ : Measure E) [SigmaFinite μ], IsCompact K → Convex ℝ K →
      (∀ (c : E) (r : ℝ) (S : Set E), 0 ≤ r →
        μ ((fun z : E => c + r • z) '' S) = μ S * ENNReal.ofReal (r^2)) →
      (μ.prod volume) K = μ (Prod.fst '' K) * ENNReal.ofReal (L/3) := by
  classical
  intro Δ K
  have residual (y : E) (r t : ℝ) (hr : (y,r) ∈ K) (hrt : (y,r+t) ∈ K) :
      ∃ x ∈ Δ, F x = (y,r) ∧ ∀ j, (t/L)*a j ≤ x j := by
    obtain ⟨x,hx,hFx⟩ := hr
    obtain ⟨x',hx',hFx'⟩ := hrt
    let s := t/L
    have hsum : (∑ j, (x + s • (b-a)) j) = 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hx.2, hbs, has, sub_self, mul_zero, add_zero]
    have he : x + s • (b-a) = x' := by
      apply hcoord _ _ hsum hx'.2
      rw [map_add, map_smul, hdir, hFx, hFx']
      apply Prod.ext
      · change y + s • (0 : E) = y
        simp
      · change r + s * L = r+t
        rw [show s*L = t from div_mul_cancel₀ _ hL.ne']
    refine ⟨x,hx,hFx,fun j => ?_⟩
    rcases hab j with h | h
    · simpa only [h, mul_zero] using hx.1 j
    · have hj : 0 ≤ (x + s • (b-a)) j := by rw [he]; exact hx'.1 j
      change 0 ≤ x j + s*(b j-a j) at hj
      change s*a j ≤ x j
      rw [h] at hj
      nlinarith only [hj]
  have hom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      {y : E | ∃ r : ℝ, (y,r) ∈ K ∧ (y,r+t) ∈ K} =
        (fun z : E => (t/L) • (F a).1 + (1-t/L) • z) '' (Prod.fst '' K) := by
    let s := t/L
    have hs₀ : 0 ≤ s := div_nonneg ht.1 hL.le
    have hs₁ : s ≤ 1 := (div_le_one hL).mpr ht.2
    have mix (q x : Fin 4 → ℝ) (hq : q ∈ Δ) (hx : x ∈ Δ) :
        s • q + (1-s) • x ∈ Δ := by
      refine ⟨fun j => add_nonneg (mul_nonneg hs₀ (hq.1 j))
        (mul_nonneg (sub_nonneg.mpr hs₁) (hx.1 j)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, hx.2, mul_one]
      ring
    ext y
    constructor
    · rintro ⟨r,hr,hrt⟩
      obtain ⟨x,hx,hFx,hlo⟩ := residual y r t hr hrt
      let R := x - s • a
      have hR (j : Fin 4) : 0 ≤ R j := sub_nonneg.mpr (hlo j)
      have hsumR : (∑ j, R j) = 1-s := by
        simp only [R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2, has, mul_one]
      have hrep : ∃ q ∈ Δ, (1-s) • q = R := by
        by_cases hz : 1-s = 0
        · refine ⟨a, ⟨ha,has⟩, ?_⟩
          rw [hz, zero_smul]
          funext j
          change 0 = R j
          have H : R j ≤ ∑ k, R k :=
            Finset.single_le_sum (f := R) (fun k _ => hR k) (Finset.mem_univ j)
          rw [hsumR, hz] at H
          exact le_antisymm (hR j) H
        · refine ⟨(1-s)⁻¹ • R, ⟨?_,?_⟩, ?_⟩
          · intro j
            exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hs₁)) (hR j)
          · change (∑ j, (1-s)⁻¹ * R j) = 1
            rw [← Finset.mul_sum, hsumR, inv_mul_cancel₀ hz]
          · rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
      obtain ⟨q,hq,hqr⟩ := hrep
      have rep : s • a + (1-s) • q = x := by
        rw [hqr]
        dsimp only [R]
        abel
      refine ⟨(F q).1, ⟨F q, ⟨q,hq,rfl⟩,rfl⟩, ?_⟩
      have H := congrArg F rep
      simp only [map_add, map_smul, hFx] at H
      exact congrArg Prod.fst H
    · rintro ⟨_, ⟨_, ⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      let V := s • a + (1-s) • x
      let W := s • b + (1-s) • x
      have hrel : W = V + s • (b-a) := by
        dsimp only [V,W]
        rw [smul_sub]
        abel
      have hfv : (F V).1 = s • (F a).1 + (1-s) • (F x).1 := by
        simp only [V, map_add, map_smul] <;> rfl
      have hstep : s • ((0 : E),L) = ((0 : E),t) := by
        apply Prod.ext
        · change s • (0 : E) = 0
          exact smul_zero _
        · exact div_mul_cancel₀ _ hL.ne'
      refine ⟨(F V).2, ⟨V, mix a x ⟨ha,has⟩ hx, Prod.ext hfv rfl⟩, ?_⟩
      refine ⟨W, mix b x ⟨hb,hbs⟩ hx, ?_⟩
      rw [hrel, map_add, map_smul, hdir, hstep]
      apply Prod.ext
      · change (F V).1 + 0 = _
        simpa only [add_zero] using hfv
      · rfl
  refine ⟨hom, ?_⟩
  intro μ hσ hK hc hscale
  apply axial_shadow_price_of_quadratic_chords μ K hK hc L hL
  · intro y r v hr hv
    have hv' : (y,r+(v-r)) ∈ K := by rwa [show r+(v-r)=v by ring]
    obtain ⟨x,hx,_,hlo⟩ := residual y r (v-r) hr hv'
    have HH := Finset.sum_le_sum (s := Finset.univ) fun j _ => hlo j
    rw [← Finset.mul_sum, has, mul_one, hx.2] at HH
    exact (div_le_one hL).mp HH
  · intro t ht
    calc
      _ = μ ((fun z : E => (t/L) • (F a).1 + (1-t/L) • z) '' (Prod.fst '' K)) :=
        congrArg (fun S : Set E => μ S) (hom t ht)
      _ = _ := hscale _ _ _ (sub_nonneg.mpr ((div_le_one hL).mpr ht.2))
```
