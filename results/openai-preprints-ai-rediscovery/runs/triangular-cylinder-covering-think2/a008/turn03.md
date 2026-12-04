```lean
/-- A shadow-price computation in an axial chart. If the area of the
horizontal locations admitting a chord of height `t` is quadratic in `t`,
then the full shadow area times `L / 3` is the body's volume. The measure
on the horizontal chart need not be normalized. -/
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
    have hA : IsClosed A :=
      (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))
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
            simpa only [← hx] using hk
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
        apply Subset.antisymm (fun t ht => ⟨lo t ht, hi t ht⟩)
        exact hconv.ordConnected.out ha hb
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
    _ = _ := by
      rw [lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hg.measurable),
        ← ofReal_integral_eq_lintegral_ofReal hgi
          (Filter.Eventually.of_forall (fun t => sq_nonneg (1-t/L))), hint]
```
