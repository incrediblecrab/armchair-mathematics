```lean
private def contactWedge (k a b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ k*p.1 ≤ p.2 ∧ a*p.2 + b*p.1 ≤ 1}

private theorem contactWedge_measurable (k a b : ℝ) :
    MeasurableSet (contactWedge k a b) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le (measurable_const.mul measurable_fst) measurable_snd).inter
    (measurableSet_le ((measurable_const.mul measurable_snd).add
      (measurable_const.mul measurable_fst)) measurable_const))

private theorem contactWedge_volume (k a b : ℝ) (hk : 0 < k) (ha : 0 < a)
    (hb : 0 ≤ b) :
    ((volume : Measure ℝ).prod volume) (contactWedge k a b) =
      ENNReal.ofReal (1/(2*(a*(a*k+b)))) := by
  let c := a*k+b
  let h := 1/c
  have hc : 0 < c := add_pos_of_pos_of_nonneg (mul_pos ha hk) hb
  have hh : 0 < h := one_div_pos.mpr hc
  let f (x : ℝ) := 1/a - (c/a)*x^1
  have hf (x : ℝ) : (1-b*x)/a-k*x = f x := by
    dsimp only [f, c]
    field_simp [ha.ne'] <;> ring
  have hrange (x y : ℝ) (hx : k*x ≤ y) (hy : a*y+b*x ≤ 1) : x ≤ h := by
    apply (le_div_iff₀ hc).2
    dsimp only [c]
    linarith only [hy, mul_le_mul_of_nonneg_left hx ha.le]
  have hfiber (x : ℝ) :
      volume (Prod.mk x ⁻¹' contactWedge k a b) =
        (Icc 0 h).indicator (fun z => ENNReal.ofReal (f z)) x := by
    by_cases hx : x ∈ Icc 0 h
    · have he : Prod.mk x ⁻¹' contactWedge k a b = Icc (k*x) ((1-b*x)/a) := by
        ext y
        change (0 ≤ x ∧ k*x ≤ y ∧ a*y+b*x ≤ 1) ↔ k*x ≤ y ∧ y ≤ (1-b*x)/a
        constructor
        · rintro ⟨_, h₁, h₂⟩
          exact ⟨h₁, (le_div_iff₀ ha).2 (by linarith only [h₂])⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨hx.1, h₁, by linarith only [(le_div_iff₀ ha).1 h₂]⟩
      rw [he, Real.volume_Icc, hf, indicator_of_mem hx]
    · have he : Prod.mk x ⁻¹' contactWedge k a b = ∅ := by
        ext y
        constructor
        · intro hy
          change 0 ≤ x ∧ k*x ≤ y ∧ a*y+b*x ≤ 1 at hy
          exact (hx ⟨hy.1, hrange x y hy.2.1 hy.2.2⟩).elim
        · intro hy
          exact hy.elim
      rw [he, measure_empty, indicator_of_notMem hx]
  have hfc : Continuous f := by unfold f; fun_prop
  have hfi : Integrable f (volume.restrict (Icc 0 h)) :=
    hfc.continuousOn.integrableOn_Icc
  have hnn : ∀ᵐ x ∂volume.restrict (Icc 0 h), 0 ≤ f x := by
    have hm : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 h), x ∈ Icc 0 h :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hm] with x hx
    rw [← hf]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ ha).2
    have H := (le_div_iff₀ hc).1 (show x ≤ 1/c from hx.2)
    dsimp only [c] at H
    linarith only [H]
  have hint : (∫ x : ℝ in 0..h, f x) = 1/(2*(a*c)) := by
    dsimp only [f]
    simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
      [intervalIntegral.integral_sub, intervalIntegral.integral_const,
       intervalIntegral.integral_const_mul, smul_eq_mul, integral_pow]
    dsimp only [h]
    field_simp [ha.ne', hc.ne'] <;> ring
  rw [Measure.prod_apply (contactWedge_measurable k a b)]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hfi hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hh.le, hint]

private theorem contactFold_volume (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    let μ := (volume : Measure ℝ).prod volume
    μ ((fun p : ℝ × ℝ => (|p.1|, |p.2|)) ⁻¹' S) ≤ 4 * μ S := by
  intro μ
  let X : ℝ × ℝ → ℝ × ℝ := Prod.map Neg.neg id
  let Y : ℝ × ℝ → ℝ × ℝ := Prod.map id Neg.neg
  have hn : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := by
    first | exact Measure.measurePreserving_neg volume | exact measurePreserving_neg _ | exact?
  have hi : MeasurePreserving (id : ℝ → ℝ) volume volume := by
    first | exact MeasurePreserving.id _ | exact MeasurePreserving.id | exact?
  have hX : MeasurePreserving X μ μ := by
    first | exact hn.prod hi | exact hn.prodMap hi | dsimp only [X, μ]; exact?
  have hY : MeasurePreserving Y μ μ := by
    first | exact hi.prod hn | exact hi.prodMap hn | dsimp only [Y, μ]; exact?
  have pre (g : ℝ × ℝ → ℝ × ℝ) (hg : MeasurePreserving g μ μ)
      (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) : μ (g ⁻¹' T) = μ T := by
    calc
      _ = Measure.map g μ T := (Measure.map_apply hg.measurable hT).symm
      _ = _ := by rw [hg.map_eq]
  let A := S ∪ X ⁻¹' S
  have hmA : MeasurableSet A := hS.union (hX.measurable hS)
  have hcA : μ A ≤ μ S + μ S := by
    calc
      _ ≤ μ S + μ (X ⁻¹' S) := measure_union_le _ _
      _ = _ := by rw [pre X hX S hS]
  have hsub : (fun p : ℝ × ℝ => (|p.1|, |p.2|)) ⁻¹' S ⊆ A ∪ Y ⁻¹' A := by
    rintro ⟨x,y⟩ hxy
    change (|x|, |y|) ∈ S at hxy
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact Or.inl (Or.inl (by simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using hxy))
    · exact Or.inr (Or.inl (by simpa only [abs_of_nonneg hx, abs_of_nonpos hy] using hxy))
    · exact Or.inl (Or.inr (by simpa only [abs_of_nonpos hx, abs_of_nonneg hy] using hxy))
    · exact Or.inr (Or.inr (by simpa only [abs_of_nonpos hx, abs_of_nonpos hy] using hxy))
  calc
    _ ≤ μ (A ∪ Y ⁻¹' A) := measure_mono hsub
    _ ≤ μ A + μ (Y ⁻¹' A) := measure_union_le _ _
    _ = μ A + μ A := by rw [pre Y hY A hmA]
    _ ≤ (μ S + μ S) + (μ S + μ S) := add_le_add hcA hcA
    _ = 4 * μ S := by ring

/-- Two contact facets of a maximal diagonal ellipse with semiaxes `r,s`
bound the actual planar Lebesgue area by `4*r*s`. No measurability of the
enclosed shadow is needed. The sectors meet along `|y| = (s/r)*|x|`. -/
theorem diagonal_contact_section_volume
    (S : Set (ℝ × ℝ)) (r s a b c d : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 ≤ d)
    (h₁ : (a*s)^2 + (b*r)^2 = 1) (h₂ : b*r ≤ a*s)
    (h₃ : (c*r)^2 + (d*s)^2 = 1) (h₄ : d*s ≤ c*r)
    (hS : ∀ p ∈ S, a*|p.2| + b*|p.1| ≤ 1 ∧ c*|p.1| + d*|p.2| ≤ 1) :
    ((volume : Measure ℝ).prod volume) S ≤ ENNReal.ofReal (4*(r*s)) := by
  let μ := (volume : Measure ℝ).prod volume
  let T := contactWedge (s/r) a b
  let U := contactWedge (r/s) c d
  let Q := T ∪ Prod.swap ⁻¹' U
  have hmT : MeasurableSet T := contactWedge_measurable _ _ _
  have hmU : MeasurableSet U := contactWedge_measurable _ _ _
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) μ μ := by
    first | exact measurePreserving_swap | exact measurePreserving_swap _ _
          | exact Measure.measurePreserving_swap | dsimp only [μ]; exact?
  have hmQ : MeasurableSet Q := hmT.union (hsw.measurable hmU)
  have hcost (R W A B : ℝ) (hR : 0 < R) (hW : 0 < W) (hA : 0 < A) (hB : 0 ≤ B)
      (he : (A*W)^2+(B*R)^2=1) (hle : B*R ≤ A*W) :
      μ (contactWedge (W/R) A B) ≤ ENNReal.ofReal (R*W/2) := by
    rw [show μ = (volume : Measure ℝ).prod volume from rfl,
      contactWedge_volume _ _ _ (div_pos hW hR) hA hB]
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 < 2*(A*(A*(W/R)+B)) := by positivity
    apply (div_le_iff₀ hp).2
    have H : 1 ≤ (A*W)*(A*W+B*R) := by
      nlinarith only [he, mul_nonneg (mul_nonneg hB hR.le) (sub_nonneg.mpr hle)]
    calc
      _ ≤ _ := H
      _ = (R*W/2)*(2*(A*(A*(W/R)+B))) := by field_simp [hR.ne'] <;> ring
  have hQ : μ Q ≤ ENNReal.ofReal (r*s) := by
    have he : μ (Prod.swap ⁻¹' U) = μ U := by
      calc
        _ = Measure.map Prod.swap μ U := (Measure.map_apply hsw.measurable hmU).symm
        _ = _ := by rw [hsw.map_eq]
    calc
      _ ≤ μ T + μ (Prod.swap ⁻¹' U) := measure_union_le _ _
      _ = μ T + μ U := by rw [he]
      _ ≤ ENNReal.ofReal (r*s/2) + ENNReal.ofReal (s*r/2) :=
        add_le_add (hcost r s a b hr hs ha hb h₁ h₂) (hcost s r c d hs hr hc hd h₃ h₄)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hsub : S ⊆ (fun p : ℝ × ℝ => (|p.1|, |p.2|)) ⁻¹' Q := by
    intro p hp
    obtain ⟨hA,hC⟩ := hS p hp
    by_cases H : (s/r)*|p.1| ≤ |p.2|
    · exact Or.inl ⟨abs_nonneg _, H, hA⟩
    · have H' := (lt_of_not_ge H).le
      have hx : (r/s)*|p.2| ≤ |p.1| := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hs]
        rw [div_mul_eq_mul_div, le_div_iff₀ hr] at H'
        linarith only [H']
      exact Or.inr ⟨abs_nonneg _, hx, hC⟩
  calc
    μ S ≤ _ := measure_mono hsub
    _ ≤ 4 * μ Q := contactFold_volume Q hmQ
    _ ≤ 4 * ENNReal.ofReal (r*s) := mul_le_mul_of_nonneg_left hQ (zero_le _)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
```
