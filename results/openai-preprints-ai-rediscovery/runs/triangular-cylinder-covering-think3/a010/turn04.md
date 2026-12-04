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
    have hi : c^2 * c⁻¹^2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hc.ne', one_pow]
    dsimp only [f]
    simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
      [intervalIntegral.integral_sub, intervalIntegral.integral_const,
       intervalIntegral.integral_const_mul, smul_eq_mul, integral_pow]
    dsimp only [h]
    field_simp [ha.ne', hc.ne'] <;> ring_nf <;> nlinarith only [hi]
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
    · refine Or.inl (Or.inl ?_)
      change (x,y) ∈ S
      simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using hxy
    · refine Or.inr (Or.inl ?_)
      change (x,-y) ∈ S
      simpa only [abs_of_nonneg hx, abs_of_nonpos hy] using hxy
    · refine Or.inl (Or.inr ?_)
      change (-x,y) ∈ S
      simpa only [abs_of_nonpos hx, abs_of_nonneg hy] using hxy
    · refine Or.inr (Or.inr ?_)
      change (-x,-y) ∈ S
      simpa only [abs_of_nonpos hx, abs_of_nonpos hy] using hxy
  calc
    _ ≤ μ (A ∪ Y ⁻¹' A) := measure_mono hsub
    _ ≤ μ A + μ (Y ⁻¹' A) := measure_union_le _ _
    _ = μ A + μ A := by rw [pre Y hY A hmA]
    _ ≤ (μ S + μ S) + (μ S + μ S) := add_le_add hcA hcA
    _ = 4 * μ S := by ring

theorem diagonal_contact_section_volume
    (S : Set (ℝ × ℝ)) (r s a b c d : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 ≤ d)
    (h₁ : (a*s)^2 + (b*r)^2 = 1) (h₂ : b*r ≤ a*s)
    (h₃ : (c*r)^2 + (d*s)^2 = 1) (h₄ : d*s ≤ c*r)
    (hS : ∀ p ∈ S, a*|p.2| + b*|p.1| ≤ 1 ∧ c*|p.1| + d*|p.2| ≤ 1) :
    ((volume : Measure ℝ).prod volume) S ≤ ENNReal.ofReal (4*(r*s)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let T := contactWedge (s/r) a b
  let U := contactWedge (r/s) c d
  let Q := T ∪ Prod.swap ⁻¹' U
  have hmT : MeasurableSet T := contactWedge_measurable _ _ _
  have hmU : MeasurableSet U := contactWedge_measurable _ _ _
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) μ μ := by
    dsimp only [μ]
    first | exact measurePreserving_swap | exact measurePreserving_swap _ _
          | exact Measure.measurePreserving_swap | exact Measure.measurePreserving_swap _ _
          | exact?
  have hmQ : MeasurableSet Q := hmT.union (hsw.measurable hmU)
  have hcost (R W A B : ℝ) (hR : 0 < R) (hW : 0 < W) (hA : 0 < A) (hB : 0 ≤ B)
      (he : (A*W)^2+(B*R)^2=1) (hle : B*R ≤ A*W) :
      μ (contactWedge (W/R) A B) ≤ ENNReal.ofReal (R*W/2) := by
    dsimp only [μ]
    rw [contactWedge_volume _ _ _ (div_pos hW hR) hA hB]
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
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ r*s/2) (by positivity : 0 ≤ s*r/2)]
        exact congrArg ENNReal.ofReal (by ring)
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
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)] <;> norm_num

private theorem contact_active {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfit : ∀ i, a i + b i ≤ 1)
    (hmax : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      (∀ i, a i*s + b i*t ≤ 1) → s*t ≤ 1) :
    ∃ i, a i + b i = 1 ∧ b i ≤ a i := by
  classical
  by_contra hno
  let gap (i : ι) := if a i + b i = 1 then b i - a i else 1 - (a i + b i)
  have hg (i : ι) : 0 < gap i := by
    dsimp only [gap]
    split_ifs with h
    · exact sub_pos.mpr (lt_of_not_ge fun H => hno ⟨i, h, H⟩)
    · exact sub_pos.mpr (lt_of_le_of_ne (hfit i) h)
  obtain ⟨δ, hδ, hδ₁, hall⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, δ ≤ gap i := by
    by_cases H : Nonempty ι
    · obtain ⟨k⟩ := H
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ gap ⟨k, Finset.mem_univ k⟩
      exact ⟨min 1 (gap j), lt_min zero_lt_one (hg j), min_le_left _ _,
        fun i => (min_le_right _ _).trans (hj i (Finset.mem_univ i))⟩
    · exact ⟨1, zero_lt_one, le_rfl, fun i => (H ⟨i⟩).elim⟩
  let u := δ/4
  have hu : 0 < u := by dsimp [u]; positivity
  have hus : 2*u ≤ δ := by dsimp [u]; linarith
  have hut : 0 < 1-2*u := by dsimp [u]; linarith
  have hfeas (i : ι) : a i*(1+u+2*u^2) + b i*(1-u) ≤ 1 := by
    have ha₁ : a i ≤ 1 := by linarith only [hfit i, hb i]
    have hs := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr ha₁)
    by_cases H : a i + b i = 1
    · have h : δ ≤ b i - a i := by simpa [gap, H] using hall i
      have hh := mul_nonneg hu.le (sub_nonneg.mpr (hus.trans h))
      nlinarith only [H, hh, hs]
    · have h : δ ≤ 1 - (a i + b i) := by simpa [gap, H] using hall i
      nlinarith only [h, hus, hs, mul_nonneg hu.le hut.le,
        mul_nonneg hu.le (sub_nonneg.mpr ha₁), mul_nonneg hu.le (hb i)]
  have H := hmax (1+u+2*u^2) (1-u) (by positivity) (by linarith only [hut]) hfeas
  nlinarith only [H, mul_pos (sq_pos_of_pos hu) hut]

/-- Restricting the three-dimensional trace certificate to a coordinate plane
bounds the plane's actual shadow area by six times the semiaxis product.
The shadow need not be measurable. -/
theorem diagonal_trace_section_volume {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hfit : ∀ k, (a k)^2*u + (b k)^2*v ≤ 1)
    (htrace : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (∀ k, (a k)^2*x + (b k)^2*y ≤ 1) → x/u + y/v ≤ 3)
    (S : Set (ℝ × ℝ)) (hS : ∀ p ∈ S, ∀ k, a k*|p.1| + b k*|p.2| ≤ 1) :
    ((volume : Measure ℝ).prod volume) S ≤ ENNReal.ofReal (6 * Real.sqrt (u*v)) := by
  classical
  let F := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∀ k, (a k)^2*p.1 + (b k)^2*p.2 ≤ 1}
  have hclosed : IsClosed F := by
    let C (k : ι) := {p : ℝ × ℝ | (a k)^2*p.1 + (b k)^2*p.2 ≤ 1}
    have hc (k : ι) : IsClosed (C k) := isClosed_le (by fun_prop) continuous_const
    have he : F = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | 0 ≤ p.2} ∩ ⋂ k, C k) := by
      ext z
      simp only [F, C, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [he]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter (isClosed_iInter hc))
  have hbox : IsCompact (Icc 0 (3*u) ×ˢ Icc 0 (3*v)) := isCompact_Icc.prod isCompact_Icc
  have hcompact : IsCompact F := by
    apply hbox.of_isClosed_subset hclosed
    intro z hz
    obtain ⟨hx, hy, hf⟩ := hz
    have H := htrace z.1 z.2 hx hy hf
    exact ⟨⟨hx, (div_le_iff₀ hu).1 (by linarith only [H, div_nonneg hy hv.le])⟩,
      ⟨hy, (div_le_iff₀ hv).1 (by linarith only [H, div_nonneg hx hu.le])⟩⟩
  have hmem : (u,v) ∈ F := ⟨hu.le, hv.le, hfit⟩
  have hcont : Continuous (fun z : ℝ × ℝ => z.1*z.2) := continuous_fst.mul continuous_snd
  obtain ⟨p, hp, hm⟩ := hcompact.exists_isMaxOn ⟨_, hmem⟩ hcont.continuousOn
  have hpos : 0 < p.1*p.2 := (mul_pos hu hv).trans_le (hm hmem)
  have hpx : 0 < p.1 := by
    by_contra! hn
    have he := le_antisymm hn hp.1
    simp [he] at hpos
  have hpy : 0 < p.2 := by
    by_contra! hn
    have he := le_antisymm hn hp.2.1
    simp [he] at hpos
  let r := Real.sqrt p.1
  let s := Real.sqrt p.2
  have hr : 0 < r := Real.sqrt_pos.mpr hpx
  have hs : 0 < s := Real.sqrt_pos.mpr hpy
  have hr₂ : r^2 = p.1 := Real.sq_sqrt hpx.le
  have hs₂ : s^2 = p.2 := Real.sq_sqrt hpy.le
  let A (k : ι) := (a k*r)^2
  let B (k : ι) := (b k*s)^2
  have hnorm (k : ι) : A k+B k ≤ 1 := by
    simpa only [A, B, mul_pow, hr₂, hs₂] using hp.2.2 k
  have hopt (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hf : ∀ k, A k*X+B k*Y ≤ 1) :
      X*Y ≤ 1 := by
    have hF : (p.1*X,p.2*Y) ∈ F := by
      refine ⟨mul_nonneg hpx.le hX, mul_nonneg hpy.le hY, fun k => ?_⟩
      simpa only [A, B, mul_pow, hr₂, hs₂, mul_assoc] using hf k
    have H : (p.1*X)*(p.2*Y) ≤ p.1*p.2 := hm hF
    by_contra! hbad
    nlinarith only [H, mul_pos hpos (sub_pos.mpr hbad)]
  obtain ⟨i, hi, hbi⟩ := contact_active A B (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    hnorm hopt
  obtain ⟨j, hj, haj⟩ := contact_active B A (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun k => by simpa only [add_comm] using hnorm k)
    (fun X Y hX hY H => by
      simpa only [mul_comm X Y] using hopt Y X hY hX (fun k => by simpa only [add_comm] using H k))
  have large (l z X Y : ℝ) (hl : 0 ≤ l)
      (H : (l*X)^2+(z*Y)^2=1) (hle : (z*Y)^2 ≤ (l*X)^2) : 0 < l := by
    by_contra! hn
    have he := le_antisymm hn hl
    rw [he, zero_mul] at H hle
    linarith only [H, hle]
  have order (x y : ℝ) (hy : 0 ≤ y) (H : x^2 ≤ y^2) : x ≤ y := by
    by_contra! hn
    nlinarith only [H, mul_pos (sub_pos.mpr hn) (add_pos_of_pos_of_nonneg (hy.trans_lt hn) hy)]
  have hvol := diagonal_contact_section_volume S r s (b j) (a j) (a i) (b i) hr hs
    (large (b j) (a j) s r (hb j) hj haj) (ha j)
    (large (a i) (b i) r s (ha i) hi hbi) (hb i)
    hj (order _ _ (mul_nonneg (hb j) hs.le) haj)
    hi (order _ _ (mul_nonneg (ha i) hr.le) hbi)
    (fun z hz => ⟨by simpa only [add_comm] using hS z hz j, hS z hz i⟩)
  refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
  have H := htrace p.1 p.2 hpx.le hpy.le hp.2.2
  have hplus : 0 ≤ 3+(p.1/u+p.2/v) := by positivity
  have H' : 4*((p.1/u)*(p.2/v)) ≤ 9 := by
    nlinarith only [sq_nonneg (p.1/u-p.2/v), mul_nonneg (sub_nonneg.mpr H) hplus]
  have hprod : 4*(p.1*p.2) ≤ 9*(u*v) := by
    calc
      _ = (4*((p.1/u)*(p.2/v)))*(u*v) := by field_simp [hu.ne', hv.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right H' (mul_nonneg hu.le hv.le)
  have hrs : (r*s)^2 = p.1*p.2 := by rw [mul_pow, hr₂, hs₂]
  by_contra! hbad
  have hsum : 0 < 4*(r*s) + 6*Real.sqrt (u*v) := by positivity
  nlinarith only [hprod, hrs, Real.sq_sqrt (mul_pos hu hv).le, mul_pos (sub_pos.mpr hbad) hsum]
```
