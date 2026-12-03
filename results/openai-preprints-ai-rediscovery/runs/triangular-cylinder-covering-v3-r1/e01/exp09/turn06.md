REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The middle-slice test does give a unique answer: every sharp tetrahedral projection-dominated measure, if one exists, has the same weak limit of good slices at the middle height. The limit has density
\[
q(x,y)=
\begin{cases}
\displaystyle\frac{1}{\pi\sqrt{1/4-x^2-y^2}},&x^2+y^2<1/4,\\[4pt]
0,&\text{otherwise}.
\end{cases}
\]
In particular, this test **rules out every candidate with a uniformly bounded volume density in a slab around the middle height**.

**What compiled.** The one-dimensional sharp second-moment inequality and its equality case, the deduction that every directional marginal on the middle square is uniform, and uniqueness of a planar probability measure from its unit-direction marginals all compiled without `sorry`. The passage from tetrahedral slices to the square and the identification of the explicit disk density are mathematical arguments below, not Lean-verified claims.

**Slice argument.** Write physical height as \(h=Ht\), where \(0\le t\le1\), and horizontal position as \(p=(x,y)\). Suppose a finite positive measure \(\mu\) is supported on the tetrahedron and each orthogonal plane projection of \(\mu\) is dominated by planar Lebesgue measure.

1. For a Borel height set \(E\), projection to the \((x,h)\)-plane gives \(\mu\{h\in E\}\le 2|E|\), since \(|x|\le1\). Thus the height marginal is absolutely continuous. Disintegrate \(\mu\) as \(\sigma_h(dp)\,dh\), absorbing the height density into the conditional measures. For almost every \(h\), \(\sigma_h\) is supported on the stated slice rectangle. For each horizontal unit vector \(v\), put \(L_v(p)=v\cdot p\). Projection onto the \((L_v,h)\)-plane gives
   \[
   \int_E (L_v)_*\sigma_h(J)\,dh\le |E|\,|J|
   \]
   for every bounded interval \(J\). Applying this for rational intervals and a countable dense set of \(v\)'s containing both coordinate axes gives a single full-measure set of heights where \((L_v)_*\sigma_h\le dx\) for all these \(v\)'s. The interval inequalities extend to Borel sets by interval coverings.
2. The two coordinate projection intervals have lengths \(2(1-t)\) and \(2t\). Hence \(\|\sigma_h\|\le 2\min(t,1-t)\). The integral of this upper bound in physical height is \(H/2\). If the measure has this sharp total mass, the nonnegative deficit has integral zero, so the slice bound is attained almost everywhere.
3. Along any sequence of these good heights tending to \(H/2\), the slice masses tend to one. The slices are supported in a common compact square, so they have weakly convergent subsequences. Each limit \(\sigma\) has mass one and is supported on \(I^2\), \(I=[-1/2,1/2]\), because the slice rectangles converge to \(I^2\). Testing against nonnegative continuous compactly supported functions passes marginal domination to the limit for the countable set of directions. Continuity of \(v\mapsto\int\phi(v\cdot p)\,d\sigma(p)\) extends it to every unit \(v\).
4. The coordinate marginals are dominated by Lebesgue measure on \(I\) and have its full mass, so both equal \(dx|_I\). Each has second moment \(1/12\). For *any* probability measure \(\lambda\le dx\) of finite second moment, put \(G(x)=(1/4-x^2)_+\) and \(D(x)=(x^2-1/4)_+\). Then
   \[
   \int x^2\,d\lambda
   =\tfrac14-\int G\,d\lambda+\int D\,d\lambda
   \ge \tfrac14-\int_I(1/4-x^2)\,dx
   =\tfrac1{12}.
   \]
   Equality forces \(\int D\,d\lambda=0\), so \(\lambda\) is supported on \(I\) and equals \(dx|_I\). For any orthonormal pair \(v,w\), the identity \((v\cdot p)^2+(w\cdot p)^2=x^2+y^2\) gives a sum of marginal second moments of \(1/6\). Both attain their lower bound. Thus every unit marginal equals \(dx|_I\).
5. For \(|x|<1/2\), set \(a=\sqrt{1/4-x^2}\). The \(x\)-marginal density of \(q\) is
   \[
   \int_{-a}^a\frac{dy}{\pi\sqrt{a^2-y^2}}=1
   \]
   by \(y=a\sin\theta\); it vanishes for \(|x|>1/2\). This verifies both the normalization and, by rotation invariance, every unit marginal of \(q\). Unit marginals determine the characteristic function at each frequency \(t\ne0\) by using direction \(t/\|t\|\); at zero it is the mass. Uniqueness of characteristic functions therefore identifies \(\sigma=q\,dx\,dy\). Every subsequential limit is the same, proving convergence along good heights, not just existence of a suitable subsequence.
6. If a candidate had volume density bounded by \(M\) in a middle slab, Fubini would give \(\sigma_h\le M\,dx\,dy\) almost everywhere there. This domination persists under weak limits by nonnegative continuous tests. But \(q>M\) on an annulus of positive area for every finite \(M\). This proves the bounded-density obstruction.

The test applies in each of the three opposite-edge slicings when sharpness is required in all three. It is **useful as a rejection test, not a decision procedure for \(P\)**: nothing here constructs a measure extending these limits, proves that such an extension is impossible, or turns failure of a density certificate into a finite cylinder counterexample.

**Compiled Lean text.** The density-form lemmas were the successful Turn 2 block:

```lean
theorem middle_marginal_second_moment
    (f : ℝ → ℝ) (hf : Integrable f)
    (hf₂ : Integrable (fun x : ℝ => x ^ 2 * f x))
    (hb : ∀ᵐ x : ℝ, f x ∈ Icc (0 : ℝ) 1) (hm : (∫ x : ℝ, f x) = 1) :
    (1 : ℝ) / 12 ≤ (∫ x : ℝ, x ^ 2 * f x) ∧
    ((∫ x : ℝ, x ^ 2 * f x) = 1 / 12 →
      f =ᵐ[volume] (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => (1 : ℝ))) := by
  let s := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let g := s.indicator (fun _ => (1 : ℝ))
  have hs : MeasurableSet s := measurableSet_Icc
  have hg : Integrable g := by
    apply (integrable_indicator_iff hs).2
    exact (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).continuousOn.integrableOn_Icc
  have hg_id : (fun x : ℝ => x ^ 2 * g x) = s.indicator (fun x => x ^ 2) := by
    funext x
    by_cases h : x ∈ s <;> simp [g, h]
  have hg₂ : Integrable (fun x : ℝ => x ^ 2 * g x) := by
    rw [hg_id, integrable_indicator_iff hs]
    exact (continuous_pow 2 : Continuous (fun x : ℝ => x ^ 2)).continuousOn.integrableOn_Icc
  have hgm : (∫ x : ℝ, g x) = 1 := by
    change (∫ x : ℝ, s.indicator (fun _ => (1 : ℝ)) x) = 1
    rw [integral_indicator hs]
    norm_num [s, Measure.real, Real.volume_Icc]
  have hgm₂ : (∫ x : ℝ, x ^ 2 * g x) = 1 / 12 := by
    rw [hg_id, integral_indicator hs]
    dsimp only [s]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
    norm_num
  let d := fun x : ℝ => (x ^ 2 - 1 / 4) * (f x - g x)
  have hd : d = fun x => (x ^ 2 * f x - x ^ 2 * g x) - (1 / 4) * (f x - g x) := by
    funext x
    dsimp [d]
    ring
  have hdi : Integrable d := by
    rw [hd]
    exact (hf₂.sub hg₂).sub ((hf.sub hg).const_mul _)
  have hid : (∫ x : ℝ, d x) = (∫ x : ℝ, x ^ 2 * f x) - 1 / 12 := by
    calc
      (∫ x : ℝ, d x) =
          ∫ x : ℝ, (x ^ 2 * f x - x ^ 2 * g x) - (1 / 4 : ℝ) * (f x - g x) := by
            rw [hd]
      _ = (∫ x : ℝ, x ^ 2 * f x - x ^ 2 * g x) -
          (∫ x : ℝ, (1 / 4 : ℝ) * (f x - g x)) :=
            integral_sub (hf₂.sub hg₂) ((hf.sub hg).const_mul (1 / 4 : ℝ))
      _ = _ := by
        rw [integral_sub hf₂ hg₂, integral_const_mul, integral_sub hf hg, hm, hgm, hgm₂]
        ring
  have hpos : ∀ᵐ x : ℝ, 0 ≤ d x := by
    filter_upwards [hb] with x hx
    by_cases h : x ∈ s
    · have h' : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := h
      have hw : x ^ 2 - 1 / 4 ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h'.1) (sub_nonneg.mpr h'.2)]
      simpa [d, g, h] using mul_nonneg_of_nonpos_of_nonpos hw (sub_nonpos.mpr hx.2)
    · have hw : 0 ≤ x ^ 2 - 1 / 4 := by
        by_cases hl : -(1 / 2 : ℝ) ≤ x
        · have hr : ¬ x ≤ (1 / 2 : ℝ) := fun hr => h ⟨hl, hr⟩
          nlinarith [sq_nonneg (x - 1 / 2)]
        · nlinarith [sq_nonneg (x + 1 / 2)]
      simpa [d, g, h] using mul_nonneg hw hx.1
  constructor
  · have hh := integral_nonneg_of_ae hpos
    linarith
  · intro heq
    have hz : (∫ x : ℝ, d x) = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hpos hdi).mp hz
    have hn (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
    filter_upwards [hae, hn (-(1 / 2 : ℝ)), hn (1 / 2)] with x hx hl hr
    change (x ^ 2 - 1 / 4) * (f x - g x) = 0 at hx
    rcases mul_eq_zero.mp hx with hx | hx
    · have hh : (x + 1 / 2) * (x - 1 / 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with hh | hh
      · exact (hl (by linarith)).elim
      · exact (hr (by linarith)).elim
    · exact sub_eq_zero.mp hx

theorem middle_marginals_of_orthogonal_trace
    (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable (fun x : ℝ => x ^ 2 * f x))
    (hg₂ : Integrable (fun x : ℝ => x ^ 2 * g x))
    (hfb : ∀ᵐ x : ℝ, f x ∈ Icc (0 : ℝ) 1)
    (hgb : ∀ᵐ x : ℝ, g x ∈ Icc (0 : ℝ) 1)
    (hfm : (∫ x : ℝ, f x) = 1) (hgm : (∫ x : ℝ, g x) = 1)
    (htrace : (∫ x : ℝ, x ^ 2 * f x) + (∫ x : ℝ, x ^ 2 * g x) ≤ 1 / 6) :
    f =ᵐ[volume] (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => (1 : ℝ)) ∧
    g =ᵐ[volume] (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
  obtain ⟨hlf, hef⟩ := middle_marginal_second_moment f hf hf₂ hfb hfm
  obtain ⟨hlg, heg⟩ := middle_marginal_second_moment g hg hg₂ hgb hgm
  exact ⟨hef (by linarith), heg (by linarith)⟩
```

The following successful Turn 5 block is independent of the density-form lemmas. It works directly with domination of pushforward measures, the hypothesis preserved by weak limits:

```lean
theorem middle_measure_second_moment
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hle : μ ≤ volume)
    (hi : Integrable (fun x : ℝ => x ^ 2) μ) :
    (1 : ℝ) / 12 ≤ (∫ x, x ^ 2 ∂μ) ∧
    ((∫ x, x ^ 2 ∂μ) ≤ 1 / 12 →
      μ = volume.restrict (Icc (-(1 / 2 : ℝ)) (1 / 2))) := by
  let s := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let G := s.indicator (fun x : ℝ => 1 / 4 - x ^ 2)
  have hs : MeasurableSet s := measurableSet_Icc
  have hc : Continuous (fun x : ℝ => 1 / 4 - x ^ 2) :=
    continuous_const.sub (continuous_pow 2)
  have hGi : Integrable G volume :=
    (integrable_indicator_iff hs).2 hc.continuousOn.integrableOn_Icc
  have hGμ : Integrable G μ := hGi.mono_measure hle
  have hGp (x : ℝ) : 0 ≤ G x := by
    by_cases h : x ∈ s
    · have h' : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := h
      simp only [G, indicator_of_mem h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h'.1) (sub_nonneg.mpr h'.2)]
    · simp [G, h]
  have hGv : (∫ x, G x) = 1 / 6 := by
    change (∫ x : ℝ, s.indicator (fun y : ℝ => 1 / 4 - y ^ 2) x) = _
    rw [integral_indicator hs]
    dsimp only [s]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
    norm_num [smul_eq_mul]
  have hGb : (∫ x, G x ∂μ) ≤ 1 / 6 := hGv ▸
    integral_mono_measure hle (Filter.Eventually.of_forall hGp) hGi
  let D := fun x : ℝ => (x ^ 2 - 1 / 4) + G x
  have hDi : Integrable D μ := (hi.sub (integrable_const _)).add hGμ
  have hout (x : ℝ) (h : x ∉ s) : 0 < D x := by
    simp only [D, G, indicator_of_notMem h, add_zero]
    by_cases hl : -(1 / 2 : ℝ) ≤ x
    · have hr : 1 / 2 < x := lt_of_not_ge (fun hr => h ⟨hl, hr⟩)
      nlinarith [sq_nonneg (x - 1 / 2)]
    · have hh := lt_of_not_ge hl
      nlinarith [sq_nonneg (x + 1 / 2)]
  have hDp : ∀ᵐ x ∂μ, 0 ≤ D x := Filter.Eventually.of_forall fun x => by
    by_cases h : x ∈ s
    · simp [D, G, h]
    · exact (hout x h).le
  have hDid : (∫ x, D x ∂μ) = (∫ x, x ^ 2 ∂μ) - 1 / 4 + (∫ x, G x ∂μ) := by
    calc
      _ = (∫ x, x ^ 2 - 1 / 4 ∂μ) + (∫ x, G x ∂μ) :=
        integral_add (hi.sub (integrable_const (1 / 4 : ℝ))) hGμ
      _ = _ := by rw [integral_sub hi (integrable_const _)]; simp
  have hDn := integral_nonneg_of_ae hDp
  constructor
  · linarith
  · intro hm
    have hz : (∫ x, D x ∂μ) = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hDp hDi).mp hz
    have hmem : ∀ᵐ x ∂μ, x ∈ s := by
      filter_upwards [hae] with x hx
      by_contra hn
      exact (hout x hn).ne' hx
    apply Measure.eq_of_le_of_measure_univ_eq
    · calc
        μ = μ.restrict s := (Measure.restrict_eq_self_of_ae_mem hmem).symm
        _ ≤ volume.restrict s := Measure.restrict_mono Subset.rfl hle
    · norm_num [Real.volume_Icc]

theorem middle_ext_of_unit_marginals
    (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      μ.map (fun x => inner ℝ x u) = ν.map (fun x => inner ℝ x u)) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply]
  by_cases ht : t = 0
  · simp [ht]
  have ht0 : ‖t‖ ≠ 0 := by simpa using ht
  let u := ‖t‖⁻¹ • t
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, ht0]
  have htu : ‖t‖ • u = t := by simp [u, smul_smul, ht0]
  let L := fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ x u
  have hL : Continuous L := continuous_id.inner continuous_const
  let F := fun y : ℝ => Complex.exp ((↑(‖t‖ * y) : ℂ) * Complex.I)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hFt (x : EuclideanSpace ℝ (Fin 2)) :
      F (L x) = Complex.exp ((↑(inner ℝ x t) : ℂ) * Complex.I) := by
    have hh : inner ℝ x t = ‖t‖ * inner ℝ x u := by
      calc
        _ = inner ℝ x (‖t‖ • u) := by rw [htu]
        _ = _ := by rw [real_inner_smul_right]
    simp only [F, L, hh]
  calc
    _ = ∫ x, F (L x) ∂μ := by simp only [hFt]
    _ = ∫ y, F y ∂(μ.map L) :=
      (integral_map hL.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(ν.map L) := by rw [show μ.map L = ν.map L from h u hu]
    _ = ∫ x, F (L x) ∂ν := integral_map hL.measurable.aemeasurable hF.aestronglyMeasurable
    _ = _ := by simp only [hFt]

theorem middle_square_unit_marginals {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (X Y : α → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hxy : ∀ᵐ p ∂μ, X p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      Y p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hdom : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      μ.map (fun p => a * X p + b * Y p) ≤ volume)
    (a b : ℝ) (hu : a ^ 2 + b ^ 2 = 1) :
    μ.map (fun p => a * X p + b * Y p) =
      volume.restrict (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  let s := Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hs : MeasurableSet s := measurableSet_Icc
  let L := fun (c d : ℝ) (p : α) => c * X p + d * Y p
  have hL (c d : ℝ) : Measurable (L c d) :=
    (measurable_const.mul hX).add (measurable_const.mul hY)
  have hi (c d : ℝ) : Integrable (fun p => (L c d p) ^ 2) μ := by
    refine Integrable.of_bound ?_ ((|c| + |d|) ^ 2) ?_
    · exact ((continuous_pow 2).measurable.comp (hL c d)).aestronglyMeasurable
    · filter_upwards [hxy] with p hp
      have hx : |X p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have hy : |Y p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hl : |L c d p| ≤ |c| + |d| := calc
        _ ≤ |c| * |X p| + |d| * |Y p| := by
          simpa only [L, abs_mul] using abs_add_le (c * X p) (d * Y p)
        _ ≤ |c| * 1 + |d| * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        _ = _ := by ring
      rw [Real.norm_eq_abs, abs_pow]
      gcongr <;> assumption
  have hm (c d : ℝ) (hu' : c ^ 2 + d ^ 2 = 1) :
      (1 : ℝ) / 12 ≤ (∫ p, (L c d p) ^ 2 ∂μ) ∧
      ((∫ p, (L c d p) ^ 2 ∂μ) ≤ 1 / 12 → μ.map (L c d) = volume.restrict s) := by
    letI : IsProbabilityMeasure (μ.map (L c d)) :=
      ⟨by rw [Measure.map_apply (hL c d) MeasurableSet.univ]; simp⟩
    have hmi : Integrable (fun r : ℝ => r ^ 2) (μ.map (L c d)) :=
      (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (hL c d).aemeasurable).2 (hi c d)
    have he : (∫ r, r ^ 2 ∂(μ.map (L c d))) = ∫ p, (L c d p) ^ 2 ∂μ :=
      integral_map (hL c d).aemeasurable (continuous_pow 2).aestronglyMeasurable
    simpa only [he] using middle_measure_second_moment (μ.map (L c d)) (hdom c d hu') hmi
  have hcoord (W : α → ℝ) (hw : Measurable W) (hws : ∀ᵐ p ∂μ, W p ∈ s)
      (hd : μ.map W ≤ volume) : (∫ p, (W p) ^ 2 ∂μ) ≤ 1 / 12 := by
    let g := s.indicator (fun y : ℝ => y ^ 2)
    have hgi : Integrable g volume := (integrable_indicator_iff hs).2
      (continuous_pow 2 : Continuous (fun y : ℝ => y ^ 2)).continuousOn.integrableOn_Icc
    calc
      _ = ∫ p, g (W p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hws] with p hp
        simp [g, hp]
      _ = ∫ y, g y ∂(μ.map W) :=
        (integral_map hw.aemeasurable (hgi.mono_measure hd).aestronglyMeasurable).symm
      _ ≤ ∫ y, g y := integral_mono_measure hd (Filter.Eventually.of_forall fun y => by
        by_cases hy : y ∈ s <;> simp [g, hy, sq_nonneg]) hgi
      _ = 1 / 12 := by
        change (∫ y : ℝ, s.indicator (fun r : ℝ => r ^ 2) y) = _
        rw [integral_indicator hs]
        dsimp only [s]
        rw [integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
        norm_num
  have hx := hcoord X hX (hxy.mono fun _ hp => hp.1) (by simpa using hdom 1 0 (by norm_num))
  have hy := hcoord Y hY (hxy.mono fun _ hp => hp.2) (by simpa using hdom 0 1 (by norm_num))
  have hiX : Integrable (fun p => (X p) ^ 2) μ := by simpa [L] using hi 1 0
  have hiY : Integrable (fun p => (Y p) ^ 2) μ := by simpa [L] using hi 0 1
  have htrace :
      (∫ p, (L a b p) ^ 2 ∂μ) + (∫ p, (L (-b) a p) ^ 2 ∂μ) =
      (∫ p, (X p) ^ 2 ∂μ) + (∫ p, (Y p) ^ 2 ∂μ) := by
    rw [← integral_add (hi a b) (hi (-b) a), ← integral_add hiX hiY]
    apply integral_congr_ae
    filter_upwards with p
    calc
      _ = (a ^ 2 + b ^ 2) * ((X p) ^ 2 + (Y p) ^ 2) := by dsimp [L]; ring
      _ = _ := by rw [hu, one_mul]
  have hperp := (hm (-b) a (by nlinarith [hu])).1
  exact (hm a b hu).2 (by linarith)
```
