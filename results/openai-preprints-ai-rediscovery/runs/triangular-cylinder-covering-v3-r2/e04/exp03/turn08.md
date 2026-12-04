REPORT:

The middle-slice law is forced: for \(a=b/2\), the slab-averaged trace of any sharp all-axis measure on \(T_b\) has density
\[
\frac{\mathbf 1_{\{|p|<a\}}}{\pi\sqrt{a^2-|p|^2}}
\]
with respect to planar area, interpreted as zero outside the open disk. In particular, **no spatial density essentially bounded in a neighborhood of the middle slice can attain mass \(b/2\)**. This rules out a class of certificate searches; it proves neither `answer_P` nor `answer_notP`.

**From sharpness to a planar trace.** Let \(\mu\) be a positive measure supported on \(T_b\), with every plane projection dominated by planar area, and suppose \(\mu(T_b)=b/2\). The lower half projects along \(x\) into the triangle \(0\le t\le 1/2,\ |y|\le bt\), of area \(b/4\). The upper half projects along \(y\) into the triangle \(1/2\le t\le1,\ |x|\le b(1-t)\), also of area \(b/4\). The middle plane has zero \(\mu\)-mass since its projection along \(x\) lies on a line. Both triangle bounds must therefore be equalities. On each half the corresponding projected measure is Lebesgue measure restricted to its triangle: it is dominated by that restriction and has the same total mass.

For \(0<h<1/2\), restrict \(\mu\) to \(|t-1/2|\le h\), project onto the \(xy\)-plane, and divide by \(2h\); call the result \(\nu_h\). The triangle equalities give
\[
\nu_h(\mathbb R^2)=\frac{2}{2h}\int_{1/2-h}^{1/2}2bt\,dt
=b(1-h)\longrightarrow 2a.
\]
For every horizontal unit vector \(v\), the marginal of \(\nu_h\) under \(p\mapsto v\cdot p\) is dominated by length: a Borel set \(D\) in that coordinate and the slab in \(t\) form a base of area \(2h\,|D|\) in the plane spanned by \(v\) and the vertical. Also, \(\nu_h\) is supported on \([-a-bh,a+bh]^2\).

These measures have uniformly bounded mass and common compact support, so every sequence \(h\downarrow0\) has a weakly convergent subsequence. Any limit \(\nu\) has mass \(2a\), is supported on \([-a,a]^2\), and retains the length bound in every direction by testing against nonnegative continuous functions of compact support on the projected line. In particular, each coordinate marginal is dominated by length restricted to \([-a,a]\). Since both sides have mass \(2a\), each coordinate marginal equals that restriction.

**Why the other marginals are forced.** If \(\eta\le ds\) has mass \(2a\) and finite second moment, then
\[
\frac{2a^3}{3}+\int(s^2-a^2)_+\,d\eta\ \le\ \int s^2\,d\eta.
\]
Indeed, \(\int(a^2-s^2)_+\,d\eta\le\int_{-a}^a(a^2-s^2)\,ds=4a^3/3\); subtract this from \(a^2(2a)+\int(s^2-a^2)_+\,d\eta\). Thus a second moment at most \(2a^3/3\) forces \(\eta\) to be supported on \([-a,a]\), where domination and equal mass again force equality with length.

The coordinate marginals give \(\int |p|^2\,d\nu=4a^3/3\). For any orthogonal pair of unit directions, their second moments sum to this same number, and each is at least \(2a^3/3\). Hence both attain the lower bound. Every unit-direction marginal of \(\nu\) is therefore length restricted to \([-a,a]\).

**Identification and obstruction.** The stated disk density has precisely those marginals. By rotation invariance it suffices to check a coordinate: at \(|s|<a\), put \(k=\sqrt{a^2-s^2}\). Its chord integral is
\[
\int_{-k}^{k}\frac{dy}{\pi\sqrt{k^2-y^2}}=1
\]
by \(y=k\sin\theta\). Outside \([-a,a]\) it is zero, and the endpoints do not affect the marginal. Finite measures with the same unit-direction marginals are equal: at each nonzero frequency their characteristic functions are determined by the marginal in that frequency's direction; at zero they agree by equal mass. This identifies every subsequential limit, hence the whole slab limit.

If \(\mu\le M\,dx\,dy\,dt\) near the middle slice, then \(\nu_h\le M\,dx\,dy\) for all sufficiently small \(h\), and the bound passes to the limit. There is also a direct contradiction not requiring comparison of pointwise densities: the disk cap \(a-d\le x\le a\) has trace mass \(d\) by its coordinate marginal, but lies in a rectangle of area \(2d\sqrt{2ad}\), since \(y^2\le(a-x)(a+x)\le2ad\). This would give \(1\le 2M\sqrt{2ad}\) for every \(0<d\le 2a\).

**Formal status.** The one-dimensional moment bound and rigidity, rotation argument, and tomography compiled in turn 6; the cap bound and bounded-density exclusion compiled in turn 7. The passage from a spatial certificate to the slab limit and the chord integral identifying the disk density are arguments above, not Lean theorems from these runs. The line succeeds as a necessity test but does not exclude unbounded or singular spatial certificates, or give a cover violating \(P\).

The compiled Lean text is:

```lean
open MeasureTheory Set
open scoped ENNReal

theorem trace_flat_moment (a : ℝ) (ha : 0 ≤ a) :
    (∫ x in Icc (-a) a, x^2) = 2*a^3/3 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a), integral_pow]
  norm_num
  <;> ring

theorem trace_penalty_bound (a : ℝ) (ha : 0 ≤ a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hcap : ν ≤ volume)
    (hm : ν.real univ = 2*a) (h2 : Integrable (fun x : ℝ => x^2) ν) :
    2*a^3/3 + (∫ x, max (x^2-a^2) 0 ∂ν) ≤ ∫ x, x^2 ∂ν := by
  let I := Icc (-a) a
  let d : ℝ → ℝ := I.indicator (fun x => a^2-x^2)
  have hI : MeasurableSet I := measurableSet_Icc
  have hdint : Integrable d volume := by
    apply (integrable_indicator_iff hI).mpr
    exact (by fun_prop : Continuous (fun x : ℝ => a^2-x^2)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hd : ∀ x, d x = max (a^2-x^2) 0 := by
    intro x
    by_cases h : x ∈ I
    · have h' : -a ≤ x ∧ x ≤ a := h
      rw [show d x = a^2-x^2 from indicator_of_mem h _, max_eq_left]
      nlinarith [mul_nonneg (show 0 ≤ a+x by linarith) (show 0 ≤ a-x by linarith)]
    · rw [show d x = 0 from indicator_of_notMem h _, max_eq_right]
      change ¬ (-a ≤ x ∧ x ≤ a) at h
      rcases lt_or_ge x (-a) with h₁ | h₁
      · nlinarith [mul_nonneg (show 0 ≤ -x-a by linarith) (show 0 ≤ -x+a by linarith)]
      · have hx : a < x := lt_of_not_ge (fun hx => h ⟨h₁,hx⟩)
        nlinarith [mul_nonneg (show 0 ≤ x-a by linarith) (show 0 ≤ x+a by linarith)]
  have hv : (∫ x, d x) = 4*a^3/3 := by
    rw [show (∫ x, d x) = ∫ x in I, a^2-x^2 from integral_indicator hI]
    change (∫ x in Icc (-a) a, a^2-x^2) = _
    have hc : IntegrableOn (fun _ : ℝ => a^2) (Icc (-a) a) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hs : IntegrableOn (fun x : ℝ => x^2) (Icc (-a) a) volume :=
      (by fun_prop : Continuous (fun x : ℝ => x^2)).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_sub hc hs, trace_flat_moment a ha, integral_const, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ a - -a),
      smul_eq_mul]
    ring
  have hle : (∫ x, d x ∂ν) ≤ 4*a^3/3 := by
    rw [← hv]
    exact integral_mono_measure hcap
      (Filter.Eventually.of_forall fun x => (hd x).symm ▸ le_max_right _ _) hdint
  have hpen : (fun x : ℝ => max (x^2-a^2) 0) = fun x => (x^2-a^2) + d x := by
    funext x
    rw [hd]
    rcases le_total (x^2) (a^2) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have hsub : Integrable (fun x : ℝ => x^2-a^2) ν := h2.sub (integrable_const (a^2))
  rw [hpen, integral_add hsub (hdint.mono_measure hcap),
    integral_sub h2 (integrable_const (a^2)), integral_const, hm, smul_eq_mul]
  linarith

theorem trace_uniform_of_moment_le (a : ℝ) (ha : 0 ≤ a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hcap : ν ≤ volume)
    (hm : ν.real univ = 2*a) (h2 : Integrable (fun x : ℝ => x^2) ν)
    (hsmall : (∫ x, x^2 ∂ν) ≤ 2*a^3/3) :
    ν = volume.restrict (Icc (-a) a) := by
  have hp := trace_penalty_bound a ha ν hcap hm h2
  have hz : (∫ x, max (x^2-a^2) 0 ∂ν) = 0 :=
    le_antisymm (by linarith only [hp, hsmall]) (integral_nonneg fun x => le_max_right _ _)
  have hi : Integrable (fun x : ℝ => max (x^2-a^2) 0) ν := by
    apply h2.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by nlinarith [sq_nonneg a]) (sq_nonneg x)
  have haz := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => le_max_right (x^2-a^2) 0) hi).mp hz
  have hsupp : ∀ᵐ x ∂ν, x ∈ Icc (-a) a := by
    filter_upwards [haz] with x hx
    change max (x^2-a^2) 0 = 0 at hx
    have hs : x^2 ≤ a^2 := by linarith [le_max_left (x^2-a^2) 0]
    exact abs_le.mp (by simpa only [abs_of_nonneg ha] using (sq_le_sq.mp hs))
  apply Measure.eq_of_le_of_measure_univ_eq
  · calc
      ν = ν.restrict (Icc (-a) a) := (Measure.restrict_eq_self_of_ae_mem hsupp).symm
      _ ≤ _ := Measure.restrict_mono Subset.rfl hcap
  · rw [Measure.restrict_apply_univ, Real.volume_Icc, show a - -a = 2*a by ring, ← hm]
    exact (ENNReal.ofReal_toReal (measure_ne_top ν univ)).symm

theorem trace_all_marginals {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (a : ℝ) (ha : 0 ≤ a)
    (hm : μ.real univ = 2*a)
    (hcap : ∀ c s : ℝ, c^2+s^2=1 → μ.map (fun z => c*X z + s*Y z) ≤ volume)
    (hr : Integrable (fun z => X z ^ 2 + Y z ^ 2) μ)
    (hE : (∫ z, X z ^ 2 + Y z ^ 2 ∂μ) ≤ 4*a^3/3)
    (c s : ℝ) (hu : c^2+s^2=1) :
    μ.map (fun z => c*X z + s*Y z) = volume.restrict (Icc (-a) a) := by
  let F (p q : ℝ) (z : Ω) := p*X z + q*Y z
  have hF (p q : ℝ) : Measurable (F p q) :=
    (measurable_const.mul hX).add (measurable_const.mul hY)
  have rot (p q : ℝ) (h : p^2+q^2=1) (z : Ω) :
      (F p q z)^2 + (F (-q) p z)^2 = X z ^ 2 + Y z ^ 2 := by
    calc
      _ = (p^2+q^2)*(X z ^ 2 + Y z ^ 2) := by dsimp [F]; ring
      _ = _ := by rw [h, one_mul]
  have hi (p q : ℝ) (h : p^2+q^2=1) : Integrable (fun z => (F p q z)^2) μ := by
    apply hr.mono' (by dsimp [F]; fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    linarith only [rot p q h z, sq_nonneg (F (-q) p z)]
  have hj (p q : ℝ) (h : p^2+q^2=1) :
      Integrable (fun x : ℝ => x^2) (μ.map (F p q)) :=
    (integrable_map_measure (by fun_prop) (hF p q).aemeasurable).2 (hi p q h)
  have hm' (p q : ℝ) : (μ.map (F p q)).real univ = 2*a := by
    simpa [Measure.real, Measure.map_apply (hF p q)] using hm
  have he (p q : ℝ) :
      (∫ x, x^2 ∂μ.map (F p q)) = ∫ z, (F p q z)^2 ∂μ :=
    integral_map (hF p q).aemeasurable (by fun_prop)
  have hv : (-s)^2+c^2=1 := by nlinarith only [hu]
  have hp := trace_penalty_bound a ha (μ.map (F (-s) c)) (hcap _ _ hv)
    (hm' _ _) (hj _ _ hv)
  have hpos : 0 ≤ ∫ x, max (x^2-a^2) 0 ∂μ.map (F (-s) c) :=
    integral_nonneg fun _ => le_max_right _ _
  rw [he] at hp
  have hsum : (∫ z, (F c s z)^2 ∂μ) + (∫ z, (F (-s) c z)^2 ∂μ) ≤ 4*a^3/3 := by
    rw [← integral_add (hi _ _ hu) (hi _ _ hv)]
    simpa only [rot c s hu] using hE
  apply trace_uniform_of_moment_le a ha (μ.map (F c s)) (hcap _ _ hu) (hm' _ _) (hj _ _ hu)
  rw [he]
  linarith only [hsum, hp, hpos]

theorem trace_tomography {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ univ = ν univ)
    (h : ∀ u : E, ‖u‖ = 1 →
      μ.map (fun x => inner ℝ x u) = ν.map (fun x => inner ℝ x u)) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply]
  by_cases ht : t = 0
  · subst t
    simp [Measure.real, hm]
  let u := ‖t‖⁻¹ • t
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  let π₁ : E → ℝ := fun x => inner ℝ x u
  let f : ℝ → ℂ := fun y => Complex.exp ((↑(‖t‖ * y) : ℂ) * Complex.I)
  have he (x : E) : ‖t‖ * π₁ x = inner ℝ x t := by
    simp [π₁, u, inner_smul_right, hn]
  have hi (η : Measure E) : (∫ y, f y ∂η.map π₁) =
      ∫ x, Complex.exp ((↑(inner ℝ x t) : ℂ) * Complex.I) ∂η := by
    rw [integral_map (by dsimp [π₁]; fun_prop) (by dsimp [f]; fun_prop)]
    simp only [f, he]
  exact (hi μ).symm.trans ((congrArg (fun η : Measure ℝ => ∫ y, f y ∂η) (h u hu)).trans (hi ν))

theorem trace_disk_cap_bound (μ : Measure VoxelPlane) (a d q M : ℝ)
    (hd : 0 < d) (hd' : d ≤ 2*a) (hq : 0 ≤ q) (hqd : 2*a*d ≤ q^2)
    (hM : 0 ≤ M)
    (hdisk : ∀ᵐ z ∂μ, (z 0)^2 + (z 1)^2 ≤ a^2)
    (hx : μ.map (fun z : VoxelPlane => z 0) = volume.restrict (Icc (-a) a))
    (hdom : μ ≤ ENNReal.ofReal M • volume) :
    1 ≤ 2*M*q := by
  let L : VoxelPlane := ![a-d, -q]
  let U : VoxelPlane := ![a, q]
  let S := (fun z : VoxelPlane => z 0) ⁻¹' Icc (a-d) a
  have ha : 0 ≤ a := by linarith
  have hsub : Icc (a-d) a ⊆ Icc (-a) a := by
    intro x h
    exact ⟨by linarith [h.1], h.2⟩
  have hS : μ S = ENNReal.ofReal d := by
    calc
      μ S = (μ.map (fun z : VoxelPlane => z 0)) (Icc (a-d) a) :=
        (Measure.map_apply (by fun_prop : Measurable (fun z : VoxelPlane => z 0))
          measurableSet_Icc).symm
      _ = _ := by
        rw [hx, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
          Real.volume_Icc, show a - (a-d) = d by ring]
  have hle : μ S ≤ μ (Icc L U) := by
    apply measure_mono_ae
    filter_upwards [hdisk] with z hz
    intro hzS
    change a-d ≤ z 0 ∧ z 0 ≤ a at hzS
    have hy : (z 1)^2 ≤ q^2 := by
      nlinarith only [hz, hqd, sq_nonneg (z 0-a), mul_le_mul_of_nonneg_left hzS.1 ha]
    have hy' : -q ≤ z 1 ∧ z 1 ≤ q :=
      abs_le.mp (by simpa only [abs_of_nonneg hq] using sq_le_sq.mp hy)
    constructor
    · intro i
      fin_cases i
      · exact hzS.1
      · exact hy'.1
    · intro i
      fin_cases i
      · exact hzS.2
      · exact hy'.2
  have hvol : volume (Icc L U) = ENNReal.ofReal d * ENNReal.ofReal (2*q) := by
    simp [Real.volume_Icc_pi, Fin.prod_univ_two, L, U,
      show a - (a-d) = d by ring, show q - -q = 2*q by ring, two_mul]
  have H : ENNReal.ofReal d ≤ ENNReal.ofReal M * (ENNReal.ofReal d * ENNReal.ofReal (2*q)) := by
    calc
      ENNReal.ofReal d = μ S := hS.symm
      _ ≤ μ (Icc L U) := hle
      _ ≤ (ENNReal.ofReal M • (volume : Measure VoxelPlane)) (Icc L U) := hdom _
      _ = _ := by rw [Measure.smul_apply, smul_eq_mul, hvol]
  rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul hM] at H
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal hd.le, ENNReal.toReal_ofReal (by positivity)] at hr
  by_contra! h
  nlinarith only [hr, mul_lt_mul_of_pos_right h hd]

theorem trace_no_bounded_disk_density (μ : Measure VoxelPlane) (a : ℝ) (ha : 0 < a)
    (hdisk : ∀ᵐ z ∂μ, (z 0)^2 + (z 1)^2 ≤ a^2)
    (hx : μ.map (fun z : VoxelPlane => z 0) = volume.restrict (Icc (-a) a))
    (M : ℝ) (hM : 0 ≤ M) :
    ¬ μ ≤ ENNReal.ofReal M • volume := by
  intro hdom
  let q : ℝ := 1/(4*(M+1))
  let d : ℝ := min a (q^2/(2*a))
  have hq : 0 < q := by dsimp [q]; positivity
  have hd : 0 < d := lt_min ha (by positivity)
  have hd' : d ≤ 2*a := (min_le_left _ _).trans (by linarith)
  have hqd : 2*a*d ≤ q^2 := by
    have h : d ≤ q^2/(2*a) := min_le_right _ _
    simpa only [mul_comm d] using (le_div_iff₀ (by positivity : 0 < 2*a)).mp h
  have H := trace_disk_cap_bound μ a d q M hd hd' hq.le hqd hM hdisk hx hdom
  have he : q*(4*(M+1)) = 1 := div_mul_cancel₀ _ (by positivity : 4*(M+1) ≠ 0)
  nlinarith only [he, H, hq]
```
