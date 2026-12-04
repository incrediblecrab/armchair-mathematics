```lean
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

theorem profile_hellinger_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g h : Ω → ℝ} (hg : Integrable g μ) (hh : Integrable h μ)
    (hgn : ∀ x, 0 ≤ g x) (hhn : ∀ x, 0 ≤ h x) :
    (∫ x, Real.sqrt (g x * h x) ∂μ) ≤
      Real.sqrt (∫ x, min (g x) (h x) ∂μ) *
      Real.sqrt ((∫ x, g x ∂μ) + ∫ x, h x ∂μ) := by
  let m := fun x => min (g x) (h x)
  let M := fun x => max (g x) (h x)
  have hmn (x) : 0 ≤ m x := le_min (hgn x) (hhn x)
  have hMn (x) : 0 ≤ M x := (hgn x).trans (le_max_left _ _)
  have hMb (x) : M x ≤ g x + h x :=
    max_le (le_add_of_nonneg_right (hhn x)) (le_add_of_nonneg_left (hgn x))
  have hm : Integrable m μ := by
    apply hg.mono'
    · exact (hg.1.aemeasurable.min hh.1.aemeasurable).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      change ‖m x‖ ≤ g x
      rw [Real.norm_of_nonneg (hmn x)]
      exact min_le_left _ _
  have hM : Integrable M μ := by
    apply (hg.add hh).mono'
    · exact (hg.1.aemeasurable.max hh.1.aemeasurable).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      change ‖M x‖ ≤ g x + h x
      rw [Real.norm_of_nonneg (hMn x)]
      exact hMb x
  have hL {u : Ω → ℝ} (hu : Integrable u μ) (hn : ∀ x, 0 ≤ u x) :
      MemLp (fun x => Real.sqrt (u x)) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable)).2
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hn _), Function.comp_apply] using hu
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ)) (by constructor <;> norm_num)
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (m x))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (M x))
    (hL hm hmn) (hL hM hMn)
  simp only [Real.rpow_two, Real.sq_sqrt (hmn _), Real.sq_sqrt (hMn _),
    ← Real.sqrt_eq_rpow] at hCS
  have hid (x : Ω) : Real.sqrt (g x * h x) = Real.sqrt (m x) * Real.sqrt (M x) := by
    rw [← Real.sqrt_mul (hmn x)]
    rcases le_total (g x) (h x) with ha | ha <;> simp [m, M, ha, mul_comm]
  simp_rw [hid]
  apply hCS.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [← integral_add hg hh]
  exact integral_mono hM (hg.add hh) hMb

theorem profile_rpow_small_base {x a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  rcases hx.eq_or_lt with he | he
  · rw [← he, Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le hab).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge he hx' hab

theorem profile_unit_defect {s w p : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hw : 1 - s ≤ w) (hw' : w ≤ 1 + s) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    |w ^ p - 1 - s ^ p| ≤ 3 * s ^ (p / 2) := by
  have hw0 : 0 ≤ w := by linarith
  have hu : w ^ p ≤ (1+s)^2 := calc
    _ ≤ (1+s)^p := Real.rpow_le_rpow hw0 hw' (by linarith)
    _ ≤ (1+s)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp'
    _ = _ := Real.rpow_two _
  have hl : (1-s)^2 ≤ w^p := calc
    _ = (1-s)^(2 : ℝ) := (Real.rpow_two _).symm
    _ ≤ (1-s)^p := profile_rpow_small_base (by linarith) (by linarith) (by linarith) hp'
    _ ≤ _ := Real.rpow_le_rpow (by linarith) hw (by linarith)
  have hsp : s^p ≤ s := by
    simpa using profile_rpow_small_base hs hs' zero_lt_one hp
  have hsh : s ≤ s^(p/2) := by
    simpa using profile_rpow_small_base hs hs' (show 0 < p/2 by linarith)
      (show p/2 ≤ 1 by linarith)
  rw [abs_le]
  constructor <;> nlinarith [Real.rpow_nonneg hs p, mul_nonneg hs (sub_nonneg.mpr hs')]

theorem profile_power_defect_ordered {a b d p : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : a-b ≤ d) (hd' : d ≤ a+b) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    |d^p - a^p - b^p| ≤ 3 * Real.sqrt (a^p * b^p) := by
  rcases (hb.trans hba).eq_or_lt with he | ha
  · have hb' : b = 0 := by linarith
    have hd0 : d = 0 := by linarith
    simp [← he, hb', hd0, Real.zero_rpow (show p ≠ 0 by linarith)]
  let s := b/a
  let w := d/a
  have hs : 0 ≤ s := div_nonneg hb ha.le
  have hs' : s ≤ 1 := (div_le_one ha).mpr hba
  have hw : 1-s ≤ w := by dsimp [w,s]; rw [le_div_iff₀ ha]; field_simp [ha.ne']; nlinarith
  have hw' : w ≤ 1+s := by dsimp [w,s]; rw [div_le_iff₀ ha]; field_simp [ha.ne']; nlinarith
  have hw0 : 0 ≤ w := by linarith
  have hb' : b = a*s := by dsimp [s]; field_simp
  have hd0 : d = a*w := by dsimp [w]; field_simp
  have h := mul_le_mul_of_nonneg_left (profile_unit_defect hs hs' hw hw' hp hp')
    (Real.rpow_nonneg ha.le p)
  have hsqrt : Real.sqrt (s ^ p) = s^(p/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs]
    congr 1 <;> ring
  calc
    |d^p-a^p-b^p| = a^p * |w^p-1-s^p| := by
      conv_lhs => rw [hd0, hb', Real.mul_rpow ha.le hw0, Real.mul_rpow ha.le hs,
        show a^p*w^p-a^p-a^p*s^p = a^p*(w^p-1-s^p) by ring, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg ha.le p)]
    _ ≤ _ := h
    _ = 3 * Real.sqrt (a^p*b^p) := by
      conv_rhs => rw [hb', Real.mul_rpow ha.le hs, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg ha.le p), hsqrt]
      ring

theorem profile_power_defect {E : Type*} [NormedAddCommGroup E] (x y : E)
    {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) :
    |‖x+y‖^p - ‖x‖^p - ‖y‖^p| ≤ 3 * Real.sqrt (‖x‖^p * ‖y‖^p) := by
  have hl (a b : E) : ‖a‖ - ‖b‖ ≤ ‖a+b‖ := by
    have h := norm_add_le (a+b) (-b)
    simpa only [add_neg_cancel_right, norm_neg, sub_le_iff_le_add] using h
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact profile_power_defect_ordered (norm_nonneg y) h (hl x y) (norm_add_le x y) hp hp'
  · have hh := profile_power_defect_ordered (norm_nonneg x) h (hl y x) (norm_add_le y x) hp hp'
    rwa [add_comm y x, sub_sub, add_comm (‖y‖^p), ← sub_sub, mul_comm (‖y‖^p)] at hh

theorem profile_cost_error {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {u v : Ω → E} {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hu : Integrable (fun z => ‖u z‖ ^ p) μ) (hv : Integrable (fun z => ‖v z‖ ^ p) μ)
    (hm : AEStronglyMeasurable (fun z => ‖u z + v z‖ ^ p) μ) :
    |(∫ z, ‖u z + v z‖ ^ p ∂μ) - (∫ z, ‖u z‖ ^ p ∂μ) - (∫ z, ‖v z‖ ^ p ∂μ)| ≤
      3 * ∫ z, Real.sqrt (‖u z‖ ^ p * ‖v z‖ ^ p) ∂μ := by
  let g := fun z => ‖u z‖ ^ p
  let h := fun z => ‖v z‖ ^ p
  let s := fun z => ‖u z + v z‖ ^ p
  let a := fun z => Real.sqrt (g z * h z)
  have hgn (z) : 0 ≤ g z := Real.rpow_nonneg (norm_nonneg _) _
  have hhn (z) : 0 ≤ h z := Real.rpow_nonneg (norm_nonneg _) _
  have ha (z) : a z ≤ g z + h z := by
    apply (Real.sqrt_le_iff).2
    exact ⟨add_nonneg (hgn _) (hhn _), by nlinarith [sq_nonneg (g z), sq_nonneg (h z),
      mul_nonneg (hgn z) (hhn z)]⟩
  have hi : Integrable a μ := by
    apply (hu.add hv).mono'
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable (hu.1.mul hv.1)
    · refine .of_forall fun z => ?_
      change ‖a z‖ ≤ g z + h z
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact ha z
  have he (z) : |s z - g z - h z| ≤ 3 * a z := profile_power_defect _ _ hp hp'
  have hs : Integrable s μ := by
    apply ((hu.add hv).const_mul (4 : ℝ)).mono' hm
    refine .of_forall fun z => ?_
    change ‖s z‖ ≤ 4 * (g z + h z)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    linarith [(abs_le.mp (he z)).2, ha z]
  change |(∫ z, s z ∂μ) - (∫ z, g z ∂μ) - (∫ z, h z ∂μ)| ≤ 3 * ∫ z, a z ∂μ
  calc
    _ = ‖∫ z, s z - g z - h z ∂μ‖ := by
      rw [integral_sub (hs.sub hu) hv, integral_sub hs hu, Real.norm_eq_abs]
    _ ≤ ∫ z, ‖s z - g z - h z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, 3 * a z ∂μ := integral_mono ((hs.sub hu).sub hv).norm
      (hi.const_mul _) (fun z => (Real.norm_eq_abs _).symm ▸ he z)
    _ = _ := integral_const_mul _ _

theorem profile_cost_limit {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {u : Ω → E} {v : ι → Ω → E} {p H : ℝ}
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hu : Integrable (fun z => ‖u z‖ ^ p) μ)
    (hv : ∀ᶠ i in l, Integrable (fun z => ‖v i z‖ ^ p) μ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun z => ‖u z + v i z‖ ^ p) μ)
    (hc : ∀ᶠ i in l, (∫ z, ‖v i z‖ ^ p ∂μ) = H)
    (hcross : Tendsto (fun i => ∫ z, Real.sqrt (‖u z‖ ^ p * ‖v i z‖ ^ p) ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, ‖u z + v i z‖ ^ p ∂μ) l (𝓝 ((∫ z, ‖u z‖ ^ p ∂μ) + H)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := ((tendsto_const_nhds (x := (3 : ℝ))).mul hcross)
  have hlt := ht.eventually_lt_const (show 3 * (0 : ℝ) < ε by simpa using hε)
  filter_upwards [hlt, hv, hm, hc] with i hi hvi hmi hci
  rw [Real.dist_eq, ← sub_sub, ← hci]
  exact (profile_cost_error hp hp' hu hvi hmi).trans_lt hi

theorem profile_correction_ball {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (Φ : E → E) {δ : ℝ} (hδ : 0 ≤ δ) (hzero : ‖Φ 0‖ ≤ δ)
    (hlip : ∀ x y, ‖x‖ ≤ 2*δ → ‖y‖ ≤ 2*δ →
      ‖Φ x - Φ y‖ ≤ (1/2 : ℝ) * ‖x-y‖) :
    ∃ w, Φ w = w ∧ ‖w‖ ≤ 2*δ := by
  let S := Metric.closedBall (0 : E) (2*δ)
  have hS (x : E) : x ∈ S ↔ ‖x‖ ≤ 2*δ := by simp [S, Metric.mem_closedBall, dist_zero_right]
  have h0 : (0 : E) ∈ S := (hS _).2 (by simpa using (show 0 ≤ 2*δ by positivity))
  letI : Nonempty S := ⟨⟨0,h0⟩⟩
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  let Ψ : S → S := fun x => ⟨Φ x, (hS _).2 (by
    have h := hlip x 0 ((hS _).1 x.property) ((hS _).1 h0)
    rw [sub_zero] at h
    have ht := norm_add_le (Φ x - Φ 0) (Φ 0)
    rw [sub_add_cancel] at ht
    linarith [(hS _).1 x.property])⟩
  have hc : ContractingWith (1/2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (Φ x) (Φ y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist (x : E) (y : E)
    simpa [dist_eq_norm] using hlip x y ((hS _).1 x.property) ((hS _).1 y.property)
  let w := ContractingWith.fixedPoint Ψ hc
  refine ⟨w.val, ?_, (hS _).1 w.property⟩
  exact congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt Ψ hc)

#check Real.sqrt_le_iff
#check Filter.Tendsto.eventually_lt_const
#check ContractingWith.fixedPoint_isFixedPt
#check StronglyMeasurable.comp_measurable
#check StronglyMeasurable.const_smul
#check Measurable.pow_const
```
