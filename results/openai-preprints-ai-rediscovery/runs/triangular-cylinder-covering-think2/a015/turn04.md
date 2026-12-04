```lean
open scoped ENNReal

def oppositeSlot (x : ℝ) : Set ℝ :=
  {s | x ≤ 2 * |s| ∧ 2 * |s| ≤ 1 + x}

def oppositeSlotRegion : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ oppositeSlot p.1 ∧ p.2.2 ∈ oppositeSlot (-p.1)}

theorem oppositeSlot_meas_pre {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p | b p ∈ oppositeSlot (a p)} := by
  exact (measurableSet_le ha (measurable_const.mul hb.abs)).inter
    (measurableSet_le (measurable_const.mul hb.abs) (measurable_const.add ha))

theorem oppositeSlotRegion_meas : MeasurableSet oppositeSlotRegion := by
  change MeasurableSet
    ({p : ℝ × ℝ × ℝ | p.2.1 ∈ oppositeSlot p.1} ∩
     {p : ℝ × ℝ × ℝ | p.2.2 ∈ oppositeSlot (-p.1)})
  exact (oppositeSlot_meas_pre (by fun_prop) (by fun_prop)).inter
    (oppositeSlot_meas_pre (by fun_prop) (by fun_prop))

theorem oppositeSlot_volume (x : ℝ) :
    volume (oppositeSlot x) = ENNReal.ofReal (1 + min x 0) := by
  by_cases hx : x ≤ 0
  · have H : oppositeSlot x = Icc (-(1+x)/2) ((1+x)/2) := by
      ext s
      simp only [oppositeSlot, mem_ofPred_eq, mem_Icc]
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      · rw [abs_of_nonpos hs]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [H, Real.volume_Icc, min_eq_left hx]
    congr 1 <;> ring
  · have hp : 0 < x := lt_of_not_ge hx
    have H : oppositeSlot x =
        Icc (-(1+x)/2) (-x/2) ∪ Icc (x/2) ((1+x)/2) := by
      ext s
      simp only [oppositeSlot, mem_ofPred_eq, mem_union, mem_Icc]
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs]
        constructor
        · rintro ⟨h₁,h₂⟩
          right
          constructor <;> linarith
        · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
      · rw [abs_of_nonpos hs]
        constructor
        · rintro ⟨h₁,h₂⟩
          left
          constructor <;> linarith
        · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
    have hd : Disjoint (Icc (-(1+x)/2) (-x/2)) (Icc (x/2) ((1+x)/2)) := by
      apply Set.disjoint_left.mpr
      intro s hs ht
      linarith [hs.2, ht.1]
    rw [H, measure_union hd measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      min_eq_right hp.le, show -x/2 - (-(1+x)/2) = 1/2 by ring,
      show (1+x)/2 - x/2 = 1/2 by ring,
      ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num

private theorem oppositeSlot_tent_integral :
    (∫⁻ x : ℝ, ENNReal.ofReal (1 - |x|)) = 1 := by
  have hc : Continuous (fun x : ℝ => 1 - |x|) := by fun_prop
  have hi := hc.intervalIntegrable (μ := volume) (-1) 1
  have ha : ∀ᵐ x ∂(volume.restrict (Ioc (-1:ℝ) 1)), 0 ≤ 1 - |x| := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc (-1:ℝ) 1) measurableSet_Ioc] with x hx
    exact sub_nonneg.mpr (abs_le.mpr ⟨hx.1.le, hx.2⟩)
  have hL : (∫ x : ℝ in (-1)..0, 1 - |x|) =
      ∫ x : ℝ in (-1)..0, 1 + x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    change 1 - |x| = 1 + x
    rw [abs_of_nonpos hx.2]
    ring
  have hR : (∫ x : ℝ in 0..1, 1 - |x|) =
      ∫ x : ℝ in 0..1, 1 - x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    change 1 - |x| = 1 - x
    rw [abs_of_nonneg hx.1]
  have hconst (a b : ℝ) : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a b :=
    continuous_const.intervalIntegrable a b
  have hid (a b : ℝ) : IntervalIntegrable (fun x : ℝ => x) volume a b :=
    continuous_id.intervalIntegrable a b
  have hval : (∫ x : ℝ in (-1)..1, 1 - |x|) = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-1) 0)
      (hc.intervalIntegrable (μ := volume) 0 1), hL, hR]
    rw [intervalIntegral.integral_add (hconst (-1) 0) (hid (-1) 0),
      intervalIntegral.integral_sub (hconst 0 1) (hid 0 1)]
    norm_num [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  calc
    _ = ∫⁻ x in Ioc (-1:ℝ) 1, ENNReal.ofReal (1 - |x|) := by
      rw [← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ Ioc (-1:ℝ) 1
      · simp [hx]
      · rw [indicator_of_notMem hx, ENNReal.ofReal_of_nonpos]
        by_cases hl : -1 < x
        · have hh : 1 < x := lt_of_not_ge (fun h => hx ⟨hl,h⟩)
          linarith [le_abs_self x]
        · linarith [neg_abs_le x, le_of_not_gt hl]
    _ = ENNReal.ofReal (∫ x : ℝ in (-1)..1, 1 - |x|) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact (ofReal_integral_eq_lintegral_ofReal hi.1 ha).symm
    _ = 1 := by rw [hval, ENNReal.ofReal_one]

private theorem oppositeSlot_secant {x y s t : ℝ}
    (hs : s ∈ oppositeSlot x) (ht : t ∈ oppositeSlot y) :
    |x-y| ≤ 1 + 2*|s-t| := by
  have h₁ : |s| ≤ |s-t| + |t| := by simpa using abs_add_le (s-t) t
  have h₂ : |t| ≤ |s-t| + |s| := by
    simpa [abs_sub_comm t s] using abs_add_le (t-s) s
  apply abs_le.mpr
  constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2, h₁, h₂]

theorem oppositeSlot_joint_certificate :
    ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
        oppositeSlotRegion = 1 ∧
    (∀ p ∈ oppositeSlotRegion, |p.2.1| ≤ (1+p.1)/2 ∧ |p.2.2| ≤ (1-p.1)/2) ∧
    (∀ x : ℝ, volume (oppositeSlot x) ≤ 1) ∧
    (∀ k l a b x y : ℝ,
      (x, a+k*x, b+l*x) ∈ oppositeSlotRegion →
      (y, a+k*y, b+l*y) ∈ oppositeSlotRegion →
      (1-2*min |k| |l|)*|x-y| ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.prod_apply oppositeSlotRegion_meas]
    change (∫⁻ x : ℝ, ((volume : Measure ℝ).prod volume)
      (oppositeSlot x ×ˢ oppositeSlot (-x))) = 1
    rw [← oppositeSlot_tent_integral]
    apply lintegral_congr
    intro x
    rw [Measure.prod_prod, oppositeSlot_volume, oppositeSlot_volume]
    rcases le_total 0 x with hx | hx
    · simp [min_eq_right hx, min_eq_left (neg_nonpos.mpr hx), abs_of_nonneg hx,
        sub_eq_add_neg]
    · simp [min_eq_left hx, min_eq_right (neg_nonneg.mpr hx), abs_of_nonpos hx]
  · intro p hp
    obtain ⟨hs,hw⟩ := hp
    constructor <;> linarith only [hs.2, hw.2]
  · intro x
    rw [oppositeSlot_volume, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right x (0:ℝ)])
  · intro k l a b x y hx hy
    have hs := oppositeSlot_secant hx.1 hy.1
    have hw := oppositeSlot_secant hx.2 hy.2
    change |x-y| ≤ 1 + 2*|(a+k*x)-(a+k*y)| at hs
    change |-x- -y| ≤ 1 + 2*|(b+l*x)-(b+l*y)| at hw
    rw [show (a+k*x)-(a+k*y) = k*(x-y) by ring, abs_mul] at hs
    rw [show -x- -y = -(x-y) by ring, abs_neg,
      show (b+l*x)-(b+l*y) = l*(x-y) by ring, abs_mul] at hw
    rcases le_total |k| |l| with h | h
    · rw [min_eq_left h]
      linarith only [hs]
    · rw [min_eq_right h]
      linarith only [hw]

private theorem oppositeSlot_span_price {S : Set ℝ} {d : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ d) :
    volume S ≤ ENNReal.ofReal d := by
  rcases S.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · simp [he]
  have hb : BddBelow S := ⟨z-d, fun x hx => by
    have H := (abs_le.mp (h x hx z hz)).1
    linarith⟩
  have hsub : S ⊆ Icc (sInf S) (sInf S + d) := by
    intro x hx
    refine ⟨csInf_le hb hx, ?_⟩
    have H : x-d ≤ sInf S := le_csInf ⟨z,hz⟩ fun y hy => by
      have hh := (abs_le.mp (h x hx y hy)).2
      linarith
    linarith
  calc
    _ ≤ volume (Icc (sInf S) (sInf S + d)) := measure_mono hsub
    _ = _ := by rw [Real.volume_Icc]; congr 1 <;> ring

private theorem oppositeSlot_rail_price (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    volume (oppositeSlotRegion ∩ ((fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)) ⁻¹' B)) ≤ volume B ∧
    volume (oppositeSlotRegion ∩ ((fun p : ℝ × ℝ × ℝ => (p.1,p.2.2)) ⁻¹' B)) ≤ volume B := by
  have H := oppositeSlot_joint_certificate.2.2.1
  constructor
  · change (volume.prod volume) _ ≤ (volume.prod volume) B
    rw [Measure.prod_apply (oppositeSlotRegion_meas.inter (hB.preimage (by fun_prop))),
      Measure.prod_apply hB]
    apply lintegral_mono
    intro x
    trans ((volume : Measure ℝ).prod volume) ((Prod.mk x ⁻¹' B) ×ˢ oppositeSlot (-x))
    · apply measure_mono
      intro p hp
      change (x,p) ∈ oppositeSlotRegion ∧ (x,p.1) ∈ B at hp
      exact ⟨hp.2,hp.1.2⟩
    · rw [Measure.prod_prod]
      calc
        volume (Prod.mk x ⁻¹' B) * volume (oppositeSlot (-x)) ≤
            volume (Prod.mk x ⁻¹' B) * 1 := by gcongr <;> exact H (-x)
        _ = _ := mul_one _
  · change (volume.prod volume) _ ≤ (volume.prod volume) B
    rw [Measure.prod_apply (oppositeSlotRegion_meas.inter (hB.preimage (by fun_prop))),
      Measure.prod_apply hB]
    apply lintegral_mono
    intro x
    trans ((volume : Measure ℝ).prod volume) (oppositeSlot x ×ˢ (Prod.mk x ⁻¹' B))
    · apply measure_mono
      intro p hp
      change (x,p) ∈ oppositeSlotRegion ∧ (x,p.2) ∈ B at hp
      exact ⟨hp.1.1,hp.2⟩
    · rw [Measure.prod_prod]
      calc
        volume (oppositeSlot x) * volume (Prod.mk x ⁻¹' B) ≤
            1 * volume (Prod.mk x ⁻¹' B) := by gcongr <;> exact H x
        _ = _ := one_mul _

private theorem oppositeSlot_tilt_price (k l : ℝ) (hd : 0 < 1-2*min |k| |l|)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    volume (oppositeSlotRegion ∩
      ((fun p : ℝ × ℝ × ℝ => (p.2.1-k*p.1,p.2.2-l*p.1)) ⁻¹' B)) ≤
      ENNReal.ofReal (1/(1-2*min |k| |l|)) * volume B := by
  let W := oppositeSlotRegion ∩
    ((fun p : ℝ × ℝ × ℝ => (p.2.1-k*p.1,p.2.2-l*p.1)) ⁻¹' B)
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p => (p.1,p.2+(k*p.1,l*p.1))
  have hW : MeasurableSet W := oppositeSlotRegion_meas.inter (hB.preimage (by fun_prop))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hFW := hW.preimage hF
  have hshift : volume W = volume (F ⁻¹' W) := by
    change (volume.prod volume) W = (volume.prod volume) (F ⁻¹' W)
    rw [Measure.prod_apply hW, Measure.prod_apply hFW]
    apply lintegral_congr
    intro x
    let E : Set (ℝ × ℝ) := Prod.mk x ⁻¹' W
    let v : ℝ × ℝ := (k*x,l*x)
    have hm : MeasurableSet E := hW.preimage (measurable_const.prodMk measurable_id)
    have ht : MeasurePreserving (fun q : ℝ × ℝ => q+v) volume volume :=
      measurePreserving_add_right volume v
    change volume E = volume ((fun q : ℝ × ℝ => q+v) ⁻¹' E)
    calc
      _ = (Measure.map (fun q : ℝ × ℝ => q+v) volume) E := by rw [ht.map_eq]
      _ = _ := Measure.map_apply ht.measurable hm
  let d := 1/(1-2*min |k| |l|)
  have hsect (q : ℝ × ℝ) (x : ℝ) (hx : (x,q) ∈ F ⁻¹' W) :
      (x,q.1+k*x,q.2+l*x) ∈ oppositeSlotRegion ∧ q ∈ B := by
    obtain ⟨h,h'⟩ := hx
    refine ⟨h, ?_⟩
    change ((q.1+k*x)-k*x,(q.2+l*x)-l*x) ∈ B at h'
    simpa using h'
  change volume W ≤ ENNReal.ofReal d * volume B
  rw [hshift]
  change (volume.prod volume) (F ⁻¹' W) ≤ _
  rw [Measure.prod_apply_symm hFW]
  calc
    _ ≤ ∫⁻ q : ℝ × ℝ, B.indicator (fun _ => ENNReal.ofReal d) q := by
      apply lintegral_mono
      intro q
      by_cases hq : q ∈ B
      · rw [indicator_of_mem hq]
        apply oppositeSlot_span_price
        intro x hx y hy
        apply (le_div_iff₀ hd).mpr
        simpa only [mul_comm |x-y|] using
          oppositeSlot_joint_certificate.2.2.2 k l q.1 q.2 x y
            (hsect q x hx).1 (hsect q y hy).1
      · rw [indicator_of_notMem hq]
        have he : (fun x : ℝ => (x,q)) ⁻¹' (F ⁻¹' W) = ∅ :=
          Set.Subset.antisymm (fun x hx => (hq (hsect q x hx).2).elim) (Set.empty_subset _)
        simp [he]
    _ = _ := by rw [lintegral_indicator hB]; simp

def oppositeSlotMenu (Q : (ℝ × ℝ × ℝ) → ℝ × ℝ) (d : ℝ) : Prop :=
  (Q = (fun p => (p.1,p.2.1)) ∧ d = 1) ∨
  (Q = (fun p => (p.1,p.2.2)) ∧ d = 1) ∨
  ∃ k l : ℝ, Q = (fun p => (p.2.1-k*p.1,p.2.2-l*p.1)) ∧
    0 < 1-2*min |k| |l| ∧ d = 1/(1-2*min |k| |l|)

theorem oppositeSlot_region_cover {m : ℕ}
    (Q : Fin m → (ℝ × ℝ × ℝ) → ℝ × ℝ) (B : Fin m → Set (ℝ × ℝ))
    (d : Fin m → ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hmenu : ∀ i, oppositeSlotMenu (Q i) (d i))
    (hcover : ∀ p ∈ oppositeSlotRegion, ∃ i, Q i p ∈ B i) :
    1 ≤ ∑ i, ENNReal.ofReal (d i) * volume (B i) := by
  let S (i : Fin m) := oppositeSlotRegion ∩ (Q i ⁻¹' B i)
  have hsub : oppositeSlotRegion ⊆ ⋃ i, S i := by
    intro p hp
    obtain ⟨i,hi⟩ := hcover p hp
    exact Set.mem_iUnion.mpr ⟨i,hp,hi⟩
  calc
    1 = volume oppositeSlotRegion := oppositeSlot_joint_certificate.1.symm
    _ ≤ volume (⋃ i, S i) := measure_mono hsub
    _ ≤ ∑ i, volume (S i) := by simpa only [tsum_fintype] using measure_iUnion_le S
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [S]
      rcases hmenu i with ⟨hQ,hd⟩ | ⟨hQ,hd⟩ | ⟨k,l,hQ,hpos,hd⟩
      · rw [hQ,hd,ENNReal.ofReal_one,one_mul]
        exact (oppositeSlot_rail_price _ (hB i)).1
      · rw [hQ,hd,ENNReal.ofReal_one,one_mul]
        exact (oppositeSlot_rail_price _ (hB i)).2
      · rw [hQ,hd]
        exact oppositeSlot_tilt_price k l hpos _ (hB i)

theorem oppositeSlot_quotient_cover {m : ℕ}
    (Q : Fin m → (ℝ × ℝ × ℝ) → ℝ × ℝ) (B : Fin m → Set (ℝ × ℝ))
    (d : Fin m → ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hmenu : ∀ i,
      (Q i = (fun p => (p.1,p.2.1)) ∧ d i = 1) ∨
      (Q i = (fun p => (p.1,p.2.2)) ∧ d i = 1) ∨
      ∃ k l : ℝ, Q i = (fun p => (p.2.1-k*p.1,p.2.2-l*p.1)) ∧
        0 < 1-2*min |k| |l| ∧ d i = 1/(1-2*min |k| |l|))
    (hcover : ∀ x s w : ℝ, |s| ≤ (1+x)/2 → |w| ≤ (1-x)/2 →
      ∃ i, Q i (x,s,w) ∈ B i) :
    1 ≤ ∑ i, ENNReal.ofReal (d i) * volume (B i) := by
  apply oppositeSlot_region_cover Q B d hB hmenu
  rintro ⟨x,s,w⟩ hp
  obtain ⟨hs,hw⟩ := oppositeSlot_joint_certificate.2.1 _ hp
  exact hcover x s w hs hw

theorem oppositeSlot_cross_price (k l : ℝ)
    (hmax : max |k| |l| ≤ 11/20) (hmin : min |k| |l| ≤ 1/20) :
    0 < 1-2*min |k| |l| ∧
    1/(1-2*min |k| |l|) ≤ 1/Real.sqrt (1/2+k^2+l^2) := by
  have hs : k^2+l^2 ≤ (11/20 : ℝ)^2+(1/20 : ℝ)^2 := by
    rcases le_total |k| |l| with h | h
    · rw [min_eq_left h] at hmin
      rw [max_eq_right h] at hmax
      nlinarith only [sq_abs k, sq_abs l,
        pow_le_pow_left₀ (abs_nonneg k) hmin 2, pow_le_pow_left₀ (abs_nonneg l) hmax 2]
    · rw [min_eq_right h] at hmin
      rw [max_eq_left h] at hmax
      nlinarith only [sq_abs k, sq_abs l,
        pow_le_pow_left₀ (abs_nonneg k) hmax 2, pow_le_pow_left₀ (abs_nonneg l) hmin 2]
  have hroot : Real.sqrt (1/2+k^2+l^2) ≤ 9/10 := by
    calc
      _ ≤ Real.sqrt ((9/10 : ℝ)^2) := Real.sqrt_le_sqrt (by linarith only [hs])
      _ = _ := Real.sqrt_sq (by norm_num)
  exact ⟨by linarith only [hmin], one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr (by positivity)) (by linarith only [hmin,hroot])⟩

theorem oppositeSlot_cross_cover {m : ℕ}
    (Q : Fin m → (ℝ × ℝ × ℝ) → ℝ × ℝ) (B : Fin m → Set (ℝ × ℝ))
    (price : Fin m → ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hmenu : ∀ i,
      (Q i = (fun p => (p.1,p.2.1)) ∧ 1 ≤ price i) ∨
      (Q i = (fun p => (p.1,p.2.2)) ∧ 1 ≤ price i) ∨
      ∃ k l : ℝ, Q i = (fun p => (p.2.1-k*p.1,p.2.2-l*p.1)) ∧
        max |k| |l| ≤ 11/20 ∧ min |k| |l| ≤ 1/20 ∧
        1/Real.sqrt (1/2+k^2+l^2) ≤ price i)
    (hcover : ∀ p ∈ oppositeSlotRegion, ∃ i, Q i p ∈ B i) :
    1 ≤ ∑ i, ENNReal.ofReal (price i) * volume (B i) := by
  have hex (i : Fin m) : ∃ t : ℝ, oppositeSlotMenu (Q i) t ∧ t ≤ price i := by
    rcases hmenu i with ⟨h,hp⟩ | ⟨h,hp⟩ | ⟨k,l,hQ,hmax,hmin,hp⟩
    · exact ⟨1, Or.inl ⟨h,rfl⟩, hp⟩
    · exact ⟨1, Or.inr (Or.inl ⟨h,rfl⟩), hp⟩
    · obtain ⟨hpos,hprice⟩ := oppositeSlot_cross_price k l hmax hmin
      exact ⟨_, Or.inr (Or.inr ⟨k,l,hQ,hpos,rfl⟩), hprice.trans hp⟩
  choose d hd hle using hex
  apply (oppositeSlot_region_cover Q B d hB hd hcover).trans
  apply Finset.sum_le_sum
  intro i _
  gcongr <;> exact hle i

theorem oppositeSlot_isometric_plane_area
    (e : EuclideanSpace ℝ (Fin 2) → Space) (he : Isometry e)
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure.euclideanHausdorffMeasure 2 (e '' A) = volume A := by
  calc
    _ = Measure.euclideanHausdorffMeasure 2 A := he.euclideanHausdorffMeasure_image A
    _ = volume A := by
      have hμ : (Measure.euclideanHausdorffMeasure
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) = volume :=
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      simpa using congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) => μ A) hμ

theorem oppositeSlot_perpendicular_chart_price
    (e : EuclideanSpace ℝ (Fin 2) → Space) (he : Isometry e)
    (D : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (hD : Measurable D)
    (j : ℝ≥0∞) (hj : Measure.map D volume = j • volume)
    (B : Set Space) (hB : MeasurableSet B) :
    volume ((e ∘ D) ⁻¹' B) ≤ j * Measure.euclideanHausdorffMeasure 2 B := by
  let A := e ⁻¹' B
  have hm : MeasurableSet A := hB.preimage he.continuous.measurable
  change volume (D ⁻¹' A) ≤ _
  rw [← Measure.map_apply hD hm, hj, Measure.smul_apply, smul_eq_mul]
  rw [← oppositeSlot_isometric_plane_area e he A]
  have hh : e '' A ⊆ B := Set.image_preimage_subset e B
  gcongr <;> exact measure_mono hh

/-- Only the image of the unit-mass witness, not the entire coordinate
tetrahedron, must lie in the body. `j i` is the inverse area Jacobian
of the quotient-to-perpendicular-plane chart. -/
theorem oppositeSlot_chart_Covers {K : Set Space} {m : ℕ}
    (c : Fin m → Cylinder) (hc : Covers K c)
    (F : (ℝ × ℝ × ℝ) → Space) (hK : ∀ p ∈ oppositeSlotRegion, F p ∈ K)
    (Q : Fin m → (ℝ × ℝ × ℝ) → ℝ × ℝ)
    (e : Fin m → EuclideanSpace ℝ (Fin 2) → Space)
    (D : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
    (j : Fin m → ℝ≥0∞)
    (he : ∀ i, Isometry (e i)) (hD : ∀ i, Measurable (D i))
    (hj : ∀ i, Measure.map (D i) volume = j i • volume)
    (hcoord : ∀ i p, p ∈ oppositeSlotRegion →
      projection (c i).axis (F p) = e i (D i (Q i p)))
    (r : ℝ) (hr : 0 ≤ r)
    (hcal : ∀ i, ∃ t : ℝ, oppositeSlotMenu (Q i) t ∧
      ENNReal.ofReal r * ENNReal.ofReal t * j i ≤ 1) :
    r ≤ totalArea c := by
  classical
  choose d hd hprice using hcal
  let B (i : Fin m) := (e i ∘ D i) ⁻¹' (c i).base
  have hm (i : Fin m) : MeasurableSet (B i) :=
    (c i).measurable.preimage ((he i).continuous.measurable.comp (hD i))
  have hcover (p : ℝ × ℝ × ℝ) (hp : p ∈ oppositeSlotRegion) :
      ∃ i, Q i p ∈ B i := by
    obtain ⟨i,hi⟩ := hc (F p) (hK p hp)
    rw [quarterGrid_carrier_eq_preimage] at hi
    change projection (c i).axis (F p) ∈ (c i).base at hi
    rw [hcoord i p hp] at hi
    exact ⟨i,hi⟩
  have H := oppositeSlot_region_cover Q B d hm hd hcover
  have hb (i : Fin m) :
      volume (B i) ≤ j i * Measure.euclideanHausdorffMeasure 2 (c i).base :=
    oppositeSlot_perpendicular_chart_price (e i) (he i) (D i) (hD i) (j i) (hj i)
      (c i).base (c i).measurable
  have hs : ENNReal.ofReal r ≤ ENNReal.ofReal (totalArea c) := by
    calc
      ENNReal.ofReal r = ENNReal.ofReal r * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal r * (∑ i, ENNReal.ofReal (d i) * volume (B i)) := by
        gcongr <;> exact H
      _ = ∑ i, ENNReal.ofReal r * (ENNReal.ofReal (d i) * volume (B i)) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ENNReal.ofReal r * (ENNReal.ofReal (d i) *
              (j i * Measure.euclideanHausdorffMeasure 2 (c i).base)) := by
            gcongr <;> exact hb i
          _ = (ENNReal.ofReal r * ENNReal.ofReal (d i) * j i) *
              Measure.euclideanHausdorffMeasure 2 (c i).base := by ac_rfl
          _ ≤ 1 * Measure.euclideanHausdorffMeasure 2 (c i).base := by
            gcongr <;> exact hprice i
          _ = _ := one_mul _
      _ = ENNReal.ofReal (totalArea c) := by
        unfold totalArea
        rw [ENNReal.ofReal_sum_of_nonneg]
        · exact Finset.sum_congr rfl fun i _ =>
            (ENNReal.ofReal_toReal (c i).finite_area).symm
        · exact fun i _ => ENNReal.toReal_nonneg
  have ht : 0 ≤ totalArea c :=
    Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  simpa only [ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal ht] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs)
```
