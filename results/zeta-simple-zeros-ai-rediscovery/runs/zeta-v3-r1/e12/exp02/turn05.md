```lean
namespace DisplacedPoints

open Filter Topology Complex Set Metric

noncomputable section

abbrev value (t : ℝ) : ℂ := ((t^3 : ℝ) : ℂ) * I

theorem exists_nonvanishing_cone (r : ℝ) (m : ℕ) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, ‖z - r‖ < d →
      |z.im| < d * |z.re - r| → ((z - r)^m * g z).re ≠ 0 := by
  let p₀ : ℂ × ℝ := ((r : ℂ), 0)
  let f : ℂ × ℝ → ℝ := fun p => ((1 + (p.2 : ℂ) * I)^m * g p.1).re
  have hlin : Continuous (fun p : ℂ × ℝ => 1 + (p.2 : ℂ) * I) := by fun_prop
  have hg₁ : ContinuousAt (fun p : ℂ × ℝ => g p.1) p₀ :=
    (show ContinuousAt g p₀.1 from hg).comp
      (show ContinuousAt (Prod.fst : ℂ × ℝ → ℂ) p₀ from continuousAt_fst)
  have hc : ContinuousAt f p₀ :=
    Complex.continuous_re.continuousAt.comp ((hlin.continuousAt.pow m).mul hg₁)
  have hf : f p₀ ≠ 0 := by simpa [f, p₀] using ha
  have hev : ∀ᶠ p in 𝓝 p₀, f p ≠ 0 := hc.eventually_ne hf
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨d, hd, ?_⟩
  intro z hz hthin
  have hx : z.re - r ≠ 0 := by
    intro he
    rw [he, abs_zero, mul_zero] at hthin
    exact (abs_nonneg _).not_gt hthin
  have hs : |z.im / (z.re - r)| < d := by
    rwa [abs_div, div_lt_iff₀ (abs_pos.mpr hx)]
  have hw : f (z, z.im / (z.re - r)) ≠ 0 := by
    apply hball
    change max (dist z (r : ℂ)) (dist (z.im / (z.re - r)) 0) < d
    exact max_lt (by rwa [dist_eq_norm]) (by rwa [Real.dist_eq, sub_zero])
  have hfac : z - (r : ℂ) = ((z.re - r : ℝ) : ℂ) *
      (1 + ((z.im / (z.re - r) : ℝ) : ℂ) * I) := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, mul_one, sub_zero, zero_add, add_zero] <;> field_simp [hx]
  have heval : ((z - r)^m * g z).re =
      (z.re - r)^m * f (z, z.im / (z.re - r)) := by
    rw [hfac, mul_pow, mul_assoc, ← Complex.ofReal_pow]
    simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [heval]
  exact mul_ne_zero (pow_ne_zero _ hx) hw

theorem multiple_root_bound (r : ℝ) {m : ℕ} (hm : 2 ≤ m) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ (z : ℂ) (η : ℝ), ‖z-r‖ < R →
      (z-r)^m * g z = (η : ℂ)*I → |η| ≤ C * |z.im|^2 := by
  obtain ⟨d, hd, hcone⟩ := exists_nonvanishing_cone r m hg ha
  have hloc : ∀ᶠ z in 𝓝 (r : ℂ), ‖g z‖ < ‖g r‖ + 1 :=
    hg.norm.eventually (Iio_mem_nhds (by linarith : ‖g r‖ < ‖g r‖ + 1))
  obtain ⟨b, hb, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  refine ⟨min d (min b 1), (1/d+1)^2 * (‖g r‖+1),
    lt_min hd (lt_min hb zero_lt_one), by positivity, ?_⟩
  intro z η hz he
  obtain ⟨hzd, hzb, hz₁⟩ := (show ‖z-(r:ℂ)‖ < d ∧ ‖z-(r:ℂ)‖ < b ∧
      ‖z-(r:ℂ)‖ < 1 by simpa only [lt_min_iff] using hz)
  have hgB : ‖g z‖ < ‖g r‖+1 := hball (by rwa [dist_eq_norm])
  have hzero : ((z-r)^m * g z).re = 0 := by rw [he]; simp
  have hy : d * |z.re-r| ≤ |z.im| :=
    le_of_not_gt (fun ht => hcone z hzd ht hzero)
  have hx : |z.re-r| ≤ |z.im| / d := (le_div_iff₀ hd).mpr (by rwa [mul_comm])
  have htri (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := calc
    ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * I‖ := congrArg norm (Complex.re_add_im w).symm
    _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * I‖ := norm_add_le _ _
    _ = _ := by simp [Real.norm_eq_abs]
  have hnorm : ‖z-(r:ℂ)‖ ≤ (1/d+1)*|z.im| := calc
    _ ≤ |z.re-r| + |z.im| := by
      simpa only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero] using htri (z - (r : ℂ))
    _ ≤ |z.im| / d + |z.im| := add_le_add hx le_rfl
    _ = _ := by ring
  have hp : ‖z-(r:ℂ)‖^m ≤ ‖z-(r:ℂ)‖^2 :=
    pow_le_pow_of_le_one (norm_nonneg _) hz₁.le hm
  have hsq : ‖z-(r:ℂ)‖^2 ≤ ((1/d+1)*|z.im|)^2 := by gcongr
  calc
    |η| = ‖z-(r:ℂ)‖^m * ‖g z‖ := by
      simpa [norm_mul, norm_pow, Real.norm_eq_abs] using (congrArg norm he).symm
    _ ≤ ((1/d+1)*|z.im|)^2 * (‖g r‖+1) :=
      mul_le_mul (hp.trans hsq) hgB.le (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem multiple_root_exclusion (r : ℝ) {m : ℕ} (hm : 2 ≤ m) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ z : ℂ,
      ‖z-r‖ < R → |z.im| ≤ t^2 → (z-r)^m * g z ≠ value t := by
  obtain ⟨R, C, hR, hC, H⟩ := multiple_root_bound r hm hg ha
  refine ⟨R, 1/C, hR, by positivity, ?_⟩
  intro t ht hδ z hz hthin he
  have hbound := H z (t^3) hz he
  rw [abs_of_pos (pow_pos ht 3)] at hbound
  have hs : |z.im|^2 ≤ (t^2)^2 := by gcongr
  have hh := hbound.trans (mul_le_mul_of_nonneg_left hs hC.le)
  have hc : t*C < 1 := (lt_div_iff₀ hC).mp hδ
  nlinarith only [mul_lt_mul_of_pos_right hc (pow_pos ht 3), hh]

theorem simple_root_lift (r : ℝ) {F g : ℂ → ℂ} {a : ℂ}
    (hd : HasStrictDerivAt F a (r : ℂ)) (ha : a ≠ 0)
    (hg : ContinuousAt g (r : ℂ)) (hu : g r ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 (r : ℂ), F z = (z-r)*g z) :
    ∃ R > 0, ∀ U ∈ 𝓝 (r : ℂ), ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ z ∈ U, |z.im| < t^2 ∧ F z = value t ∧
        ∀ w : ℂ, ‖w-r‖ < R → F w = value t → w = z := by
  let G := HasStrictDerivAt.localInverse F a (r : ℂ) hd ha
  have hl : ∀ᶠ z in 𝓝 (r : ℂ), G (F z) = z := hd.eventually_left_inverse ha
  have hzero : F (r : ℂ) = 0 := by simpa using hfac.self_of_nhds
  have hG0 : G (F r) = (r : ℂ) := hl.self_of_nhds
  have hGc : Tendsto G (𝓝 (F r)) (𝓝 (G (F r))) :=
    (hd.to_localInverse ha).hasDerivAt.continuousAt
  rw [hG0, hzero] at hGc
  have hr : ∀ᶠ w in 𝓝 (F r), F (G w) = w := hd.eventually_right_inverse ha
  rw [hzero] at hr
  obtain ⟨R, hR, hleft⟩ := Metric.eventually_nhds_iff.mp hl
  refine ⟨R, hR, ?_⟩
  intro U hU
  have hvC : Continuous value := by unfold value; fun_prop
  have hv : Tendsto value (𝓝 0) (𝓝 0) := by simpa [value] using hvC.tendsto 0
  have hvG : Tendsto (fun t => G (value t)) (𝓝 (0 : ℝ)) (𝓝 (r : ℂ)) := hGc.comp hv
  have hpos := norm_pos_iff.mpr hu
  have hlow : ∀ᶠ z in 𝓝 (r : ℂ), ‖g r‖/2 < ‖g z‖ :=
    hg.norm.eventually (Ioi_mem_nhds (by linarith : ‖g r‖/2 < ‖g r‖))
  have hev : ∀ᶠ t : ℝ in 𝓝 0, F (G (value t)) = value t ∧ G (value t) ∈ U ∧
      F (G (value t)) = (G (value t)-r)*g (G (value t)) ∧ ‖g r‖/2 < ‖g (G (value t))‖ :=
    (hv.eventually hr).and ((hvG.eventually hU).and
      ((hvG.eventually hfac).and (hvG.eventually hlow)))
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min e (‖g r‖/2), lt_min he (half_pos hpos), ?_⟩
  intro t ht htδ
  obtain ⟨hte, htg⟩ := lt_min_iff.mp htδ
  obtain ⟨hvz, hzU, hzf, hzlow⟩ := hball
    (show dist t 0 < e by simpa [Real.dist_eq, abs_of_pos ht] using hte)
  let z := G (value t)
  have hnorm : ‖z-(r:ℂ)‖ * ‖g z‖ = t^3 := by
    simpa [value, z, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos ht] using
      congrArg norm (hzf.symm.trans hvz)
  have hlt : ‖z-(r:ℂ)‖ < t^2 := by
    by_contra! hle
    have H := mul_le_mul_of_nonneg_right hle (norm_nonneg (g z))
    have hg' : t < ‖g z‖ := htg.trans hzlow
    nlinarith only [hnorm, H, mul_lt_mul_of_pos_left hg' (sq_pos_of_pos ht)]
  have him : |z.im| ≤ ‖z-(r:ℂ)‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      Complex.abs_im_le_norm (z-(r:ℂ))
  refine ⟨z, hzU, him.trans_lt hlt, hvz, ?_⟩
  intro w hw heq
  have H := hleft (show dist w (r:ℂ) < R by rwa [dist_eq_norm])
  simpa only [heq] using H.symm

theorem compact_exclusion {F : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hF : ContinuousOn F K) (hn : ∀ z ∈ K, z.im = 0 → F z ≠ 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ∀ z ∈ K, |z.im| ≤ t^2 → F z ≠ value t := by
  by_cases hem : K.Nonempty
  · let f : ℂ → ℝ := fun z => |z.im| + ‖F z‖
    have hf : ContinuousOn f K := Complex.continuous_im.abs.continuousOn.add hF.norm
    obtain ⟨c, hc, hmin⟩ := hK.exists_isMinOn hem hf
    have hpos : 0 < f c := by
      by_cases hi : c.im = 0
      · simpa [f, hi] using norm_pos_iff.mpr (hn c hc hi)
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hi) (norm_nonneg _)
    refine ⟨min 1 (f c / 2), lt_min zero_lt_one (half_pos hpos), ?_⟩
    intro t ht htδ z hz hthin heq
    obtain ⟨ht1, htc⟩ := lt_min_iff.mp htδ
    have hm : f c ≤ f z := hmin hz
    have hnorm : ‖F z‖ = t^3 := by simp [heq, value, norm_pow, Real.norm_eq_abs, abs_of_pos ht]
    have hub : f z ≤ t^2+t^3 := add_le_add hthin hnorm.le
    nlinarith only [hm, hub, htc, mul_nonneg ht.le (sub_nonneg.mpr ht1.le),
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1.le)]
  · exact ⟨1, zero_lt_one, fun _ _ _ z hz => (hem ⟨z, hz⟩).elim⟩

private theorem eventually_small {d : ℝ} {Q : ℝ → Prop} (hd : 0 < d)
    (h : ∀ t, 0 < t → t < d → Q t) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Q t := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), t < d := Iio_mem_nhds hd
  filter_upwards [hp, he.filter_mono nhdsWithin_le_nhds] with t ht htd
  exact h t ht htd

def bandFiber (F : ℂ → ℂ) (K : Set ℂ) (t : ℝ) : Set ℂ :=
  {z | z ∈ K ∧ |z.im| ≤ t^2 ∧ F z = value t}

theorem fixed_band_of_local_counts {ι : Type*} [Finite ι] {F : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hF : ContinuousOn F K) (c : ι → ℂ) (hinj : Function.Injective c)
    (hc : ∀ i, c i ∈ interior K)
    (hcover : ∀ z ∈ K, z.im = 0 → F z = 0 → ∃ i, c i = z) (P : ι → Prop)
    (hreg : ∀ i, P i → ∀ᶠ z in 𝓝 (c i), deriv F z ≠ 0)
    (hs : ∀ i, P i → ∃ R > 0, ∀ U ∈ 𝓝 (c i), ∃ δ > 0,
      ∀ t : ℝ, 0 < t → t < δ → ∃ z ∈ U, |z.im| < t^2 ∧ F z = value t ∧
        ∀ w : ℂ, ‖w-c i‖ < R → F w = value t → w = z)
    (hm : ∀ i, ¬ P i → ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ z : ℂ, ‖z-c i‖ < R → |z.im| ≤ t^2 → F z ≠ value t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (bandFiber F K t).ncard = Nat.card {i // P i} ∧
      ∀ z ∈ bandFiber F K t, z ∈ interior K ∧ |z.im| < t^2 ∧ deriv F z ≠ 0 := by
  classical
  let cell (i : ι) : Set ℂ := {z | ∀ j, i ≠ j → dist z (c i) < dist z (c j)}
  have hcell (i : ι) : cell i ∈ 𝓝 (c i) := by
    change ∀ᶠ z in 𝓝 (c i), ∀ j, i ≠ j → dist z (c i) < dist z (c j)
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · have hlt : ∀ᶠ z in 𝓝 (c i), dist z (c i) < dist z (c j) :=
        (isOpen_lt (continuous_id.dist continuous_const)
          (continuous_id.dist continuous_const)).mem_nhds (by
            simpa using dist_pos.mpr (hinj.ne hij))
      exact hlt.mono fun _ h _ => h
  have radius (i : ι) (R : ℝ) (hR : 0 < R) :
      ∃ e > 0, ball (c i) e ⊆ cell i ∩ ball (c i) R :=
    Metric.mem_nhds_iff.mp (inter_mem (hcell i) (ball_mem_nhds _ hR))
  let L (i : ι) (V : Set ℂ) (t : ℝ) : Prop :=
    (P i → ∃ z ∈ V, z ∈ interior K ∧ |z.im| < t^2 ∧ F z = value t ∧
      deriv F z ≠ 0 ∧ ∀ w ∈ V, F w = value t → w = z) ∧
    (¬ P i → ∀ w ∈ V, |w.im| ≤ t^2 → F w ≠ value t)
  have chart (i : ι) : ∃ V : Set ℂ, IsOpen V ∧ c i ∈ V ∧ V ⊆ cell i ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), L i V t := by
    by_cases hi : P i
    · obtain ⟨R, hR, H⟩ := hs i hi
      obtain ⟨e, he, hsub⟩ := radius i R hR
      let V := ball (c i) e
      refine ⟨V, isOpen_ball, mem_ball_self he, fun z hz => (hsub hz).1, ?_⟩
      have hU : V ∩ (interior K ∩ {z | deriv F z ≠ 0}) ∈ 𝓝 (c i) :=
        inter_mem (ball_mem_nhds _ he) (inter_mem (isOpen_interior.mem_nhds (hc i)) (hreg i hi))
      obtain ⟨d, hd, H'⟩ := H _ hU
      apply eventually_small hd
      intro t ht htd
      obtain ⟨z, hz, hthin, hv, huniq⟩ := H' t ht htd
      refine ⟨fun _ => ⟨z, hz.1, hz.2.1, hthin, hv, hz.2.2, ?_⟩, fun h => (h hi).elim⟩
      intro w hw heq
      exact huniq w (by simpa only [Metric.mem_ball, dist_eq_norm] using (hsub hw).2) heq
    · obtain ⟨R, d, hR, hd, H⟩ := hm i hi
      obtain ⟨e, he, hsub⟩ := radius i R hR
      refine ⟨ball (c i) e, isOpen_ball, mem_ball_self he, fun z hz => (hsub hz).1, ?_⟩
      apply eventually_small hd
      intro t ht htd
      refine ⟨fun h => (hi h).elim, ?_⟩
      intro _ z hz hthin
      exact H t ht htd z (by simpa only [Metric.mem_ball, dist_eq_norm] using (hsub hz).2) hthin
  choose U hopen hcen hsub hlocal using chart
  let K' := K \ ⋃ i, U i
  have hcpt : IsCompact K' := hK.inter_right (isOpen_iUnion hopen).isClosed_compl
  have hnon : ∀ z ∈ K', z.im = 0 → F z ≠ 0 := by
    intro z hz hzi hz0
    obtain ⟨i, rfl⟩ := hcover z hz.1 hzi hz0
    exact hz.2 (mem_iUnion.mpr ⟨i, hcen i⟩)
  obtain ⟨δ, hδ, hout⟩ := compact_exclusion hcpt (hF.mono (fun _ hz => hz.1)) hnon
  filter_upwards [Filter.eventually_all.mpr hlocal, eventually_small hδ hout] with t ht haway
  choose x hxU hxK hxthin hxF hxreg huniq using fun i : {j // P j} => (ht i.1).1 i.2
  have hmem (i : {j // P j}) : x i ∈ bandFiber F K t :=
    ⟨interior_subset (hxK i), (hxthin i).le, hxF i⟩
  have hsur (z : ℂ) (hz : z ∈ bandFiber F K t) : ∃ i, x i = z := by
    have hex : z ∈ ⋃ j, U j := by
      by_contra hn
      exact haway z ⟨hz.1, hn⟩ hz.2.1 hz.2.2
    obtain ⟨j, hj⟩ := mem_iUnion.mp hex
    by_cases hp : P j
    · exact ⟨⟨j, hp⟩, (huniq ⟨j, hp⟩ z hj hz.2.2).symm⟩
    · exact ((ht j).2 hp z hj hz.2.1 hz.2.2).elim
  have hxi : Function.Injective x := by
    intro i j he
    apply Subtype.ext
    by_contra hij
    have h₁ := (hsub i.1 (hxU i)) j.1 hij
    have h₂ := (hsub j.1 (hxU j)) i.1 (Ne.symm hij)
    rw [he] at h₁
    exact (not_lt_of_ge h₁.le) h₂
  constructor
  · have heq : bandFiber F K t = range x :=
      Subset.antisymm (fun z hz => hsur z hz) (by rintro _ ⟨i, rfl⟩; exact hmem i)
    rw [heq, Set.ncard_range_of_injective hxi]
  · intro z hz
    obtain ⟨i, rfl⟩ := hsur z hz
    exact ⟨hxK i, hxthin i, hxreg i⟩

theorem unit_re_ne (r : ℝ) (m : ℕ) {F g : ℂ → ℂ}
    (hreal : ∀ x : ℝ, (F x).im = 0)
    (hg : ContinuousAt g (r : ℂ)) (hu : g r ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 (r : ℂ), F z = (z-r)^m*g z) :
    (g r).re ≠ 0 := by
  intro hr
  have hi : (g r).im ≠ 0 := fun he => hu (Complex.ext hr he)
  have hc : ContinuousAt (fun z => (g z).im) (r : ℂ) :=
    Complex.continuous_im.continuousAt.comp hg
  obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.mp (hfac.and (hc.eventually_ne hi))
  let x := r + d/2
  have hx : 0 < x-r := by dsimp [x]; linarith
  have hdist : dist (x : ℂ) (r : ℂ) < d := by
    rw [dist_eq_norm, ← Complex.ofReal_sub]
    simpa [Real.norm_eq_abs, abs_of_pos hx] using (show x-r < d by dsimp [x]; linarith)
  obtain ⟨hf, hgi⟩ := H hdist
  have Hz := hreal x
  rw [hf, ← Complex.ofReal_sub, ← Complex.ofReal_pow] at Hz
  exact mul_ne_zero (pow_ne_zero m hx.ne') hgi (by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using Hz)

theorem fixed_band {F : ℂ → ℂ} {K : Set ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hnz : ∃ b, F b ≠ 0)
    (hreal : ∀ x : ℝ, (F x).im = 0) (hK : IsCompact K)
    (hboundary : ∀ z ∈ K, z.im = 0 → F z = 0 → z ∈ interior K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (bandFiber F K t).ncard =
        {z : ℂ | z ∈ K ∧ z.im = 0 ∧ F z = 0 ∧ analyticOrderAt F z = 1}.ncard ∧
      ∀ z ∈ bandFiber F K t, z ∈ interior K ∧ |z.im| < t^2 ∧ deriv F z ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := hnz
  have hA (z : ℂ) : AnalyticAt ℂ F z := hF z (mem_univ _)
  have ord (z : ℂ) : ∃ n : ℕ, (n : ℕ∞) = analyticOrderAt F z := by
    apply WithTop.ne_top_iff_exists.mp
    intro ht
    exact hb (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z) (analyticOrderAt_eq_top.mp ht) (mem_univ b))
  choose m hm using ord
  have hm0 (z : ℂ) (hz : F z = 0) : m z ≠ 0 := by
    intro he
    have ho : analyticOrderAt F z = 0 := by simp [← hm z, he]
    exact (analyticOrderAt_eq_zero.mp ho).elim (fun h => h (hA z)) (fun h => h hz)
  let S : Set ℂ := {z | z ∈ K ∧ z.im = 0 ∧ F z = 0}
  let D := MeromorphicOn.divisor F K
  have hFK : AnalyticOnNhd ℂ F K := fun z _ => hA z
  have hD (z : ℂ) (hz : z ∈ K) : D z = (m z : ℤ) := by
    change MeromorphicOn.divisor F K z = _
    rw [hFK.meromorphicOn.divisor_apply hz, (hA z).meromorphicOrderAt_eq, ← hm z]
    rfl
  have hfin : S.Finite := (D.finiteSupport hK).subset (by
    intro z hz
    change D z ≠ 0
    rw [hD z hz.1]
    exact_mod_cast hm0 z hz.2.2)
  letI : Finite S := hfin
  let r (i : S) := i.val.re
  have hrc (i : S) : ((r i : ℝ) : ℂ) = i.val := Complex.ext rfl i.property.2.1.symm
  let P (i : S) := analyticOrderAt F i.val = 1
  have h1 (i : S) : P i ↔ m i.val = 1 := by
    change analyticOrderAt F i.val = 1 ↔ _
    rw [← hm i.val]
    first | simp | exact_mod_cast Iff.rfl
  have hunit (i : S) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g i.val ∧ g i.val ≠ 0 ∧
      F =ᶠ[𝓝 i.val] fun z => (z-i.val)^(m i.val)*g z := by
    simpa only [smul_eq_mul] using
      (hA i.val).analyticOrderAt_eq_natCast.mp (hm i.val).symm
  choose g hg hu hfac using hunit
  have hlin (i : S) (hi : P i) : F =ᶠ[𝓝 i.val] fun z => (z-i.val)*g i z := by
    simpa only [(h1 i).mp hi, pow_one] using hfac i
  have hder (i : S) (hi : P i) : deriv F i.val = g i i.val := by
    have hd : HasDerivAt (fun z : ℂ => z-i.val) 1 i.val := by
      simpa using (hasDerivAt_id i.val).sub_const i.val
    apply (hlin i hi).deriv.self_of_nhds.trans
    simpa using (hd.mul (hg i).differentiableAt.hasDerivAt).deriv
  have hne (i : S) (hi : P i) : deriv F i.val ≠ 0 := by
    rw [hder i hi]
    exact hu i
  have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), (bandFiber F K t).ncard = Nat.card {i // P i} ∧
      ∀ z ∈ bandFiber F K t, z ∈ interior K ∧ |z.im| < t^2 ∧ deriv F z ≠ 0 := by
    apply fixed_band_of_local_counts hK (fun z _ => (hA z).continuousAt.continuousWithinAt)
      (fun i : S => i.val) Subtype.val_injective
      (fun i => hboundary _ i.property.1 i.property.2.1 i.property.2.2)
      (fun z hz he hf => ⟨⟨z, hz, he, hf⟩, rfl⟩) P
    · intro i hi
      exact (hA i.val).deriv.continuousAt.eventually_ne (hne i hi)
    · intro i hi
      have hs : HasStrictDerivAt F (deriv F i.val) i.val := by
        first
        | exact (hA i.val).hasStrictDerivAt
        | have hc : ContDiffAt ℂ 1 F i.val := by
            first | exact (hA i.val).contDiffAt | exact (hA i.val).contDiffAt.of_le (by simp)
          first
          | exact hc.hasStrictDerivAt (le_refl _)
          | exact hc.hasStrictDerivAt
          | exact hc.hasStrictFDerivAt (le_refl _) | exact?
      have lift := simple_root_lift (r i) (F := F) (g := g i) (a := deriv F i.val)
      rw [hrc i] at lift
      exact lift hs (hne i hi) (hg i).continuousAt (hu i) (hlin i hi)
    · intro i hi
      have htwo : 2 ≤ m i.val := by
        have h₀ := hm0 i.val i.property.2.2
        have h₁ := mt (h1 i).mpr hi
        omega
      have hunitre := unit_re_ne (r i) (m i.val) (g := g i) hreal
      rw [hrc i] at hunitre
      have Hex := multiple_root_exclusion (r i) (g := g i) htwo
      rw [hrc i] at Hex
      obtain ⟨R, d, hR, hd, hexc⟩ := Hex (hg i).continuousAt
        (hunitre (hg i).continuousAt (hu i) (hfac i))
      obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.mp (hfac i)
      refine ⟨min R e, d, lt_min hR he, hd, ?_⟩
      intro t ht htd z hz hthin hv
      obtain ⟨hzR, hze⟩ := lt_min_iff.mp hz
      exact hexc t ht htd z hzR hthin
        ((hball (show dist z i.val < e by rwa [dist_eq_norm])).symm.trans hv)
  let eqv : {i : S // P i} ≃
      {z : ℂ // z ∈ K ∧ z.im = 0 ∧ F z = 0 ∧ analyticOrderAt F z = 1} :=
    { toFun := fun i => ⟨i.1.val, i.1.property.1, i.1.property.2.1, i.1.property.2.2, i.2⟩
      invFun := fun z => ⟨⟨z.val, z.2.1, z.2.2.1, z.2.2.2.1⟩, z.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  filter_upwards [H] with t ht
  exact ⟨ht.1.trans (Nat.card_congr eqv), ht.2⟩

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end
end DisplacedPoints
```
