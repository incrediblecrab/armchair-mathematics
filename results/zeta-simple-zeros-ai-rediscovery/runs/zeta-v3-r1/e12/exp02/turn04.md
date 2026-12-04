```lean
namespace DisplacedPoints

open Filter Topology Complex Set Metric

noncomputable section

abbrev value (t : ℝ) : ℂ := ((t^3 : ℝ) : ℂ) * I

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
    have hnorm : ‖F z‖ = t^3 := by
      simp [heq, value, norm_pow, Real.norm_eq_abs, abs_of_pos ht]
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
  have hcpt : IsCompact K' := by
    first
    | exact hK.inter_right (isOpen_iUnion hopen).isClosed_compl
    | exact hK.diff (isOpen_iUnion hopen)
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

end
end DisplacedPoints
```
