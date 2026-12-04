```lean
namespace ThirdOrderCells

open Set MeasureTheory Filter Topology

private theorem next_rolle {F G : ℝ → ℝ} {r x : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (hr : r ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hne : r ≠ x) (he : F r = F x) :
    ∃ y ∈ Icc (0 : ℝ) 1, y ≠ r ∧ G y = 0 := by
  have step (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
      (hab : a < b) (hv : F a = F b) :
      ∃ y ∈ Ioo a b, y ∈ Icc (0 : ℝ) 1 ∧ G y = 0 := by
    have sub : Icc a b ⊆ Icc (0 : ℝ) 1 :=
      fun _ ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope F G hab
      (fun t ht => (hd t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (sub ⟨ht.1.le, ht.2.le⟩))
    exact ⟨y, hy, sub ⟨hy.1.le, hy.2.le⟩, by simpa [hv] using hy'⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨y, hy, hyI, hz⟩ := step r x hr hx h he
    exact ⟨y, hyI, hy.1.ne', hz⟩
  · obtain ⟨y, hy, hyI, hz⟩ := step x r hx hr h he.symm
    exact ⟨y, hyI, hy.2.ne, hz⟩

theorem normalized_taylor {f g h j : ℝ → ℝ} {r : ℝ}
    (df : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (j t) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, |j t| ≤ 6)
    (hr : r ∈ Icc (0 : ℝ) 1) (hf₀ : f r = 0) (hg₀ : g r = 0) (hh₀ : h r = 0)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |f x| ≤ |x-r|^3 := by
  by_cases he : x = r
  · simp [he, hf₀]
  let k := f x / (x-r)^3
  have hk : k * (x-r)^3 = f x :=
    div_mul_cancel₀ _ (pow_ne_zero 3 (sub_ne_zero.mpr he))
  let F := fun t : ℝ => f t - k*(t-r)^3
  let G := fun t : ℝ => g t - (3*k)*(t-r)^2
  let H := fun t : ℝ => h t - (6*k)*(t-r)
  have dt (t : ℝ) : HasDerivAt (fun u : ℝ => u-r) 1 t := by
    simpa using (hasDerivAt_id t).sub_const r
  have dF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (G t) t := by
    convert (df t ht).sub (((dt t).pow 3).const_mul k) using 1 <;> dsimp [F, G] <;> ring
  have dG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt G (H t) t := by
    convert (dg t ht).sub (((dt t).pow 2).const_mul (3*k)) using 1 <;> dsimp [G, H] <;> ring
  have dH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt H (j t - 6*k) t := by
    convert (dh t ht).sub ((dt t).const_mul (6*k)) using 1 <;> ring
  have hFr : F r = 0 := by simp [F, hf₀]
  have hFx : F x = 0 := sub_eq_zero.mpr hk.symm
  have hGr : G r = 0 := by simp [G, hg₀]
  have hHr : H r = 0 := by simp [H, hh₀]
  obtain ⟨u, hu, hur, hGu⟩ := next_rolle dF hr hx (Ne.symm he) (hFr.trans hFx.symm)
  obtain ⟨v, hv, hvr, hHv⟩ := next_rolle dG hr hu (Ne.symm hur) (hGr.trans hGu.symm)
  obtain ⟨w, hw, _, hwj⟩ := next_rolle (G := fun t => j t - 6*k) dH hr hv (Ne.symm hvr)
    (hHr.trans hHv.symm)
  have hw' : j w = 6*k := sub_eq_zero.mp hwj
  have hb := hj w hw
  rw [hw', abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at hb
  have hk₁ : |k| ≤ 1 := by linarith only [hb]
  calc
    |f x| = |k| * |x-r|^3 := by rw [← hk, abs_mul, abs_pow]
    _ ≤ 1 * |x-r|^3 := mul_le_mul_of_nonneg_right hk₁ (by positivity)
    _ = _ := one_mul _

noncomputable def smallMass (f : ℝ → ℝ) : ℝ :=
  (volume {x ∈ Icc (0 : ℝ) 1 | |f x| ≤ 1/64}).toReal

theorem clipped_sublevel_length {f : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ |x-r|^3) :
    1/4 ≤ smallMass f := by
  let E := {x ∈ Icc (0 : ℝ) 1 | |f x| ≤ 1/64}
  change 1/4 ≤ (volume E).toReal
  have sub : E ⊆ Icc (0 : ℝ) 1 := fun _ hx => hx.1
  have hfin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono sub)
  have segment (a b : ℝ) (hlen : b-a = 1/4) (hs : Icc a b ⊆ E) :
      1/4 ≤ (volume E).toReal := by
    have hm := ENNReal.toReal_mono hfin (measure_mono hs)
    simpa only [Real.volume_Icc, hlen, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/4)]
      using hm
  have small (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hd : |x-r| ≤ 1/4) : x ∈ E := by
    refine ⟨hx, (hf x hx).trans ?_⟩
    calc
      |x-r|^3 ≤ (1/4 : ℝ)^3 := by gcongr
      _ = 1/64 := by norm_num
  by_cases h : r ≤ 3/4
  · apply segment r (r+1/4) (by ring)
    rintro x ⟨ha, hb⟩
    exact small x ⟨hr.1.trans ha, by linarith⟩ (abs_le.mpr ⟨by linarith, by linarith⟩)
  · apply segment (r-1/4) r (by ring)
    rintro x ⟨ha, hb⟩
    exact small x ⟨by linarith, hb.trans hr.2⟩ (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem quadratic_at_stationary_zero {f g h j : ℝ → ℝ} {r : ℝ}
    (df : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (j t) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, |j t| ≤ 6)
    (hr : r ∈ Icc (0 : ℝ) 1) (hf : f r = 0) (hg : g r = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f x - (h r / 2)*(x-r)^2| ≤ |x-r|^3 := by
  let F := fun t : ℝ => f t - (h r / 2)*(t-r)^2
  let G := fun t : ℝ => g t - h r*(t-r)
  let H := fun t : ℝ => h t - h r
  have dt (t : ℝ) : HasDerivAt (fun u : ℝ => u-r) 1 t := by
    simpa using (hasDerivAt_id t).sub_const r
  have dF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (G t) t := by
    convert (df t ht).sub (((dt t).pow 2).const_mul (h r / 2)) using 1 <;>
      dsimp [F,G] <;> ring
  have dG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt G (H t) t := by
    convert (dg t ht).sub ((dt t).const_mul (h r)) using 1 <;> dsimp [G,H] <;> ring
  have dH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt H (j t) t :=
    (dh t ht).sub_const _
  exact normalized_taylor dF dG dH hj hr (by simp [F,hf]) (by simp [G,hg]) (by simp [H])

theorem simple_or_cost {f g h j : ℝ → ℝ}
    (df : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (j t) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, |j t| ≤ 6)
    (hop : f 0 * f 1 < 0) :
    (∃ r ∈ Ioo (0 : ℝ) 1, f r = 0 ∧ g r ≠ 0) ∨ 1/4 ≤ smallMass f := by
  classical
  by_contra hboth
  have hn := not_or.mp hboth
  let I := Icc (0 : ℝ) 1
  have hz (x : ℝ) (hx : x ∈ I) (hf : f x = 0) : g x = 0 ∧ h x ≠ 0 := by
    have hx0 : x ≠ 0 := by rintro rfl; simp [hf] at hop
    have hx1 : x ≠ 1 := by rintro rfl; simp [hf] at hop
    have hg : g x = 0 := by
      by_contra hne
      exact hn.1 ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩, hf, hne⟩
    exact ⟨hg, fun he => hn.2 (clipped_sublevel_length hx
      (normalized_taylor df dg dh hj hx hf hg he))⟩
  let phase (t : ℝ) : ℝ := if 0 < f t ∨ (f t = 0 ∧ 0 < h t) then 1 else -1
  have hcont : ContinuousOn phase I := by
    intro x hx
    apply tendsto_const_nhds.congr'
    change ∀ᶠ y in 𝓝[I] x, phase x = phase y
    rcases lt_trichotomy (f x) 0 with hf | hf | hf
    · have he := (df x hx).continuousAt.continuousWithinAt (s := I)
      filter_upwards [he.tendsto.eventually (gt_mem_nhds hf)] with y hy
      change f y < 0 at hy
      simp [phase, hf.not_gt, hf.ne, hy.not_gt, hy.ne]
    · obtain ⟨hg, hh⟩ := hz x hx hf
      have hb := quadratic_at_stationary_zero df dg dh hj hx hf hg
      have ha : 0 < |h x / 2| := abs_pos.mpr (div_ne_zero hh (by norm_num))
      have near : ∀ᶠ y in 𝓝[I] x, y ∈ Metric.ball x |h x / 2| :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ ha)
      filter_upwards [near, self_mem_nhdsWithin] with y hy hyI
      by_cases hyx : y = x
      · simp [hyx]
      have hd : |y-x| < |h x / 2| := by simpa [Real.dist_eq] using hy
      have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hyx)
      have hc : |y-x|^3 = |y-x| * (y-x)^2 := calc
        _ = |y-x|^2 * |y-x| := pow_succ _ 2
        _ = _ := by rw [sq_abs, mul_comm]
      have hq := abs_le.mp (hb y hyI)
      rw [hc] at hq
      rcases lt_or_gt_of_ne hh with hm | hp
      · rw [abs_of_neg (by linarith : h x / 2 < 0)] at hd
        have hfy : f y < 0 := by
          nlinarith only [hq.2, mul_lt_mul_of_pos_right hd hsq]
        simp [phase, hf, hm.not_gt, hfy.not_gt, hfy.ne]
      · rw [abs_of_pos (by linarith : 0 < h x / 2)] at hd
        have hfy : 0 < f y := by
          nlinarith only [hq.1, mul_lt_mul_of_pos_right hd hsq]
        simp [phase, hf, hp, hfy]
    · have he := (df x hx).continuousAt.continuousWithinAt (s := I)
      filter_upwards [he.tendsto.eventually (lt_mem_nhds hf)] with y hy
      change 0 < f y at hy
      simp [phase, hf, hy]
  have hroot : (0 : ℝ) ∈ phase '' I := by
    by_cases hp : 0 < f 0
    · have hm : f 1 < 0 := lt_of_not_ge (fun h => hop.not_ge (mul_nonneg hp.le h))
      apply intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont
      constructor <;> norm_num [phase, hp, hm.not_gt, hm.ne]
    · have hm : f 0 < 0 := lt_of_le_of_ne (le_of_not_gt hp) (by intro he; simp [he] at hop)
      have hp' : 0 < f 1 :=
        lt_of_not_ge (fun h => hop.not_ge (mul_nonneg_of_nonpos_of_nonpos hm.le h))
      apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
      constructor <;> norm_num [phase, hp', hm.not_gt, hm.ne]
  obtain ⟨x, _, he⟩ := hroot
  dsimp [phase] at he
  split_ifs at he <;> norm_num at he

def simpleSet (T : ℝ) : Set ℂ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1/2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
    analyticOrderAt riemannZeta ρ = 1}

private theorem finite_simpleSet {T : ℝ} (hN : 0 < zeroCount T) : (simpleSet T).Finite := by
  classical
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  apply hfin.subset
  rintro ρ ⟨hz, _, hp, hT, ho⟩
  have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hp, hT⟩
  change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
  rw [Set.indicator_of_mem hm]
  simp [zetaZeroOrder, ho]

theorem block_bound {ι : Type*} {T : ℝ} (hN : 0 < zeroCount T)
    (s : Finset ι) (D : ι → Set ℂ) (f : ι → ℝ → ℝ)
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (halt : ∀ i ∈ s, (∃ ρ ∈ D i, ρ ∈ simpleSet T) ∨ 1/4 ≤ smallMass (f i)) :
    (s.card : ℝ) ≤ (simpleCriticalZeroCount T : ℝ) + 4 * ∑ i ∈ s, smallMass (f i) := by
  classical
  let P (i : ι) : Prop := ∃ ρ ∈ D i, ρ ∈ simpleSet T
  let good := s.filter P
  have hex (i : ↥good) : ∃ ρ ∈ D i.val, ρ ∈ simpleSet T :=
    (Finset.mem_filter.mp i.property).2
  choose x hxD hxS using hex
  have hinj : Function.Injective x := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) (hxD i) (he.symm ▸ hxD j)
  have hc : good.card ≤ simpleCriticalZeroCount T := calc
    good.card = (Set.range x).ncard := by
      simpa using (Set.ncard_range_of_injective hinj).symm
    _ ≤ (simpleSet T).ncard :=
      Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hxS i) (finite_simpleSet hN)
  have hi (i : ι) (his : i ∈ s) :
      (1 : ℝ) ≤ (if P i then 1 else 0) + 4 * smallMass (f i) := by
    by_cases hp : P i
    · rw [if_pos hp]
      have hpos : 0 ≤ smallMass (f i) := ENNReal.toReal_nonneg
      linarith
    · rw [if_neg hp, zero_add]
      have hm := (halt i his).resolve_left hp
      linarith
  have hid : (∑ i ∈ s, if P i then (1 : ℝ) else 0) = (good.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [good]
  have hsum : (s.card : ℝ) ≤ (good.card : ℝ) + 4 * ∑ i ∈ s, smallMass (f i) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
      hid, ← Finset.mul_sum] using Finset.sum_le_sum hi
  have hc' : (good.card : ℝ) ≤ (simpleCriticalZeroCount T : ℝ) := by exact_mod_cast hc
  linarith only [hsum, hc']

theorem sign_block_bound {ι : Type*} {T : ℝ} (hN : 0 < zeroCount T)
    (s : Finset ι) (D : ι → Set ℂ) (f g h j : ι → ℝ → ℝ)
    (hd : Pairwise fun i k => Disjoint (D i) (D k))
    (df : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f i) (g i t) t)
    (dg : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g i) (h i t) t)
    (dh : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (h i) (j i t) t)
    (hj : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, |j i t| ≤ 6)
    (hlift : ∀ i ∈ s, ∀ r ∈ Ioo (0 : ℝ) 1, f i r = 0 → g i r ≠ 0 →
      ∃ ρ ∈ D i, ρ ∈ simpleSet T) :
    ((s.filter (fun i => f i 0 * f i 1 < 0)).card : ℝ) ≤
      (simpleCriticalZeroCount T : ℝ) + 4 * ∑ i ∈ s, smallMass (f i) := by
  classical
  let c := s.filter (fun i => f i 0 * f i 1 < 0)
  have hc : c ⊆ s := Finset.filter_subset _ _
  have halt (i : ι) (hi : i ∈ c) :
      (∃ ρ ∈ D i, ρ ∈ simpleSet T) ∨ 1/4 ≤ smallMass (f i) := by
    have his := hc hi
    rcases simple_or_cost (df i his) (dg i his) (dh i his) (hj i his)
      (Finset.mem_filter.mp hi).2 with ⟨r, hr, hz, hg⟩ | hm
    · exact Or.inl (hlift i his r hr hz hg)
    · exact Or.inr hm
  have hb := block_bound hN c D f hd halt
  have hm : (∑ i ∈ c, smallMass (f i)) ≤ ∑ i ∈ s, smallMass (f i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => ENNReal.toReal_nonneg)
  change (c.card : ℝ) ≤ _
  linarith only [hb, hm]

theorem density_of_block_scores {q d : ℝ} (hq : 0 ≤ q)
    (M J : ℝ → ℕ) (mass : ℝ → ℝ)
    (hblock : ∀ᶠ T in Filter.atTop, 0 < zeroCount T →
      (J T : ℝ) ≤ simpleCriticalZeroCount T + 4 * mass T)
    (hscore : ∀ᶠ T in Filter.atTop, q * (M T : ℝ) ≤ J T - 4 * mass T)
    (hmesh : ∀ᶠ T in Filter.atTop, d * (zeroCount T : ℝ) ≤ M T) :
    SimpleCriticalLowerDensityAtLeast (d*q) := by
  intro ε hε
  filter_upwards [hblock, hscore, hmesh] with T hb hs hm
  by_cases hN : 0 < zeroCount T
  · have hh := mul_le_mul_of_nonneg_left hm hq
    have he := mul_nonneg hε.le (Nat.cast_nonneg (zeroCount T) (α := ℝ))
    nlinarith only [hb hN, hs, hh, he]
  · have hz : zeroCount T = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end ThirdOrderCells
```
