```lean
namespace ZetaUnsmoothing

open Filter
open scoped Topology

noncomputable section

def K (u y : ℝ) : ℝ := Real.exp (-Real.log 2 * y / u)

def simpleSet : Set ℂ :=
  {z | IsNontrivialZero z ∧ z.re = 1/2 ∧ 0 < z.im ∧ analyticOrderAt riemannZeta z = 1}

def totalTerm (u : ℝ) (z : ℂ) : ℝ := (TwoSampleCount.weight z : ℝ) * K u z.im

def simpleTerm (u : ℝ) : ℂ → ℝ := simpleSet.indicator (fun z => K u z.im)

def L (u : ℝ) : ℝ := ∑' z : ℂ, totalTerm u z
def B (u : ℝ) : ℝ := ∑' z : ℂ, simpleTerm u z

theorem K_anti {u x y : ℝ} (hu : 0 < u) (hxy : x ≤ y) : K u y ≤ K u x := by
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))) hu.le

theorem K_le_one {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) : K u y ≤ 1 := by
  simpa only [K, mul_zero, zero_div, Real.exp_zero] using K_anti hu hy

theorem K_scale (u y : ℝ) (k : ℕ) : K (u / (k : ℝ)) y = (K u y)^k := by
  unfold K
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] <;> ring

theorem totalTerm_nonneg (u : ℝ) (z : ℂ) : 0 ≤ totalTerm u z :=
  mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem weight_of_mem {T : ℝ} {z : ℂ} (hz : z ∈ nontrivialZerosUpTo T) :
    TwoSampleCount.weight z = zetaZeroOrder z :=
  Set.indicator_of_mem (show z ∈ {ρ : ℂ | IsNontrivialZero ρ ∧ 0 < ρ.im} from
    ⟨hz.1, hz.2.1⟩) _

theorem weight_of_simple {z : ℂ} (hz : z ∈ simpleSet) : TwoSampleCount.weight z = 1 := by
  rw [weight_of_mem (T := z.im) (show z ∈ nontrivialZerosUpTo z.im from
    ⟨hz.1, hz.2.2.1, le_rfl⟩)]
  simp [zetaZeroOrder, hz.2.2.2]

theorem summable_simple {u : ℝ} (h : Summable (totalTerm u)) : Summable (simpleTerm u) := by
  classical
  refine Summable.of_nonneg_of_le ?_ ?_ h
  · intro z
    by_cases hz : z ∈ simpleSet
    · rw [simpleTerm, Set.indicator_of_mem hz]
      exact (Real.exp_pos _).le
    · simp [simpleTerm, Set.indicator_of_notMem hz]
  · intro z
    by_cases hz : z ∈ simpleSet
    · simp [simpleTerm, Set.indicator_of_mem hz, totalTerm, weight_of_simple hz]
    · simpa only [simpleTerm, Set.indicator_of_notMem hz] using totalTerm_nonneg u z

theorem compare_cut {T u q X Y : ℝ} (hu : 0 < u) (k : ℕ)
    (hq₁ : q ≤ 1) (hqa : (K u T)^k ≤ q)
    (hX : HasSum (totalTerm u) X) (hY : HasSum (simpleTerm (u / ((k+1 : ℕ) : ℝ))) Y) :
    Y + (q * K u T) * (zeroCount T : ℝ) ≤
      (simpleCriticalZeroCount T : ℝ) * (1-q+q*K u T) + q*X := by
  classical
  let a := K u T
  let c := 1-q+q*a
  have ha : 0 < a := Real.exp_pos _
  have hq : 0 ≤ q := (pow_nonneg ha.le k).trans hqa
  have hc : 0 ≤ c := add_nonneg (sub_nonneg.mpr hq₁) (mul_nonneg hq ha.le)
  let f : ℂ → ℕ := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have hp (z : ℂ) : (f z : ℝ) * a ≤ totalTerm u z := by
    by_cases hz : z ∈ nontrivialZerosUpTo T
    · change (((nontrivialZerosUpTo T).indicator zetaZeroOrder z : ℕ) : ℝ) * a ≤
        (TwoSampleCount.weight z : ℝ) * K u z.im
      rw [Set.indicator_of_mem hz, weight_of_mem hz]
      exact mul_le_mul_of_nonneg_left (K_anti hu hz.2.2) (Nat.cast_nonneg _)
    · simpa [f, Set.indicator_of_notMem hz] using totalTerm_nonneg u z
  have hev : ∀ᶠ z in cofinite, totalTerm u z < a :=
    hX.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds ha)
  have hfinite : (Function.support f).Finite := by
    have hbad : {z : ℂ | totalTerm u z < a}ᶜ.Finite := hev
    apply hbad.subset
    intro z hz
    have hz' : f z ≠ 0 := hz
    have h₁ : (1 : ℝ) ≤ (f z : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz'
    exact not_lt_of_ge ((le_mul_of_one_le_left ha.le h₁).trans (hp z))
  let F := hfinite.toFinset
  have hcount : (zeroCount T : ℝ) = ∑ z ∈ F, (f z : ℝ) := by
    rw [zeroCount, finsum_mem_def]
    change ((finsum f : ℕ) : ℝ) = _
    rw [finsum_eq_sum_of_support_subset f (s := F) (by
      intro z hz; exact hfinite.mem_toFinset.mpr hz), Nat.cast_sum]
  have hfSum : HasSum (fun z => (f z : ℝ)) (zeroCount T : ℝ) := by
    rw [hcount]
    apply hasSum_sum_of_ne_finset_zero
    intro z hz
    have he : f z = 0 := by
      by_contra hn
      exact hz (hfinite.mem_toFinset.mpr hn)
    simp [he]
  let S : Set ℂ := {z | IsNontrivialZero z ∧ z.re = 1/2 ∧ 0 < z.im ∧ z.im ≤ T ∧
    analyticOrderAt riemannZeta z = 1}
  have hS : S.Finite := hfinite.subset (by
    rintro z ⟨hz, _, hi, ht, ho⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder z ≠ 0
    rw [Set.indicator_of_mem (show z ∈ nontrivialZerosUpTo T from ⟨hz, hi, ht⟩)]
    simp [zetaZeroOrder, ho])
  let G := hS.toFinset
  have hcard : simpleCriticalZeroCount T = G.card := Set.ncard_eq_toFinset_card S hS
  let sharp := fun z : ℂ => if z ∈ G then c else 0
  have hsharp : HasSum sharp ((simpleCriticalZeroCount T : ℝ) * c) := by
    have hh : HasSum sharp (∑ z ∈ G, sharp z) := by
      apply hasSum_sum_of_ne_finset_zero
      intro z hz
      simp [sharp, hz]
    have he : (∑ z ∈ G, sharp z) = ∑ _z ∈ G, c :=
      Finset.sum_congr rfl (fun z hz => if_pos hz)
    simpa only [he, hcard, Finset.sum_const, nsmul_eq_mul] using hh
  refine hasSum_le (f := fun z => simpleTerm (u / ((k+1 : ℕ) : ℝ)) z + (q*a)*(f z : ℝ))
    (g := fun z => sharp z + q * totalTerm u z) ?_ (hY.add (hfSum.mul_left (q*a)))
    (hsharp.add (hX.mul_left q))
  intro z
  by_cases hz : z ∈ simpleSet
  · have hw : 0 < K u z.im := Real.exp_pos _
    have hw₁ : K u z.im ≤ 1 := K_le_one hu hz.2.2.1.le
    have htot : totalTerm u z = K u z.im := by simp [totalTerm, weight_of_simple hz]
    rw [simpleTerm, Set.indicator_of_mem hz, K_scale, pow_succ, htot]
    by_cases ht : z.im ≤ T
    · have hm : z ∈ G := hS.mem_toFinset.mpr ⟨hz.1, hz.2.1, hz.2.2.1, ht, hz.2.2.2⟩
      have hfz : f z = 1 := by
        change (nontrivialZerosUpTo T).indicator zetaZeroOrder z = 1
        rw [Set.indicator_of_mem (show z ∈ nontrivialZerosUpTo T from ⟨hz.1, hz.2.2.1, ht⟩)]
        simp [zetaZeroOrder, hz.2.2.2]
      rw [show sharp z = c from if_pos hm, hfz, Nat.cast_one, mul_one]
      have hh : (K u z.im)^k * K u z.im ≤ 1 * K u z.im :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hw.le hw₁) hw.le
      dsimp only [c]
      nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hq₁) (sub_nonneg.mpr hw₁)]
    · have hm : z ∉ G := fun h => ht (hS.mem_toFinset.mp h).2.2.2.1
      have hn : z ∉ nontrivialZerosUpTo T := fun h => ht h.2.2
      have hfz : f z = 0 := Set.indicator_of_notMem hn _
      rw [show sharp z = 0 from if_neg hm, hfz, Nat.cast_zero, mul_zero, add_zero, zero_add]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hw.le (K_anti hu (le_of_not_ge ht)) k).trans hqa) hw.le
  · rw [simpleTerm, Set.indicator_of_notMem hz, zero_add]
    have hsh : 0 ≤ sharp z := by
      dsimp only [sharp]
      split_ifs <;> first | exact hc | exact le_rfl
    calc
      _ = q * ((f z : ℝ)*a) := by ring
      _ ≤ q * totalTerm u z := mul_le_mul_of_nonneg_left (hp z) hq
      _ ≤ _ := le_add_of_nonneg_left hsh

theorem at_div {P : ℝ → Prop} (d : ℝ) (hd : 0 < d) (h : ∀ᶠ u in atTop, P u) :
    ∀ᶠ T : ℝ in atTop, P (T/d) := (tendsto_id.atTop_div_const hd).eventually h

theorem density_from_ratio (k : ℕ) {q a : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hqa : a^k ≤ q)
    (hs : ∀ᶠ u in atTop, Summable (totalTerm u))
    (hr : ∀ᶠ u in atTop, q * L u ≤ B (u / ((k+1 : ℕ) : ℝ))) :
    SimpleCriticalLowerDensityAtLeast (q*a/(1-q+q*a)) := by
  let d := -Real.log a / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := div_pos (neg_pos.mpr (Real.log_neg ha ha₁)) hl
  have hc : 0 < 1-q+q*a := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hq₁) (mul_pos hq ha)
  have hs' := at_div ((k+1 : ℕ) : ℝ) (by positivity) hs
  intro ε hε
  filter_upwards [at_div d hd hs, at_div d hd hs', at_div d hd hr,
    eventually_gt_atTop (0 : ℝ)] with T hL hB hR hT
  have he : K (T/d) T = a := by
    calc
      _ = Real.exp (-Real.log 2 * d) := by
        unfold K
        congr 1
        field_simp [hT.ne', hd.ne']
      _ = Real.exp (Real.log a) := by
        congr 1
        dsimp [d]
        field_simp [hl.ne'] <;> ring
      _ = a := Real.exp_log ha
  have hf := compare_cut (T := T) (div_pos hT hd) k hq₁ (by rwa [he])
    hL.hasSum (summable_simple hB).hasSum
  change B (T/d / ((k+1 : ℕ) : ℝ)) + (q*K (T/d) T)*(zeroCount T : ℝ) ≤
    (simpleCriticalZeroCount T : ℝ)*(1-q+q*K (T/d) T) + q*L (T/d) at hf
  change q * L (T/d) ≤ B (T/d / ((k+1 : ℕ) : ℝ)) at hR
  rw [he] at hf
  have hh : (q*a)*(zeroCount T : ℝ) ≤ (simpleCriticalZeroCount T : ℝ)*(1-q+q*a) := by
    linarith only [hf, hR]
  calc
    _ ≤ (q*a/(1-q+q*a))*(zeroCount T : ℝ) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (Nat.cast_nonneg _)
    _ = ((q*a)*(zeroCount T : ℝ))/(1-q+q*a) := by ring
    _ ≤ _ := (div_le_iff₀ hc).mpr hh

theorem iter_double {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ᶠ u in atTop, L u ≤ D * L (u/2)) (m : ℕ) :
    ∀ᶠ u in atTop, L u ≤ D^m * L (u/(2:ℝ)^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    filter_upwards [ih, at_div ((2:ℝ)^m) (by positivity) hd] with u hu hv
    change L (u/2^m) ≤ D * L (u/2^m/2) at hv
    calc
      _ ≤ D^m * (D * L (u/2^m/2)) := hu.trans (mul_le_mul_of_nonneg_left hv (pow_nonneg hD m))
      _ = _ := by rw [div_div, pow_succ D, pow_succ (2:ℝ)]; ring

theorem ratio_iter (m k : ℕ) (he : ((k+1 : ℕ) : ℝ) = (2:ℝ)^m)
    {p D q : ℝ} (hp : 0 ≤ p) (hD : 0 < D) (hq : q ≤ p/D^m)
    (hprop : ∀ᶠ u in atTop, p * L u ≤ B u)
    (hdbl : ∀ᶠ u in atTop, L u ≤ D * L (u/2)) :
    ∀ᶠ u in atTop, q * L u ≤ B (u / ((k+1 : ℕ) : ℝ)) := by
  filter_upwards [iter_double hD.le hdbl m, at_div ((2:ℝ)^m) (by positivity) hprop] with u hd hc
  change p * L (u/2^m) ≤ B (u/2^m) at hc
  rw [he]
  have hL : 0 ≤ L u := tsum_nonneg (fun z => totalTerm_nonneg u z)
  refine (mul_le_mul_of_nonneg_right hq hL).trans (le_trans ?_ hc)
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hD m)]
  calc
    _ ≤ p * (D^m * L (u/2^m)) := mul_le_mul_of_nonneg_left hd hp
    _ = _ := by ring

theorem positive_density_from_doubling {p D : ℝ} (hp : 0 < p) (hD : 0 < D)
    (hs : ∀ᶠ u in atTop, Summable (totalTerm u))
    (hprop : ∀ᶠ u in atTop, p * L u ≤ B u)
    (hdbl : ∀ᶠ u in atTop, L u ≤ D * L (u/2)) :
    ∃ c : ℝ, 0 < c ∧ SimpleCriticalLowerDensityAtLeast c := by
  let q := min (p/D) 1
  have hq : 0 < q := lt_min (div_pos hp hD) zero_lt_one
  have hq₁ : q ≤ 1 := min_le_right _ _
  let a := q/2
  have ha : 0 < a := half_pos hq
  have ha₁ : a < 1 := by dsimp only [a]; linarith
  have haq : a^1 ≤ q := by rw [pow_one]; dsimp only [a]; linarith
  have hc : 0 < 1-q+q*a := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hq₁) (mul_pos hq ha)
  refine ⟨q*a/(1-q+q*a), div_pos (mul_pos hq ha) hc,
    density_from_ratio 1 ha ha₁ hq hq₁ haq hs ?_⟩
  apply ratio_iter 1 1 (by norm_num) hp.le hD _ hprop hdbl
  simpa only [pow_one] using (show q ≤ p/D from min_le_left _ _)

theorem conditional_explicit
    (hs : ∀ᶠ u in atTop, Summable (totalTerm u))
    (hp : ∀ᶠ u in atTop, (1/10) * L u ≤ B u)
    (hd : ∀ᶠ u in atTop, L u ≤ 3 * L (u/2)) :
    SimpleCriticalLowerDensityAtLeast (29/11599) := by
  have hr := ratio_iter 2 3 (by norm_num) (p := 1/10) (D := 3) (q := 1/90)
    (by norm_num) (by norm_num) (by norm_num) hp hd
  convert density_from_ratio (a := 29/130) (q := 1/90) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs hr using 1 <;> norm_num

theorem coefficient_gt : (1/400 : ℝ) < 29/11599 := by norm_num

end
end ZetaUnsmoothing
```
