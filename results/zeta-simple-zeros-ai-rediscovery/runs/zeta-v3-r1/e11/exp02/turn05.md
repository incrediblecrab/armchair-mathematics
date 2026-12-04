```lean
namespace ClippedVariation

noncomputable section

def clip (d x : ℝ) : ℝ := max (-d) (min d x)

def charge (d x : ℝ) : ℝ := max 0 (d - |x|)

def crossing (p q : ℝ) : ℝ := if p * q < 0 then 1 else 0

def surplus (d : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n+1), |clip d (x i) - clip d (x (i+1))|) -
    (charge d (x 0) + charge d (x (n+1)) +
      2 * ∑ i ∈ Finset.range n, charge d (x (i+1)))

theorem charge_nonneg (d x : ℝ) : 0 ≤ charge d x := le_max_left _ _

theorem clip_bounds {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    -d ≤ clip d x ∧ clip d x ≤ d :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem pos_endpoint {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    d ≤ clip d x + charge d x := by
  have hm : -d ≤ min d x := le_min (by linarith) (by linarith)
  unfold clip charge
  rw [max_eq_right hm, abs_of_nonneg hx]
  rcases le_total d x with h | h
  · rw [min_eq_left h]
    linarith [le_max_left (0 : ℝ) (d - x)]
  · rw [min_eq_right h]
    linarith [le_max_right (0 : ℝ) (d - x)]

private theorem neg_endpoint {d x : ℝ} (hd : 0 ≤ d) (hx : x ≤ 0) :
    d ≤ -clip d x + charge d x := by
  unfold clip charge
  rw [min_eq_right (hx.trans hd), abs_of_nonpos hx]
  rcases le_total (-d) x with h | h
  · rw [max_eq_right h]
    linarith [le_max_right (0 : ℝ) (d - -x)]
  · rw [max_eq_left h]
    linarith [le_max_left (0 : ℝ) (d - -x)]

theorem edge {d : ℝ} (hd : 0 ≤ d) (p q : ℝ) :
    |clip d p - clip d q| ≤ 2 * d * crossing p q + charge d p + charge d q := by
  obtain ⟨hp₁, hp₂⟩ := clip_bounds hd p
  obtain ⟨hq₁, hq₂⟩ := clip_bounds hd q
  have hwp := charge_nonneg d p
  have hwq := charge_nonneg d q
  by_cases h : p * q < 0
  · rw [crossing, if_pos h, mul_one]
    apply abs_le.mpr
    constructor <;> linarith
  · rw [crossing, if_neg h, mul_zero, zero_add]
    rcases mul_nonneg_iff.mp (le_of_not_gt h) with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hp' := pos_endpoint hd hp
      have hq' := pos_endpoint hd hq
      apply abs_le.mpr
      constructor <;> linarith
    · have hp' := neg_endpoint hd hp
      have hq' := neg_endpoint hd hq
      apply abs_le.mpr
      constructor <;> linarith

theorem partition_bound {d : ℝ} (hd : 0 ≤ d) (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), |clip d (x i) - clip d (x (i + 1))|) ≤
      2 * d * (∑ i ∈ Finset.range (n + 1), crossing (x i) (x (i + 1))) +
      charge d (x 0) + charge d (x (n + 1)) +
      2 * (∑ i ∈ Finset.range n, charge d (x (i + 1))) := by
  induction n with
  | zero => simpa using edge hd (x 0) (x 1)
  | succ n ih =>
    have he := edge hd (x (n + 1)) (x ((n + 1) + 1))
    simp only [Finset.sum_range_succ] at ih ⊢
    linarith only [ih, he]

private theorem open_root {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hs : F a * F b < 0) :
    ∃ r ∈ Ioo a b, F r = 0 := by
  have hz : (0 : ℝ) ∈ F '' Icc a b := by
    rcases mul_neg_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      first
      | exact intermediate_value_Icc hab hc ⟨by linarith, by linarith⟩
      | exact intermediate_value_Icc' hab hc ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hr₀⟩ := hz
  have har : a ≠ r := by rintro rfl; simp [hr₀] at hs
  have hrb : r ≠ b := by rintro rfl; simp [hr₀] at hs
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 har, lt_of_le_of_ne hr.2 hrb⟩, hr₀⟩

theorem crossing_witness (F : ℝ → ℝ) (t : ℕ → ℝ) (ht : Monotone t) (m : ℕ)
    (hc : ∀ i < m, ContinuousOn F (Icc (t i) (t (i + 1))))
    (hd : ∀ i < m, ∀ r ∈ Ioo (t i) (t (i + 1)), deriv F r ≠ 0) :
    ∃ S : Finset ℝ,
      (∀ r ∈ S, r ∈ Ioo (t 0) (t m) ∧ F r = 0 ∧ deriv F r ≠ 0) ∧
      (∑ i ∈ Finset.range m, crossing (F (t i)) (F (t (i + 1)))) = (S.card : ℝ) := by
  classical
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S, hS, hcard⟩ := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
      (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have hstep : t m ≤ t (m + 1) := ht (Nat.le_succ m)
    have hkeep (r : ℝ) (hr : r ∈ S) :
        r ∈ Ioo (t 0) (t (m+1)) ∧ F r = 0 ∧ deriv F r ≠ 0 := by
      obtain ⟨⟨hl, hu⟩, hz, hreg⟩ := hS r hr
      exact ⟨⟨hl, hu.trans_le hstep⟩, hz, hreg⟩
    by_cases h : F (t m) * F (t (m + 1)) < 0
    · obtain ⟨r, hr, hr₀⟩ := open_root hstep (hc m (Nat.lt_succ_self m)) h
      have hnew : r ∉ S := fun hrS => (not_lt_of_ge hr.1.le) (hS r hrS).1.2
      refine ⟨insert r S, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨⟨(ht (Nat.zero_le m)).trans_lt hr.1, hr.2⟩, hr₀,
            hd m (Nat.lt_succ_self m) _ hr⟩
        · exact hkeep y hy
      · rw [Finset.sum_range_succ, hcard]
        simp [crossing, h, hnew]
    · refine ⟨S, hkeep, ?_⟩
      rw [Finset.sum_range_succ, hcard]
      simp [crossing, h]

theorem simple_partition_bound {d : ℝ} (hd : 0 ≤ d)
    (F : ℝ → ℝ) (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ)
    (hc : ∀ i < n + 1, ContinuousOn F (Icc (t i) (t (i+1))))
    (hreg : ∀ i < n + 1, ∀ r ∈ Ioo (t i) (t (i+1)), deriv F r ≠ 0) :
    ∃ S : Finset ℝ,
      (∀ r ∈ S, r ∈ Ioo (t 0) (t (n+1)) ∧ F r = 0 ∧ deriv F r ≠ 0) ∧
      (∑ i ∈ Finset.range (n+1), |clip d (F (t i)) - clip d (F (t (i+1)))|) ≤
        2*d*(S.card : ℝ) + charge d (F (t 0)) + charge d (F (t (n+1))) +
        2*(∑ i ∈ Finset.range n, charge d (F (t (i+1)))) := by
  obtain ⟨S, hS, hcard⟩ := crossing_witness F t ht (n+1) hc hreg
  refine ⟨S, hS, ?_⟩
  rw [← hcard]
  exact partition_bound hd (fun i => F (t i)) n

theorem cubic_surplus :
    surplus 1 (fun i : ℕ => ((i : ℝ) - 1)^3) 1 = 0 := by
  norm_num [surplus, Finset.sum_range_succ, clip, charge, max_def, min_def]

end
end ClippedVariation

namespace ClippedRootTransfer

open Filter Topology

theorem remove_weight {Z W : ℝ → ℝ} {r : ℝ}
    (hZ : DifferentiableAt ℝ Z r) (hW : DifferentiableAt ℝ W r)
    (hw : ∀ t, 0 ≤ W t)
    (hzero : Z r * W r = 0)
    (hs : deriv (fun t => Z t * W t) r ≠ 0) :
    Z r = 0 ∧ deriv Z r ≠ 0 := by
  change deriv (Z * W) r ≠ 0 at hs
  have hp := (hZ.hasDerivAt.mul hW.hasDerivAt).deriv
  have hn : W r ≠ 0 := by
    intro he
    have hm : IsLocalMin W r := Filter.Eventually.of_forall (fun t => he ▸ hw t)
    have hwd : deriv W r = 0 := hm.deriv_eq_zero
    exact hs (by simpa [he, hwd] using hp)
  have hz := (mul_eq_zero.mp hzero).resolve_right hn
  refine ⟨hz, ?_⟩
  intro hd
  exact hs (by simpa [hz, hd] using hp)

theorem order_one {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z = 0) (hd : deriv f z ≠ 0) : analyticOrderAt f z = 1 := by
  have hnt : analyticOrderAt f z ≠ ⊤ := by
    intro ht
    have he : f =ᶠ[𝓝 z] (fun _ : ℂ => (0 : ℂ)) := analyticOrderAt_eq_top.mp ht
    exact hd (by simpa using he.deriv.eq_of_nhds)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt f z :=
    WithTop.ne_top_iff_exists.mp hnt
  cases k with
  | zero =>
    have ho : analyticOrderAt f z = 0 := by simpa using hk.symm
    exact ((analyticOrderAt_eq_zero.mp ho).elim (fun h => h hf) (fun h => h hz)).elim
  | succ k =>
    cases k with
    | zero => simpa using hk.symm
    | succ k =>
      obtain ⟨g, hg, hu, he⟩ := hf.analyticOrderAt_eq_natCast.mp hk.symm
      have he' : f =ᶠ[𝓝 z] fun w : ℂ => (w-z)^((k+1)+1)*g w := by
        change ∀ᶠ w : ℂ in 𝓝 z, f w = (w-z)^((k+1)+1)*g w
        filter_upwards [he] with w hw
        simpa only [smul_eq_mul] using hw
      obtain ⟨b, _, _, hb⟩ := OrderSelector.peel_one (k+1) hg hu
      exact (hd (by simpa using (he'.deriv.trans hb).eq_of_nhds)).elim

theorem order_one_along {f : ℂ → ℂ} {γ U : ℝ → ℂ} {Z : ℝ → ℝ} {r : ℝ}
    (hf : AnalyticAt ℂ f (γ r)) (hγ : DifferentiableAt ℝ γ r)
    (hU : DifferentiableAt ℝ U r) (hu : U r ≠ 0)
    (he : ∀ t, (Z t : ℂ) = U t * f (γ t)) (hz : Z r = 0)
    (hs : deriv Z r ≠ 0) :
    f (γ r) = 0 ∧ analyticOrderAt f (γ r) = 1 := by
  have hprod : U r * f (γ r) = 0 := by rw [← he, hz]; simp
  have hzero := (mul_eq_zero.mp hprod).resolve_left hu
  refine ⟨hzero, order_one hf hzero ?_⟩
  intro hflat
  have hd : HasDerivAt f 0 (γ r) := hflat ▸ hf.differentiableAt.hasDerivAt
  have hC : HasFDerivAt f (0 : ℂ →L[ℂ] ℂ) (γ r) := by simpa using hd.hasFDerivAt
  have hR : HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) (γ r) := by simpa using hC.restrictScalars ℝ
  have hh : HasDerivAt (f ∘ γ) 0 r := by
    simpa using hR.comp_hasDerivAt r hγ.hasDerivAt
  have hmul : HasDerivAt (U * (f ∘ γ)) 0 r := by
    simpa [Function.comp_apply, hzero] using hU.hasDerivAt.mul hh
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hmul
  have hfun : (Complex.reCLM ∘ (U * (f ∘ γ))) = Z := by
    funext t
    change (U t * f (γ t)).re = Z t
    rw [← he]
    rfl
  rw [hfun] at hre
  exact hs (by simpa using hre.deriv)

noncomputable def line (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * Complex.I

@[simp] theorem line_re (t : ℝ) : (line t).re = 1 / 2 := by norm_num [line]
@[simp] theorem line_im (t : ℝ) : (line t).im = t := by simp [line]

theorem mollified_line_root {Z W : ℝ → ℝ} {U : ℝ → ℂ} {r : ℝ}
    (hZ : DifferentiableAt ℝ Z r) (hW : DifferentiableAt ℝ W r)
    (hw : ∀ t, 0 ≤ W t) (hU : DifferentiableAt ℝ U r) (hu : U r ≠ 0)
    (he : ∀ t, (Z t : ℂ) = U t * riemannZeta (line t))
    (hzero : Z r * W r = 0) (hs : deriv (fun t => Z t * W t) r ≠ 0) :
    IsNontrivialZero (line r) ∧ analyticOrderAt riemannZeta (line r) = 1 := by
  have hne : line r ≠ 1 := by
    intro H
    have hr := congrArg Complex.re H
    norm_num at hr
  have ha : AnalyticAt ℂ riemannZeta (line r) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hmem : (line r) ∈ ({1} : Set ℂ)ᶜ := hne
    filter_upwards [isOpen_compl_singleton.mem_nhds hmem] with z hz
    exact differentiableAt_riemannZeta hz
  obtain ⟨hz, hd⟩ := remove_weight hZ hW hw hzero hs
  obtain ⟨hζ, ho⟩ := order_one_along ha (show DifferentiableAt ℝ line r by
    unfold line; fun_prop) hU hu he hz hd
  exact ⟨⟨hζ, by norm_num, by norm_num⟩, ho⟩

theorem mollified_finset_count {T : ℝ} (hN : 0 < zeroCount T)
    {Z W : ℝ → ℝ} {U : ℝ → ℂ} (hZ : Differentiable ℝ Z)
    (hW : Differentiable ℝ W) (hw : ∀ t, 0 ≤ W t)
    (hU : Differentiable ℝ U) (hu : ∀ t, U t ≠ 0)
    (he : ∀ t, (Z t : ℂ) = U t * riemannZeta (line t))
    (S : Finset ℝ)
    (hS : ∀ r ∈ S, 0 < r ∧ r ≤ T ∧ Z r * W r = 0 ∧
      deriv (fun t => Z t * W t) r ≠ 0) :
    S.card ≤ simpleCriticalZeroCount T := by
  classical
  let A : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change S.card ≤ A.ncard
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hA : A.Finite := hfin.subset (by
    rintro ρ ⟨hz, _, hp, hT, ho⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hp, hT⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, ho])
  have hinj : Function.Injective line := by
    intro r s hrs
    simpa using congrArg Complex.im hrs
  rw [ncard_eq_toFinset_card A hA, ← Finset.card_image_of_injective S hinj]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hp, hT, hzero, hsimple⟩ := hS r hr
  obtain ⟨hζ, ho⟩ := mollified_line_root (hZ r) (hW r) hw (hU r) (hu r) he hzero hsimple
  exact hA.mem_toFinset.mpr ⟨hζ, line_re r, by simpa using hp, by simpa using hT, ho⟩

end ClippedRootTransfer

namespace ClippedVariation

open ClippedRootTransfer

theorem surplus_le_count {T d : ℝ} (hN : 0 < zeroCount T) (hd : 0 ≤ d)
    {Z W : ℝ → ℝ} {U : ℝ → ℂ} (hZ : Differentiable ℝ Z)
    (hW : Differentiable ℝ W) (hw : ∀ t, 0 ≤ W t)
    (hU : Differentiable ℝ U) (hu : ∀ t, U t ≠ 0)
    (he : ∀ t, (Z t : ℂ) = U t * riemannZeta (line t))
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ)
    (ha : 0 ≤ t 0) (hb : t (n+1) ≤ T)
    (hreg : ∀ i < n+1, ∀ r ∈ Ioo (t i) (t (i+1)), deriv (fun x => Z x * W x) r ≠ 0) :
    surplus d (fun i => Z (t i) * W (t i)) n ≤ 2*d*(simpleCriticalZeroCount T : ℝ) := by
  let F : ℝ → ℝ := fun x => Z x * W x
  have hc : Continuous F := hZ.continuous.mul hW.continuous
  obtain ⟨S, hS, hv⟩ := simple_partition_bound hd F t ht n (fun _ _ => hc.continuousOn) hreg
  have hcard := mollified_finset_count hN hZ hW hw hU hu he S (by
    intro r hr
    obtain ⟨hrI, hr₀, hrs⟩ := hS r hr
    exact ⟨ha.trans_lt hrI.1, hrI.2.le.trans hb, hr₀, hrs⟩)
  have hcard' : (S.card : ℝ) ≤ (simpleCriticalZeroCount T : ℝ) := by exact_mod_cast hcard
  have hsur : surplus d (fun i => F (t i)) n ≤ 2*d*(S.card : ℝ) := by
    unfold surplus
    linarith only [hv]
  exact hsur.trans (mul_le_mul_of_nonneg_left hcard' (by positivity))

theorem density_of_surplus {κ : ℝ} {d E : ℝ → ℝ}
    (hd : ∀ᶠ T in Filter.atTop, 0 < d T)
    (hu : ∀ᶠ T in Filter.atTop, 0 < zeroCount T →
      E T ≤ 2*d T*(simpleCriticalZeroCount T : ℝ))
    (hl : ∀ ε > 0, ∀ᶠ T in Filter.atTop, 0 < zeroCount T →
      (2*d T)*((κ-ε)*(zeroCount T : ℝ)) ≤ E T) :
    SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  filter_upwards [hd, hu, hl ε hε] with T hdT huT hlT
  by_cases hN : 0 < zeroCount T
  · have h := (hlT hN).trans (huT hN)
    by_contra! hlt
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hlt (by positivity))
  · have h0 : zeroCount T = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end ClippedVariation
```
