REPORT:
Neither `answer_P` nor `answer_notP` was proved. The interval computation excluded zeros from six closed rational rectangles. The strongest compiled Lean result, `notP_of_boundary_gap`, gives a sufficient test for `¬ P`: one interior value of `‖riemannZeta‖` strictly below a lower bound for its values on the entire boundary. No tested rectangle supplied such a witness.

**Exact computation.** Write \(\delta=2^{-k}\). Each rectangle was
\[
[1/2+\delta,\,1/2+2\delta]+i[(m-1)\delta,\,(m+1)\delta].
\]

| \(k\) | \(m\) | Euler–Maclaurin cutoff \(N\) | Certified boundary segments | Winding |
|---:|---:|---:|---:|---:|
| 22 | 59285334 | 59 | 5 | 0 |
| 23 | 417533169 | 94 | 5 | 0 |
| 25 | 7936436181 | 281 | 5 | 0 |
| 27 | 190511660465 | 1464 | 5 | 0 |
| 29 | 3760814489578 | 7050 | 4 | 0 |
| 30 | 10606188363987 | 9922 | 5 | 0 |

These are whole-boundary tests, not winding estimates from point samples. For \(s_0=1/2+im\delta\), the order-40 Euler–Maclaurin remainder on \(|s-s_0|\le1/2\) is bounded by
\[
\frac{4N^{40}}{6^{40}}\int_N^\infty x^{-\Re(s)-40}\,dx
\le \frac{4N}{6^{40}},
\]
using \(\Re(s)\ge0\) and \(|s+j|\le N\) for \(0\le j<40\). The same expansion gives \(|\zeta|\le M=4N\) on that disk. Let \(A,B\) approximate \(\zeta(s_0),\zeta(s_0+i\delta)\), each with error at most \(\eta\) from the outward-rounded intervals. For \(|w|\le4\delta\), the affine approximation
\[
A+\frac{B-A}{i\delta}w
\]
has error at most \(E=160M\delta^2+9\eta\): Cauchy's coefficient bound gives a Taylor tail at most \(128M\delta^2\); replacing the derivative by the exact secant costs at most \(32M\delta^2\); the errors in \(A,B\) cost at most \(\eta+4(2\eta)\).

For each accepted polygon segment with midpoint \(v\) and half-displacement \(d\), the exact test was \(\max(|\Re v|,|\Im v|)>|\Re d|+|\Im d|+E\). Thus a disk avoiding zero contains both that segment and the corresponding zeta arc, including the straight-line homotopy between them. Signed ray crossings gave the windings in the table. The argument principle therefore excludes interior zeros, since none of the rectangles contains the pole; the disk tests also exclude boundary zeros. These six exclusions were **not** formalized in Lean.

**What the search can detect.** If `¬ P`, the verified strip equivalence gives a zero \(s\) strictly in the right half-strip. The compiled isolation and rectangle lemmas put \(s\) inside a rational rectangle whose closure is in the strip and contains no other zero. Its boundary is compact, so the minimum of \(|\zeta|\) there is positive. Choose a positive rational \(e\) below that minimum. Continuity at \(s\) and density of rational-coordinate points give a rational interior point where \(|\zeta|<e\). Conversely, such a gap forces a zero: otherwise \(1/\zeta\) would exceed its boundary maximum inside. Thus the rational-rectangle gap test is mathematically complete for detecting a counterexample, but six zero windings give no conclusion about untested rectangles.

The Lean attempt at the **full equivalence** `RectSearch.notP_iff_rational_rectangle_gap` did not compile. At `hnear w hw`, Lean expected the distance proof as the first explicit argument; the indicated correction is `hnear hw`. That correction was not rerun, so the equivalence is not reported as Lean-verified. The successful partial lemmas are below; no separate axiom audit was run.

```lean
open Set Filter
open scoped Topology

theorem counterexample_in_right_strip :
    ¬ P ↔ ∃ s : ℂ, 1 / 2 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  classical
  rw [P_iff_right_half_strip]
  push Not
  rfl

theorem zeta_punctured_nonzero_left {s : ℂ} (hs : s.re < 1) :
    ∀ᶠ z in 𝓝[≠] s, riemannZeta z ≠ 0 := by
  let U : Set ℂ := {z | z.re < 1}
  have hopen : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hconv : Convex ℝ U := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  have hd : DifferentiableOn ℂ riemannZeta U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    simpa [U] using hz
  have ha := hd.analyticOnNhd hopen
  rcases (ha s hs).eventually_eq_zero_or_eventually_ne_zero with he | hn
  · have hall : EqOn riemannZeta (fun _ : ℂ => (0 : ℂ)) U :=
      ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        hconv.isPreconnected (show s ∈ U from hs) he
    have hzero := hall (show (0 : ℂ) ∈ U by norm_num [U])
    norm_num [riemannZeta_zero] at hzero
  · exact hn

theorem zeta_isolating_radius {s : ℂ} (hs : s.re < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, dist z s < r → z ≠ s → riemannZeta z ≠ 0 := by
  exact Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (zeta_punctured_nonzero_left hs))

theorem rational_rectangle_inside_ball {s : ℂ} {r : ℝ}
    (hl : 1 / 2 < s.re) (hu : s.re < 1) (hr : 0 < r) :
    ∃ a b c d : ℚ,
      1 / 2 < (a : ℝ) ∧ (a : ℝ) < s.re ∧ s.re < (b : ℝ) ∧ (b : ℝ) < 1 ∧
      (c : ℝ) < s.im ∧ s.im < (d : ℝ) ∧
      ∀ z : ℂ, (a : ℝ) ≤ z.re → z.re ≤ (b : ℝ) →
        (c : ℝ) ≤ z.im → z.im ≤ (d : ℝ) → dist z s < r := by
  obtain ⟨a, ha, has⟩ := exists_rat_btwn
    (max_lt hl (show s.re - r / 2 < s.re by linarith))
  obtain ⟨b, hsb, hb⟩ := exists_rat_btwn
    (lt_min hu (show s.re < s.re + r / 2 by linarith))
  obtain ⟨c, hc, hcs⟩ := exists_rat_btwn (show s.im - r / 2 < s.im by linarith)
  obtain ⟨d, hsd, hd⟩ := exists_rat_btwn (show s.im < s.im + r / 2 by linarith)
  have ha' := lt_of_le_of_lt (le_max_right _ _) ha
  have hb' := lt_of_lt_of_le hb (min_le_right _ _)
  refine ⟨a, b, c, d, lt_of_le_of_lt (le_max_left _ _) ha, has, hsb,
    lt_of_lt_of_le hb (min_le_left _ _), hcs, hsd, ?_⟩
  intro z haz hzb hcz hzd
  have hx : |z.re - s.re| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hy : |z.im - s.im| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [dist_eq_norm]
  calc
    ‖z - s‖ ≤ |(z - s).re| + |(z - s).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < r := by simpa only [Complex.sub_re, Complex.sub_im, add_halves] using add_lt_add hx hy

open scoped unitInterval

theorem homotopic_of_boundary_error {X : Type*} [TopologicalSpace X]
    (p q : C(X, {z : ℂ // z ≠ 0}))
    (herr : ∀ x, ‖(q x : ℂ) - (p x : ℂ)‖ < ‖(p x : ℂ)‖) :
    p.Homotopic q := by
  let f (tx : I × X) : ℂ :=
    (p tx.2 : ℂ) + (tx.1 : ℝ) • ((q tx.2 : ℂ) - (p tx.2 : ℂ))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hn (tx : I × X) : f tx ≠ 0 := by
    intro hz
    have he : (tx.1 : ℝ) • ((q tx.2 : ℂ) - (p tx.2 : ℂ)) = -(p tx.2 : ℂ) := by
      simpa [f] using congrArg (fun z : ℂ => z - (p tx.2 : ℂ)) hz
    have hlt : ‖(tx.1 : ℝ) • ((q tx.2 : ℂ) - (p tx.2 : ℂ))‖ < ‖(p tx.2 : ℂ)‖ := calc
      _ = (tx.1 : ℝ) * ‖(q tx.2 : ℂ) - (p tx.2 : ℂ)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg tx.1.property.1]
      _ ≤ 1 * ‖(q tx.2 : ℂ) - (p tx.2 : ℂ)‖ :=
        mul_le_mul_of_nonneg_right tx.1.property.2 (norm_nonneg _)
      _ < _ := by simpa using herr tx.2
    rw [he, norm_neg] at hlt
    exact (lt_irrefl _ hlt)
  refine ⟨{ toFun := fun tx => ⟨f tx, hn tx⟩
            continuous_toFun := hf.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    simp [f]
  · intro x
    apply Subtype.ext
    simp [f]

theorem contour_image_contracts {X : Type*} [TopologicalSpace X]
    {K : Set ℂ} (hK : Convex ℝ K) {a : ℂ} (ha : a ∈ K)
    {f : ℂ → ℂ} (hc : ContinuousOn f K) (hn : ∀ z ∈ K, f z ≠ 0)
    (γ : C(X, ℂ)) (hγ : ∀ x, γ x ∈ K)
    (p : C(X, {z : ℂ // z ≠ 0})) (hp : ∀ x, (p x : ℂ) = f (γ x)) :
    p.Homotopic (ContinuousMap.const X ⟨f a, hn a ha⟩) := by
  let g (tx : I × X) : ℂ :=
    (1 - (tx.1 : ℝ)) • γ tx.2 + (tx.1 : ℝ) • a
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgK (tx : I × X) : g tx ∈ K :=
    hK (hγ tx.2) ha (sub_nonneg.mpr tx.1.property.2) tx.1.property.1
      (sub_add_cancel 1 (tx.1 : ℝ))
  have hc' : Continuous (f ∘ g) := hc.comp_continuous hg hgK
  refine ⟨{ toFun := fun tx => ⟨f (g tx), hn _ (hgK tx)⟩
            continuous_toFun := hc'.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    simpa [g] using (hp x).symm
  · intro x
    apply Subtype.ext
    simp [g]

theorem zero_in_contour_region {X : Type*} [TopologicalSpace X]
    {K : Set ℂ} (hK : Convex ℝ K) {a : ℂ} (ha : a ∈ K)
    (hstrip : ∀ z ∈ K, 1 / 2 < z.re ∧ z.re < 1)
    (γ : C(X, ℂ)) (hγ : ∀ x, γ x ∈ K)
    (q : C(X, {z : ℂ // z ≠ 0}))
    (hq : ∀ x, (q x : ℂ) = riemannZeta (γ x))
    (hess : ∀ v, ¬ q.Homotopic (ContinuousMap.const X v)) :
    ∃ z ∈ K, riemannZeta z = 0 := by
  by_contra! hn
  have hc : ContinuousOn riemannZeta K := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply DifferentiableAt.continuousAt (𝕜 := ℂ)
    apply differentiableAt_riemannZeta
    rintro rfl
    simpa using (hstrip 1 hz).2
  exact hess _ (contour_image_contracts hK ha hc hn γ hγ q hq)

theorem zeta_zero_of_boundary_gap {U : Set ℂ} (hU : Bornology.IsBounded U)
    (hpole : (1 : ℂ) ∉ closure U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {b : ℝ}
    (hc : ‖riemannZeta z₀‖ < b)
    (hb : ∀ w ∈ frontier U, b ≤ ‖riemannZeta w‖) :
    ∃ z ∈ U, riemannZeta z = 0 := by
  by_contra! hno
  have hbpos : 0 < b := lt_of_le_of_lt (norm_nonneg _) hc
  have hn : ∀ w ∈ closure U, riemannZeta w ≠ 0 := by
    intro w hw
    by_cases hwU : w ∈ U
    · exact hno w hwU
    · have hwf : w ∈ frontier U := ⟨hw, fun hi => hwU (interior_subset hi)⟩
      intro hw0
      have h := hb w hwf
      rw [hw0, norm_zero] at h
      exact (not_le_of_gt hbpos) h
  have hf : DifferentiableOn ℂ riemannZeta (closure U) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    exact hpole hw
  have hi := hf.inv hn
  have hd : DiffContOnCl ℂ (riemannZeta⁻¹) U :=
    ⟨hi.mono subset_closure, hi.continuousOn⟩
  have hinv : ∀ w ∈ frontier U, ‖(riemannZeta⁻¹) w‖ ≤ b⁻¹ := by
    intro w hw
    change ‖(riemannZeta w)⁻¹‖ ≤ b⁻¹
    rw [norm_inv]
    exact (inv_le_inv₀ (lt_of_lt_of_le hbpos (hb w hw)) hbpos).2 (hb w hw)
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU hd hinv
    (subset_closure hz₀)
  change ‖(riemannZeta z₀)⁻¹‖ ≤ b⁻¹ at hle
  rw [norm_inv] at hle
  exact (not_le_of_gt hc)
    ((inv_le_inv₀ (norm_pos_iff.mpr (hn z₀ (subset_closure hz₀))) hbpos).1 hle)

theorem notP_of_boundary_gap {U : Set ℂ} (hU : Bornology.IsBounded U)
    (hstrip : ∀ w ∈ closure U, 1 / 2 < w.re ∧ w.re < 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {b : ℝ} (hc : ‖riemannZeta z₀‖ < b)
    (hb : ∀ w ∈ frontier U, b ≤ ‖riemannZeta w‖) : ¬ P := by
  have hpole : (1 : ℂ) ∉ closure U := by
    intro h
    simpa using (hstrip 1 h).2
  obtain ⟨z, hz, hzeta⟩ := zeta_zero_of_boundary_gap hU hpole hz₀ hc hb
  obtain ⟨hl, hu⟩ := hstrip z (subset_closure hz)
  exact fun hP => P_iff_right_half_strip.mp hP z hl hu hzeta
```
