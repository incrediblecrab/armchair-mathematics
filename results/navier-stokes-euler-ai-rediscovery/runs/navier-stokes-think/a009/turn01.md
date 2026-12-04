```lean
open Set MeasureTheory

/-- A pressure kernel of size `κ / dist(x,y)^3`, truncated at any `ε > 0`,
commutes with a cubic cutoff up to an error controlled by the centered ball
averages of the test measure. The bound is independent of the truncation.
For the quartic energy cutoff, the three powers come from differentiating `φ^4`. -/
set_option maxHeartbeats 2000000 in
theorem cubic_cutoff_pressure_commutator
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [IsFiniteMeasure μ]
    (y : EuclideanSpace ℝ (Fin 3))
    {φ k : EuclideanSpace ℝ (Fin 3) → ℝ} (hφm : Measurable φ) (hkm : Measurable k)
    (hφ : ∀ x, 0 ≤ φ x) {L κ M ε : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hlip : ∀ x, |φ x - φ y| ≤ L * dist x y)
    (hkernel : ∀ x, |k x| * dist x y ^ 3 ≤ κ)
    (hcut : ∀ x, dist x y < ε → k x = 0)
    (hmass : ∀ r : ℝ, 0 < r → (μ (Metric.ball y r)).toReal ≤ M * r ^ 3) :
    Integrable (fun x => |φ x ^ 3 - φ y ^ 3| * |k x|) μ ∧
    (∫ x, |φ x ^ 3 - φ y ^ 3| * |k x| ∂μ) ≤
      56 * κ * M * φ y ^ 3 + 7 * κ * L ^ 3 * (μ univ).toReal := by
  classical
  let G := fun x => |φ x ^ 3 - φ y ^ 3| * |k x|
  let a := φ y / L
  let D := 7 * L * φ y ^ 2 * κ
  let F := 7 * L ^ 3 * κ
  have ha₀ : 0 ≤ a := div_nonneg (hφ y) hL.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG (x) : 0 ≤ G x := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hzero (x) (hx : dist x y < ε) : G x = 0 := by simp [G, hcut x hx]
  have hpoly (x) {q : ℝ} (hb : φ y ≤ q) (hd : L * dist x y ≤ q) :
      |φ x ^ 3 - φ y ^ 3| ≤ (L * dist x y) * (7 * q ^ 2) := by
    have hx₀ := hφ x
    have hy₀ := hφ y
    have hq := hy₀.trans hb
    have hxq : φ x ≤ 2 * q := by
      linarith [(le_abs_self (φ x - φ y)).trans (hlip x)]
    have hp : φ x ^ 2 + φ x * φ y + φ y ^ 2 ≤ 7 * q ^ 2 := by
      nlinarith only [pow_le_pow_left₀ hx₀ hxq 2, pow_le_pow_left₀ hy₀ hb 2,
        mul_le_mul hxq hb hy₀ (by linarith : (0 : ℝ) ≤ 2 * q)]
    rw [show φ x ^ 3 - φ y ^ 3 =
        (φ x - φ y) * (φ x ^ 2 + φ x * φ y + φ y ^ 2) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ φ x ^ 2 + φ x * φ y + φ y ^ 2)]
    exact mul_le_mul (hlip x) hp (by positivity) (mul_nonneg hL.le dist_nonneg)
  -- Inside the adaptive radius `φ y / L` the commutator loses one
  -- kernel power. Outside it all three kernel powers cancel.
  have hnear (x) (hx : dist x y ≤ a) : G x * dist x y ^ 2 ≤ D := by
    have hd : L * dist x y ≤ φ y := by
      have hh := (le_div_iff₀ hL).mp hx
      linarith only [hh]
    calc
      _ ≤ ((L * dist x y) * (7 * φ y ^ 2) * |k x|) * dist x y ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hpoly x le_rfl hd) (abs_nonneg _)) (sq_nonneg _)
      _ = (7 * L * φ y ^ 2) * (|k x| * dist x y ^ 3) := by ring
      _ ≤ D := mul_le_mul_of_nonneg_left (hkernel x) (by positivity)
  have hfar (x) (hx : a ≤ dist x y) : G x ≤ F := by
    have hb : φ y ≤ L * dist x y := by
      have hh := (div_le_iff₀ hL).mp hx
      linarith only [hh]
    calc
      _ ≤ (L * dist x y) * (7 * (L * dist x y) ^ 2) * |k x| :=
        mul_le_mul_of_nonneg_right (hpoly x hb le_rfl) (abs_nonneg _)
      _ = (7 * L ^ 3) * (|k x| * dist x y ^ 3) := by ring
      _ ≤ F := mul_le_mul_of_nonneg_left (hkernel x) (by positivity)
  have ig : Integrable G μ := by
    have hm : Measurable G := by dsimp only [G]; fun_prop
    refine (integrable_const (μ := μ) (max F (D / ε ^ 2))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG x)]
    by_cases he : dist x y < ε
    · rw [hzero x he]
      exact hF.trans (le_max_left _ _)
    by_cases hx : dist x y ≤ a
    · refine le_trans ?_ (le_max_right _ _)
      apply (le_div_iff₀ (by positivity : 0 < ε ^ 2)).mpr
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε.le (le_of_not_gt he) 2) (hG x)).trans (hnear x hx)
    exact (hfar x (lt_of_not_ge hx).le).trans (le_max_left _ _)
  refine ⟨ig, ?_⟩
  have splitBound (s b : Set (EuclideanSpace ℝ (Fin 3))) (hs : MeasurableSet s)
      (hb : MeasurableSet b) (hsb : s ⊆ b) {c : ℝ} (hc : 0 ≤ c)
      (hg : ∀ x ∈ b \ s, G x ≤ c) :
      (∫ x in b, G x ∂μ) ≤ (∫ x in s, G x ∂μ) + (μ b).toReal * c := by
    have hd : Disjoint s (b \ s) := Set.disjoint_left.mpr (by
      intro x hx hx'; exact hx'.2 hx)
    have hu : s ∪ (b \ s) = b := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx, hsb hx]
      · simp [hx]
    have hi : (∫ x in s ∪ (b \ s), G x ∂μ) =
        (∫ x in s, G x ∂μ) + ∫ x in b \ s, G x ∂μ := by
      first
      | exact setIntegral_union hd (hb.diff hs) ig.integrableOn ig.integrableOn
      | exact integral_union hd (hb.diff hs) ig.integrableOn ig.integrableOn
    rw [hu] at hi
    rw [hi]
    refine add_le_add le_rfl ?_
    have hμ : μ (b \ s) ≤ μ b := by
      apply measure_mono
      intro x hx
      exact hx.1
    calc
      _ ≤ ∫ _ in b \ s, c ∂μ :=
        setIntegral_mono_on ig.integrableOn (integrable_const _).integrableOn (hb.diff hs) hg
      _ = (μ (b \ s)).toReal * c := by simp [Measure.real, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono (measure_ne_top μ b) hμ) hc
  -- An annulus with outer radius `r` costs at most `4 D M r`;
  -- the geometric sum therefore costs at most `8 D M r`.
  have small : ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ a → r ≤ (2 : ℝ) ^ n * ε →
      (∫ x in Metric.ball y r, G x ∂μ) ≤ 8 * D * M * r := by
    intro n
    induction n with
    | zero =>
      intro r hr _ hn
      have hre : r ≤ ε := by simpa using hn
      have hz : (∫ x in Metric.ball y r, G x ∂μ) =
          ∫ _ in Metric.ball y r, (0 : ℝ) ∂μ := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        exact hzero x ((Metric.mem_ball.mp hx).trans_le hre)
      rw [hz, integral_zero]
      positivity
    | succ n ih =>
      intro r hr hra hn
      have hhalf : r / 2 ≤ r := by linarith
      have ihr := ih (r / 2) (by positivity) (hhalf.trans hra) (by
        rw [pow_succ] at hn
        linarith only [hn])
      have hshell : ∀ x ∈ Metric.ball y r \ Metric.ball y (r / 2),
          G x ≤ D / (r / 2) ^ 2 := by
        intro x hx
        have hxd : r / 2 ≤ dist x y :=
          le_of_not_gt (fun h => hx.2 (Metric.mem_ball.mpr h))
        apply (le_div_iff₀ (by positivity : 0 < (r / 2) ^ 2)).mpr
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hxd 2) (hG x)).trans
          (hnear x ((Metric.mem_ball.mp hx.1).le.trans hra))
      calc
        _ ≤ _ := splitBound (Metric.ball y (r / 2)) (Metric.ball y r)
          measurableSet_ball measurableSet_ball (Metric.ball_subset_ball hhalf)
          (by positivity : 0 ≤ D / (r / 2) ^ 2) hshell
        _ ≤ 8 * D * M * (r / 2) + (M * r ^ 3) * (D / (r / 2) ^ 2) :=
          add_le_add ihr (mul_le_mul_of_nonneg_right (hmass r hr) (by positivity))
        _ = _ := by field_simp [hr.ne'] <;> ring
  have hlocal : (∫ x in Metric.ball y a, G x ∂μ) ≤ 8 * D * M * a := by
    rcases ha₀.eq_or_lt with hz | ha
    · simp [← hz]
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / ε) (show (1 : ℝ) < 2 by norm_num)
      exact small n a ha le_rfl ((div_lt_iff₀ hε).mp hn).le
  have ht := splitBound (Metric.ball y a) univ measurableSet_ball MeasurableSet.univ
    (Set.subset_univ _) hF (by
      intro x hx
      exact hfar x (le_of_not_gt fun h => hx.2 (Metric.mem_ball.mpr h)))
  rw [setIntegral_univ] at ht
  calc
    _ ≤ _ := ht
    _ ≤ 8 * D * M * a + (μ univ).toReal * F := add_le_add hlocal le_rfl
    _ = _ := by dsimp only [D, a, F]; field_simp [hL.ne'] <;> ring
```
