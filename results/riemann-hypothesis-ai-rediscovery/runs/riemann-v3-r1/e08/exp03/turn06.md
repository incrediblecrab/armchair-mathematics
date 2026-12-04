```lean
open Filter
open scoped Topology BigOperators

-- F is already rescaled to the unit disk. m is the tested Fourier sequence,
-- b is the radial Taylor sequence of F-1-log F, and m-b is the autocorrelation.
theorem radial_toeplitz_germ_nonzero (F : ℂ → ℂ) (m b : ℕ → ℝ)
    (hauto : ∀ k, |m k - b k| ≤ m 0)
    (hform : ∀ (n : ℕ) (e : Fin n → ℕ) (v : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, v i * v j * m (max (e i) (e j) - min (e i) (e j)))
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hgerm : F =ᶠ[𝓝 0] (fun w : ℂ => Complex.exp
      (F w - 1 - ∑' k : ℕ, (b k : ℂ) * w ^ k))) :
    ∀ w ∈ Metric.ball (0 : ℂ) 1, F w ≠ 0 := by
  have hm0 : 0 ≤ m 0 := (abs_nonneg _).trans (hauto 0)
  have hb (k : ℕ) : |b k| ≤ 2 * m 0 := by
    have hp := hform 2 ![0, k] ![1, 1]
    have hn := hform 2 ![0, k] ![1, -1]
    simp [Fin.sum_univ_two] at hp hn
    obtain ⟨hl, hu⟩ := abs_le.mp (hauto k)
    apply abs_le.mpr
    constructor <;> linarith
  let B (z : ℂ) := ∑' k : ℕ, (b k : ℂ) * z ^ k
  let U := Metric.ball (0 : ℂ) 1
  have hB : DifferentiableOn ℂ B U := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [U, Metric.mem_ball] using hz
    let r := (1 + ‖z‖) / 2
    have hzr : ‖z‖ < r := by dsimp [r]; linarith
    have hr : r < 1 := by dsimp [r]; linarith
    have hr0 := (norm_nonneg z).trans hzr.le
    have hsum := (summable_geometric_of_lt_one hr0 hr).mul_left (2 * m 0)
    have bound (k : ℕ) (x : ℂ) (hx : x ∈ Metric.ball (0 : ℂ) r) :
        ‖(b k : ℂ) * x ^ k‖ ≤ 2 * m 0 * r ^ k := by
      have hxr : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
      calc
        _ = |b k| * ‖x‖ ^ k := by simp [norm_mul, norm_pow, Real.norm_eq_abs]
        _ ≤ _ := mul_le_mul (hb k) (pow_le_pow_left₀ (norm_nonneg x) hxr.le k)
          (pow_nonneg (norm_nonneg x) k) (by linarith)
    have hd : DifferentiableOn ℂ B (Metric.ball 0 r) :=
      Complex.differentiableOn_tsum_of_summable_norm hsum
        (fun k => by fun_prop) Metric.isOpen_ball bound
    have hz' : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball] using hzr
    exact ((hd z hz').differentiableAt (Metric.isOpen_ball.mem_nhds hz')).differentiableWithinAt
  have hopen : IsOpen U := Metric.isOpen_ball
  have hE : DifferentiableOn ℂ (fun w => Complex.exp (F w - 1 - B w)) U := by
    intro w hw
    exact (Complex.differentiableAt_exp.comp w (((hF w hw).differentiableAt.sub_const 1).sub
      ((hB w hw).differentiableAt (hopen.mem_nhds hw)))).differentiableWithinAt
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq (hE.analyticOnNhd hopen)
    (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected
    (show (0 : ℂ) ∈ U from Metric.mem_ball_self (by norm_num)) hgerm
  intro w hw
  exact fun hz => Complex.exp_ne_zero _ ((heq hw).symm.trans hz)

theorem radial_toy_negative_form :
    let m (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 0 else
      (2 * (9 / 10 : ℝ)) ^ (k - 2) / (k : ℝ)
    let e : Fin 3 → ℕ := ![0, 1, 4]
    let v : Fin 3 → ℝ := ![81, 60, -100]
    (∀ k ∈ ({1, 3, 4} : Finset ℕ), 0 < 1 - (m k) ^ 2) ∧
      (∑ i, ∑ j, v i * v j * m (max (e i) (e j) - min (e i) (e j))) = -161 := by
  dsimp only
  constructor
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num
  · norm_num [Fin.sum_univ_three, max_def, min_def]
```
