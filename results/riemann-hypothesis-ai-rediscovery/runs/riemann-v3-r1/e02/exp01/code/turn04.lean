import Mathlib

namespace Problem

def P : Prop := RiemannHypothesis


-- from e01/library/l00
theorem reflect_nontrivial_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (h1 : s ≠ 1) :
    riemannZeta (1 - s) = 0 := by
  have hs : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hg : s.Gammaℝ ≠ 0 := by
    intro hg0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
    cases n with
    | zero => exact hs (by simpa using hn)
    | succ k => exact hnt ⟨k, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  rw [riemannZeta_def_of_ne_zero hs] at hz
  have hc : completedRiemannZeta s = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hg
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1)),
    completedRiemannZeta_one_sub, hc, zero_div]

-- from e01/library/l01
theorem P_iff_right_half_strip :
    P ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  constructor
  · intro h s hhalf htop hz
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      norm_num [Complex.mul_re, Complex.add_re] at hhalf <;>
        linarith [show (0 : ℝ) ≤ n by positivity]
    have h1 : s ≠ 1 := by
      rintro rfl
      simpa using htop
    exact (ne_of_gt hhalf) (h s hz hnt h1)
  · intro h s hz hnt h1
    have upper : ∀ z : ℂ, riemannZeta z = 0 → z.re ≤ 1 / 2 := by
      intro z hzero
      apply le_of_not_gt
      intro hright
      have htop : z.re < 1 :=
        lt_of_not_ge (fun hge => riemannZeta_ne_zero_of_one_le_re hge hzero)
      exact h z hright htop hzero
    have href := upper (1 - s) (reflect_nontrivial_zero hz hnt h1)
    rw [Complex.sub_re, Complex.one_re] at href
    linarith [upper s hz]

theorem compact_sequence_close_lag {E : Type*} [PseudoMetricSpace E] [CompactSpace E]
    (f : ℕ → E) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ j d : ℕ, K ≤ d ∧ dist (f (j + d)) (f j) < ε := by
  classical
  have hb : TotallyBounded (Set.range f) :=
    TotallyBounded.subset (Set.subset_univ _) isCompact_univ.totallyBounded
  obtain ⟨t, htr, ht, hcov⟩ := Metric.finite_approx_of_totallyBounded hb ε hε
  let idx : E → ℕ := fun x => if h : x ∈ Set.range f then Classical.choose h else 0
  have hidx (x : E) (hx : x ∈ t) : f (idx x) = x := by
    have hr := htr hx
    simpa only [idx, dif_pos hr] using Classical.choose_spec hr
  let B := ht.toFinset.sup idx
  have hm := hcov (Set.mem_range_self (B + K))
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hm
  obtain ⟨hxt, hball⟩ := Set.mem_iUnion.mp hx
  have hxB : idx x ≤ B :=
    Finset.le_sup (s := ht.toFinset) (f := idx) (by simpa using hxt)
  refine ⟨idx x, B + K - idx x, by omega, ?_⟩
  rw [show idx x + (B + K - idx x) = B + K by omega, hidx x hxt]
  exact hball

theorem simultaneous_phase_return {ι : Type*} [Fintype ι] (u : ι → Circle)
    {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ d : ℕ, K ≤ d ∧ ∀ i, ‖(u i : ℂ) ^ d - 1‖ < ε := by
  let f : ℕ → ι → Circle := fun n i => u i ^ n
  obtain ⟨j, d, hd, h⟩ := compact_sequence_close_lag f hε K
  refine ⟨d, hd, fun i => ?_⟩
  have hi := (dist_pi_lt_iff hε).mp h i
  change dist (↑(u i ^ (j + d)) : ℂ) (↑(u i ^ j) : ℂ) < ε at hi
  simp only [Complex.dist_eq, Circle.coe_pow] at hi
  rw [pow_add, ← mul_sub_one, norm_mul, norm_pow] at hi
  have hu : ‖(u i : ℂ)‖ = 1 := by
    first
    | exact (u i).property
    | exact mem_sphere_zero_iff_norm.mp (u i).property
    | exact?
  simpa [hu] using hi

theorem simultaneous_phase_sum_lower {ι : Type*} [Fintype ι] (u : ι → Circle)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (K : ℕ) :
    ∃ d : ℕ, K ≤ d ∧
      (∑ i, m i) * (1 / 2) ≤ ∑ i, m i * ((u i : ℂ) ^ d).re := by
  obtain ⟨d, hd, h⟩ := simultaneous_phase_return u (ε := 1 / 2) (by norm_num) K
  refine ⟨d, hd, ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hm i)
  have hi := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) (h i))).1
  simp only [Complex.sub_re, Complex.one_re] at hi
  linarith

theorem negative_subsequence_of_dominant_phases {ι : Type*} [Fintype ι]
    (u : ι → Circle) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (hM : 0 < ∑ i, m i)
    (a scale : ℕ → ℝ) (hs : ∀ n, 0 < scale n)
    (herr : Filter.Tendsto
      (fun n => a n / scale n + ∑ i, m i * ((u i : ℂ) ^ (n + 1)).re)
      Filter.atTop (nhds 0)) :
    ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ a n < 0 := by
  intro K
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herr ((∑ i, m i) / 2) (by positivity)
  obtain ⟨d, hd, hp⟩ := simultaneous_phase_sum_lower u m hm (N + K + 1)
  cases d with
  | zero => omega
  | succ n =>
    refine ⟨n, by omega, ?_⟩
    have he := hN n (by omega)
    simp only [Real.dist_eq, sub_zero] at he
    have he' := (abs_lt.mp he).2
    change a n / scale n + ∑ i, m i * ((u i : ℂ) ^ (n + 1)).re < (∑ i, m i) / 2 at he'
    by_contra! hnonneg
    have hq := div_nonneg hnonneg (hs n).le
    linarith



end Problem
