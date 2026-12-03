import Mathlib

namespace Problem

def P : Prop := RiemannHypothesis

-- library carried over from riemann-v3-r1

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

-- from e02/library/l00
theorem li_one_sided_majorant (a c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), c k * a (n - k))
    {q C M : ℝ} (hq : 1 ≤ q) (hC : 1 ≤ C) (hM : 0 ≤ M)
    (hcb : ∀ k, c k ≤ C * q ^ k) (hab : ∀ k, -a k ≤ M * q ^ k) (n : ℕ) :
    |a n| ≤ ((n : ℝ) + 1) * (C * (q + M)) * q ^ n := by
  have hq0 : 0 ≤ q := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hp := pow_nonneg hq0 n
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      -(c (k + 1) * a (n - (k + 1))) ≤ C * M * q ^ n := by
    have he : k + 1 + (n - (k + 1)) = n := by
      have := Finset.mem_range.mp hk
      omega
    calc
      _ = c (k + 1) * (-a (n - (k + 1))) := by ring
      _ ≤ c (k + 1) * (M * q ^ (n - (k + 1))) :=
        mul_le_mul_of_nonneg_left (hab _) (hc _)
      _ ≤ (C * q ^ (k + 1)) * (M * q ^ (n - (k + 1))) :=
        mul_le_mul_of_nonneg_right (hcb _) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, ← pow_add, he]
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hr := hrec n
  rw [Finset.sum_range_succ'] at hr
  simp only [hc0, one_mul, Nat.sub_zero] at hr
  have hn := mul_le_mul_of_nonneg_left (hcb (n + 1)) (show 0 ≤ (n : ℝ) + 1 by positivity)
  rw [pow_succ] at hn
  apply abs_le.mpr
  constructor
  · have hfac : M ≤ ((n : ℝ) + 1) * (C * (q + M)) := calc
      M ≤ q + M := by linarith
      _ ≤ C * (q + M) := le_mul_of_one_le_left (by positivity) hC
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith only [hab n, mul_le_mul_of_nonneg_right hfac hp]
  · calc
      a n ≤ ((n : ℝ) + 1) * (C * (q ^ n * q)) + (n : ℝ) * (C * M * q ^ n) := by
        linarith only [hr, hn, hsum]
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hC0 hM) hp]

-- from e02/library/l01
theorem li_summable_of_tail_lower_bound (a c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), c k * a (n - k))
    {q C M r : ℝ} (hq : 1 ≤ q) (hC : 1 ≤ C) (hM : 0 ≤ M)
    (hcb : ∀ k, c k ≤ C * q ^ k) (N : ℕ) (ha : ∀ k ≥ N, -a k ≤ M * q ^ k)
    (hr : 0 ≤ r) (hqr : q * r < 1) :
    Summable (fun n : ℕ => |a n| * r ^ n) := by
  let D := M + ∑ j ∈ Finset.range N, |a j|
  have hS : 0 ≤ ∑ j ∈ Finset.range N, |a j| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hD : 0 ≤ D := add_nonneg hM hS
  have hq0 : 0 ≤ q := by linarith
  have hab (k : ℕ) : -a k ≤ D * q ^ k := by
    by_cases hk : N ≤ k
    · exact (ha k hk).trans
        (mul_le_mul_of_nonneg_right (show M ≤ D by dsimp [D]; linarith) (pow_nonneg hq0 k))
    · have hs : |a k| ≤ ∑ j ∈ Finset.range N, |a j| :=
        Finset.single_le_sum (fun j (_ : j ∈ Finset.range N) => abs_nonneg (a j))
          (Finset.mem_range.mpr (by omega))
      calc
        -a k ≤ |a k| := neg_le_abs _
        _ ≤ D := by dsimp [D]; linarith only [hs, hM]
        _ ≤ D * q ^ k := le_mul_of_one_le_right hD (one_le_pow₀ hq)
  have hqr0 := mul_nonneg hq0 hr
  have hgeom := summable_geometric_of_lt_one hqr0 hqr
  have hlin : Summable (fun n : ℕ => (n : ℝ) * (q * r) ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := q * r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hqr0])
  have hs := (hlin.add hgeom).mul_left (C * (q + D))
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg (a n)) (pow_nonneg hr n)) (fun n => ?_) hs
  calc
    |a n| * r ^ n ≤ (((n : ℝ) + 1) * (C * (q + D)) * q ^ n) * r ^ n :=
      mul_le_mul_of_nonneg_right (li_one_sided_majorant a c hc hc0 hrec hq hC hD hcb hab n)
        (pow_nonneg hr n)
    _ = C * (q + D) * ((n : ℝ) * (q * r) ^ n + (q * r) ^ n) := by rw [mul_pow]; ring

-- from e02/library/l02
theorem li_negative_excursions_of_nonsummable (a c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), c k * a (n - k))
    (hcb : ∀ q : ℝ, 1 < q → ∃ C : ℝ, 1 ≤ C ∧ ∀ k, c k ≤ C * q ^ k)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hdiv : ¬ Summable (fun n : ℕ => |a n| * r ^ n)) :
    ∃ q : ℝ, 1 < q ∧ ∀ M : ℝ, 0 ≤ M → ∀ N : ℕ, ∃ n ≥ N, a n < -(M * q ^ n) := by
  let q := 2 - r
  have hq : 1 < q := by dsimp [q]; linarith
  have hqr : q * r < 1 := by dsimp [q]; nlinarith only [sq_pos_of_pos (sub_pos.mpr hr1)]
  obtain ⟨C, hC, hcq⟩ := hcb q hq
  refine ⟨q, hq, ?_⟩
  intro M hM N
  by_contra! h
  exact hdiv (li_summable_of_tail_lower_bound a c hc hc0 hrec hq.le hC hM hcq N
    (fun k hk => by linarith only [h k hk]) hr hqr)

-- from e02/library/l03
theorem li_binomial_transform_bounds (b c : ℕ → ℝ)
    (hb : ∀ k, 0 ≤ b k)
    (hent : ∀ t : ℝ, 0 < t → Summable (fun k : ℕ => b (k + 1) * t ^ k))
    (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * b (k + 1)) :
    (∀ n, 0 ≤ c n) ∧
      ∀ q : ℝ, 1 < q → ∃ C : ℝ, 1 ≤ C ∧ ∀ n, c n ≤ C * q ^ n := by
  constructor
  · intro n
    cases n with
    | zero => simp [hc0]
    | succ n =>
      rw [hc]
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity) (hb _))
  · intro q hq
    have hx : 0 < q - 1 := sub_pos.mpr hq
    have hq0 : 0 ≤ q := by linarith
    let x := q - 1
    have hx' : 0 < x := hx
    have hs := hent x⁻¹ (inv_pos.mpr hx')
    let C := max 1 (∑' k : ℕ, b (k + 1) * (x⁻¹) ^ k)
    have hC : 1 ≤ C := le_max_left _ _
    have hC0 : 0 ≤ C := by linarith
    have hbnd (k : ℕ) : b (k + 1) ≤ C * x ^ k := by
      have hterm : b (k + 1) * (x⁻¹) ^ k ≤ ∑' j : ℕ, b (j + 1) * (x⁻¹) ^ j := by
        first
        | exact hs.le_tsum k (fun j _ => mul_nonneg (hb _) (pow_nonneg (inv_nonneg.mpr hx'.le) _))
        | exact hs.le_tsum k (fun j => mul_nonneg (hb _) (pow_nonneg (inv_nonneg.mpr hx'.le) _))
      have h : b (k + 1) * (x⁻¹) ^ k ≤ C := hterm.trans (le_max_right _ _)
      rw [inv_pow, ← div_eq_mul_inv] at h
      exact (div_le_iff₀ (pow_pos hx' k)).mp h
    have hbin (n : ℕ) :
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k) = q ^ n := by
      simpa [x, mul_comm] using (add_pow x (1 : ℝ) n).symm
    refine ⟨C, hC, fun n => ?_⟩
    cases n with
    | zero => simpa [hc0] using hC
    | succ n =>
      rw [hc]
      calc
        _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (C * x ^ k) :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hbnd k) (by positivity))
        _ = C * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        _ = C * q ^ n := by rw [hbin]
        _ ≤ C * q ^ (n + 1) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          rw [pow_succ]
          exact le_mul_of_one_le_right (pow_nonneg hq0 n) hq.le

-- from e02/library/l04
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

-- from e02/library/l05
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

-- from e02/library/l06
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

-- from e02/library/l07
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

-- from e02/library/l08
open scoped BigOperators
open MeasureTheory

theorem residueJump_LFunction {k : ℕ} [NeZero k] {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction (fun j : ZMod k =>
      (k : ℂ)⁻¹ - (if j = 0 then (1 : ℂ) else 0)) s =
    ((k : ℂ)⁻¹ - (k : ℂ) ^ (-s)) * riemannZeta s := by
  classical
  let Z : ZMod k → ℂ := fun j => HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s
  have he : HurwitzZeta.expZeta 0 s = riemannZeta s := by
    rw [HurwitzZeta.expZeta_zero]
  have hfull : (k : ℂ) ^ (-s) * ∑ j, Z j = riemannZeta s := by
    simpa [Z, ZMod.LFunction, he] using
      (ZMod.LFunction_stdAddChar_eq_expZeta (0 : ZMod k) (s := s) (Or.inr hs))
  have hzero : Z 0 = riemannZeta s := by
    simp [Z, HurwitzZeta.hurwitzZeta_zero]
  have hspike : (∑ j : ZMod k, (if j = 0 then (1 : ℂ) else 0) * Z j) = Z 0 := by
    simp [ite_mul]
  change (k : ℂ) ^ (-s) * (∑ j : ZMod k,
    ((k : ℂ)⁻¹ - (if j = 0 then (1 : ℂ) else 0)) * Z j) = _
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hspike, hzero]
  linear_combination (k : ℂ)⁻¹ * hfull

-- from e02/library/l09
theorem residueJump_partial (k : ℕ) [NeZero k] (n : ℕ) :
    (∑ j ∈ Finset.range n, ((k : ℂ)⁻¹ -
      (if (j + 1) % k = 0 then (1 : ℂ) else 0))) =
      (↑(n % k) : ℂ) / (k : ℂ) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hlt : n % k < k := Nat.mod_lt n hk
    have hh : (n + 1) % k = (n % k + 1) % k := by simp
    by_cases h : n % k + 1 = k
    · rw [h, Nat.mod_self] at hh
      have hcast : (↑(n % k) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast h
      rw [if_pos hh, hh]
      simp only [Nat.cast_zero, zero_div]
      field_simp [hc] <;> linear_combination hcast
    · rw [Nat.mod_eq_of_lt (show n % k + 1 < k by omega)] at hh
      have hne : (n + 1) % k ≠ 0 := by omega
      rw [if_neg hne, hh]
      simp only [sub_zero, Nat.cast_add, Nat.cast_one]
      field_simp [hc]

-- from e02/library/l10
theorem residueJump_Icc (k : ℕ) [NeZero k] (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, ((k : ℂ)⁻¹ -
      (if (j : ZMod k) = 0 then (1 : ℂ) else 0))) =
      (↑(n % k) : ℂ) / (k : ℂ) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.add_sub_cancel, add_comm (1 : ℕ), ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero] using residueJump_partial k n

-- from e02/library/l11
theorem P_of_fit_bounds (E : ℕ → ℝ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, E n < ε)
    (hfit : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s = 0 →
      ∀ n : ℕ, 2 * (s.re - 1 / 2) / ‖s‖ ^ 2 ≤ E n) : P := by
  apply P_iff_right_half_strip.mpr
  intro s hhalf htop hz
  have hs : s ≠ 0 := by
    rintro rfl
    norm_num at hhalf
  have hpos : 0 < 2 * (s.re - 1 / 2) / ‖s‖ ^ 2 :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr hhalf)) (pow_pos (norm_pos_iff.mpr hs) _)
  obtain ⟨n, hn⟩ := hsmall _ hpos
  exact (not_lt_of_ge (hfit s hhalf htop hz n)) hn

-- from e02/library/l12
open Set Filter
open scoped Topology

theorem counterexample_in_right_strip :
    ¬ P ↔ ∃ s : ℂ, 1 / 2 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  classical
  rw [P_iff_right_half_strip]
  push Not
  rfl

-- from e02/library/l13
open Set Filter
open scoped Topology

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

-- from e02/library/l14
theorem zeta_isolating_radius {s : ℂ} (hs : s.re < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, dist z s < r → z ≠ s → riemannZeta z ≠ 0 := by
  exact Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (zeta_punctured_nonzero_left hs))

-- from e02/library/l15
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

-- from e02/library/l16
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

-- from e02/library/l17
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

open MeasureTheory Complex
open scoped BigOperators Interval

set_option maxHeartbeats 1600000 in
private theorem strip_euler_tail {s : ℂ} (hs : 0 < s.re)
    {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    ‖(s - 1) * (∑ n ∈ Finset.Ico N M, (n : ℂ) ^ (-s)) +
        (M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)‖ ≤
      (‖s - 1‖ * ‖s‖ / s.re) *
        ((N : ℝ) ^ (-s.re) - (M : ℝ) ^ (-s.re)) := by
  let H : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s)
  let F : ℝ → ℂ := fun x => (1 - s) * (x : ℂ) ^ (-s)
  let D : ℝ → ℂ := fun x => (1 - s) * ((-s) * (x : ℂ) ^ (-s - 1))
  let B : ℝ → ℝ := fun x => -(‖s - 1‖ * ‖s‖ / s.re) * x ^ (-s.re)
  have hp (z : ℂ) {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
    have hx₀ : x ≠ 0 := hx.ne'
    have hxℂ : (x : ℂ) ≠ 0 := by exact_mod_cast hx₀
    have hsl : (x : ℂ) ∈ Complex.slitPlane := Or.inl hx
    have hz : HasDerivAt (fun w : ℂ => w ^ z)
        (z * (x : ℂ) ^ (z - 1)) (x : ℂ) := by
      apply HasStrictDerivAt.hasDerivAt
      apply hasStrictDerivAt_cpow_const <;> solve_by_elim [Or.inl, Or.inr]
    exact hz.comp_ofReal
  have hH {x : ℝ} (hx : 0 < x) : HasDerivAt H (F x) x := by
    simpa only [H, F, show (1 - s) - 1 = -s by ring] using hp (1 - s) hx
  have hF {x : ℝ} (hx : 0 < x) : HasDerivAt F (D x) x :=
    (hp (-s) hx).const_mul (1 - s)
  have hB {x : ℝ} (hx : 0 < x) : HasDerivAt B ‖D x‖ x := by
    have hr : HasDerivAt (fun y : ℝ => y ^ (-s.re))
        ((-s.re) * x ^ (-s.re - 1)) x := by
      apply Real.hasDerivAt_rpow_const
      exact Or.inl hx.ne'
    have hn : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx] <;> simp
    have hv : ‖D x‖ = (-(‖s - 1‖ * ‖s‖ / s.re)) *
        ((-s.re) * x ^ (-s.re - 1)) := by
      simp only [D, norm_mul, norm_neg, norm_sub_rev (1 : ℂ) s, hn]
      field_simp [hs.ne'] <;> ring
    rw [hv]
    exact hr.const_mul _
  have hpos {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ Set.uIcc a b) :
      0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hnormInt (g : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
      ‖∫ x in a..b, g x‖ ≤ ∫ x in a..b, ‖g x‖ := by
    simp only [intervalIntegral.integral_of_le hab]
    exact norm_integral_le_integral_norm _
  have hosc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ‖F b - F a‖ ≤ B b - B a := by
    have hc : ContinuousOn D (Set.uIcc a b) := by
      intro x hx
      exact (continuousAt_const.mul (continuousAt_const.mul
        (hp (-s - 1) (hpos ha hab hx)).continuousAt)).continuousWithinAt
    have hi : IntervalIntegrable D volume a b := hc.intervalIntegrable
    have hf : (∫ x in a..b, D x) = F b - F a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hF (hpos ha hab hx)) hi
    have hb : (∫ x in a..b, ‖D x‖) = B b - B a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hB (hpos ha hab hx)) hi.norm
    rw [← hf, ← hb]
    exact hnormInt D hab
  have hcell (a : ℝ) (ha : 0 < a) :
      ‖H (a + 1) - H a - F a‖ ≤ B (a + 1) - B a := by
    have hab : a ≤ a + 1 := by linarith
    have hc : ContinuousOn F (Set.uIcc a (a + 1)) :=
      fun x hx => (hF (hpos ha hab hx)).continuousAt.continuousWithinAt
    have hi : IntervalIntegrable F volume a (a + 1) := hc.intervalIntegrable
    have he : (∫ x in a..a + 1, F x) = H (a + 1) - H a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hH (hpos ha hab hx)) hi
    have herr : (∫ x in a..a + 1, F x - F a) = H (a + 1) - H a - F a := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, he,
        intervalIntegral.integral_const, show a + 1 - a = 1 by ring, one_smul]
    rw [← herr]
    calc
      _ ≤ ∫ x in a..a + 1, ‖F x - F a‖ := hnormInt _ hab
      _ ≤ ∫ _ in a..a + 1, (B (a + 1) - B a) := by
        apply intervalIntegral.integral_mono_on hab
          (hi.sub intervalIntegrable_const).norm intervalIntegrable_const
        intro x hx
        have h₁ := hosc ha hx.1
        have h₂ := hosc (ha.trans_le hx.1) hx.2
        linarith only [h₁, h₂, norm_nonneg (F (a + 1) - F x)]
      _ = _ := by simp [intervalIntegral.integral_const]
  have hsum :
      ‖H M - H N - ∑ n ∈ Finset.Ico N M, F n‖ ≤ B M - B N := by
    induction M, hNM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hN.trans_le hm
      rw [Finset.sum_Ico_succ_top hm, Nat.cast_succ]
      calc
        _ = ‖(H m - H N - ∑ n ∈ Finset.Ico N m, F n) +
              (H ((m : ℝ) + 1) - H m - F m)‖ := by congr 1 <;> abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ (B m - B N) + (B ((m : ℝ) + 1) - B m) :=
          add_le_add ih (hcell _ hm')
        _ = _ := by ring
  calc
    _ = ‖H M - H N - ∑ n ∈ Finset.Ico N M, F n‖ := by
      simp only [H, F, Complex.ofReal_natCast, ← Finset.mul_sum]
      congr 1 <;> ring
    _ ≤ _ := hsum
    _ = _ := by dsimp [B]; ring

open Filter Set
open scoped Topology

set_option maxHeartbeats 3000000 in
theorem zeta_strip_truncation_error
    {s : ℂ} (hs : 0 < s.re) (htop : s.re < 1) {N : ℕ} (hN : 0 < N) :
    ‖(s - 1) * riemannZeta s -
        ((s - 1) * (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
          (N : ℂ) ^ (1 - s))‖ ≤
      (‖s - 1‖ * ‖s‖ / s.re) * (N : ℝ) ^ (-s.re) := by
  classical
  let A (n : ℕ) (z : ℂ) : ℂ := if n = 0 then 1 else
    (z - 1) * (∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-z)) + (n : ℂ) ^ (1 - z)
  let C (z : ℂ) : ℝ := ‖z - 1‖ * ‖z‖ / z.re
  have hA {n : ℕ} (hn : 0 < n) (z : ℂ) : A n z =
      (z - 1) * (∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-z)) +
        (n : ℂ) ^ (1 - z) := if_neg hn.ne'
  have hC {z : ℂ} (hz : 0 < z.re) : 0 ≤ C z :=
    div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hz.le
  have step {z : ℂ} (hz : 0 < z.re) {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
      dist (A m z) (A n z) ≤ C z * (n : ℝ) ^ (-z.re) := by
    have hadd :
        (∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-z)) +
        (∑ k ∈ Finset.Ico n m, (k : ℂ) ^ (-z)) =
        ∑ k ∈ Finset.Ico 1 m, (k : ℂ) ^ (-z) := by
      first
      | exact Finset.sum_Ico_consecutive _ hn hm
      | exact Finset.sum_Ico_consecutive hn hm _
      | exact?
    rw [dist_eq_norm, hA (hn.trans_le hm), hA hn]
    calc
      _ = ‖(z - 1) * (∑ k ∈ Finset.Ico n m, (k : ℂ) ^ (-z)) +
            (m : ℂ) ^ (1 - z) - (n : ℂ) ^ (1 - z)‖ := by
              rw [← hadd]; congr 1; ring
      _ ≤ _ := strip_euler_tail hz hn hm
      _ ≤ C z * (n : ℝ) ^ (-z.re) :=
        mul_le_mul_of_nonneg_left
          (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (hC hz)
  have decay (a : ℝ) (ha : 0 < a) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t ^ (-a)) atTop (𝓝 0) := by
      first | exact tendsto_rpow_neg_atTop ha | exact?
    exact h.comp tendsto_natCast_atTop_atTop
  have decay' (b a : ℝ) (ha : 0 < a) :
      Tendsto (fun n : ℕ => b * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (decay a ha).const_mul b
  have hex (z : ℂ) : ∃ w : ℂ, 0 < z.re →
      Tendsto (fun n => A n z) atTop (𝓝 w) := by
    by_cases hz : 0 < z.re
    · have hc : CauchySeq (fun n => A n z) := by
        apply Metric.cauchySeq_iff'.mpr
        intro ε hε
        obtain ⟨k, hk⟩ := eventually_atTop.1
          ((decay' (C z) z.re hz).eventually (gt_mem_nhds hε))
        refine ⟨max 1 k, fun m hm => ?_⟩
        have hpos : 0 < max 1 k := Nat.zero_lt_one.trans_le (le_max_left 1 k)
        have h := (step hz hpos hm).trans_lt (hk _ (le_max_right 1 k))
        first | exact h | simpa only [dist_comm] using h
      obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose f hf using hex
  have err {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 0 < n) :
      dist (f z) (A n z) ≤ C z * (n : ℝ) ^ (-z.re) := by
    apply le_of_tendsto ((hf z hz).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop n] with m hm using step hz hn hm
  have hdA (n : ℕ) : Differentiable ℂ (A n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [A, if_true] using
        (differentiable_const (c := (1 : ℂ)) : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)))
    have hdterm (k : ℕ) (hk : k ∈ Finset.Ico 1 n) :
        Differentiable ℂ (fun z : ℂ => (k : ℂ) ^ (-z)) := by
      have hk' : 0 < k := (Finset.mem_Ico.mp hk).1
      have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
      simp only [Complex.cpow_def_of_ne_zero hk₀]
      fun_prop
    have hds : Differentiable ℂ
        (fun z : ℂ => ∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-z)) := by
      first
      | exact Differentiable.fun_sum hdterm
      | exact Differentiable.sum hdterm
      | exact?
    have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hdp : Differentiable ℂ (fun z : ℂ => (n : ℂ) ^ (1 - z)) := by
      simp only [Complex.cpow_def_of_ne_zero hn₀]
      fun_prop
    have hsub : Differentiable ℂ (fun z : ℂ => z - 1) := by fun_prop
    simp only [A, if_neg hn.ne']
    first
    | exact fun z => ((hsub z).mul (hds z)).add (hdp z)
    | exact Differentiable.fun_add (Differentiable.fun_mul hsub hds) hdp
    | fun_prop (disch := assumption)
    | convert (hsub.mul hds).add hdp using 1 <;> rfl
  have hdf (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ f z := by
    let a := z.re / 2
    let L := C z + 1
    let V : Set ℂ := {w | a < w.re} ∩ {w | ‖w - 1‖ * ‖w‖ < L * w.re}
    have ha : 0 < a := half_pos hz
    have hL : 0 ≤ L := by dsimp [L]; linarith [hC hz]
    have ho : IsOpen V := by
      apply IsOpen.inter
      · exact isOpen_lt continuous_const Complex.continuous_re
      · apply isOpen_lt <;> fun_prop
    have hzV : z ∈ V := by
      refine ⟨by dsimp [a]; linarith, ?_⟩
      exact (div_lt_iff₀ hz).mp (show C z < L by dsimp [L]; linarith)
    have hu : TendstoUniformlyOn A f atTop V := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [eventually_ge_atTop (1 : ℕ),
        (decay' L a ha).eventually (gt_mem_nhds hε)] with n hn hnε
      intro w hw
      have hw₁ : a < w.re := hw.1
      have hw₂ : 0 < w.re := ha.trans hw₁
      have hc : C w ≤ L := ((div_lt_iff₀ hw₂).2 hw.2).le
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hp := Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg hw₁.le)
      have h := (err hw₂ hn).trans_lt
        ((mul_le_mul hc hp (Real.rpow_nonneg (Nat.cast_nonneg n) _) hL).trans_lt hnε)
      first | exact h | simpa only [dist_comm] using h
    have hloc : TendstoLocallyUniformlyOn A f atTop V := hu.tendstoLocallyUniformlyOn
    have hall (n : ℕ) : DifferentiableOn ℂ (A n) V := (hdA n).differentiableOn
    have hev : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (A n) V :=
      Eventually.of_forall hall
    have hdiff : DifferentiableOn ℂ f V := by
      first | apply hloc.differentiableOn <;> assumption | exact?
    exact hdiff.differentiableAt (ho.mem_nhds hzV)
  have hagree (z : ℂ) (hz : 1 < z.re) : f z = (z - 1) * riemannZeta z := by
    let g : ℕ → ℂ := fun k => 1 / ((k : ℂ) + 1) ^ z
    have he : riemannZeta z = ∑' k : ℕ, g k := by
      dsimp only [g]
      first
      | exact zeta_eq_tsum_one_div_nat_add_one_cpow hz
      | simpa only [Nat.cast_add, Nat.cast_one] using zeta_eq_tsum_one_div_nat_add_one_cpow hz
      | exact?
    have hg : Summable g := by
      by_contra hb
      exact riemannZeta_ne_zero_of_one_le_re hz.le (he.trans (tsum_eq_zero_of_not_summable hb))
    have ht : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, g k) atTop (𝓝 (riemannZeta z)) := by
      rw [he]
      exact hg.hasSum.tendsto_sum_nat
    have hsum (n : ℕ) :
        (∑ k ∈ Finset.Ico 1 (n + 1), (k : ℂ) ^ (-z)) = ∑ k ∈ Finset.range n, g k := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [g, add_comm, Complex.cpow_neg, one_div]
    have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply (decay (z.re - 1) (sub_pos.mpr hz)).congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
      simp only [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn',
        Complex.sub_re, Complex.one_re, neg_sub]
    have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
      first | exact tendsto_add_atTop_nat 1 | exact tendsto_nat_add_atTop_atTop 1 | exact?
    apply tendsto_nhds_unique ((hf z (by linarith)).comp hshift)
    change Tendsto (fun n : ℕ => A (n + 1) z) atTop (𝓝 _)
    simp_rw [hA (Nat.succ_pos _), hsum]
    simpa only [Function.comp_def, add_zero] using
      (ht.const_mul (z - 1)).add (hpow.comp hshift)
  let d : ℝ := if 0 ≤ s.im then 1 else -1
  let U : Set ℂ := {z | 0 < z.re} ∩ {z | z.re - d * z.im < 1}
  let w : ℂ := ⟨2, 2 * d⟩
  have hopen : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const Complex.continuous_re
    · apply isOpen_lt <;> fun_prop
  have hconv : Convex ℝ U := by
    apply Convex.inter
    · apply convex_halfSpace_gt (f := Complex.re)
      constructor <;> intros <;> simp
    · apply convex_halfSpace_lt (f := fun z : ℂ => z.re - d * z.im)
      constructor <;> intros <;> simp [mul_add, smul_eq_mul] <;> ring
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    change s.re - d * s.im < 1
    dsimp [d]; split_ifs <;> linarith
  have hwU : w ∈ U := by
    change 0 < (2 : ℝ) ∧ 2 - d * (2 * d) < 1
    dsimp [d]; split_ifs <;> norm_num
  have hfa : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun x hx => (hdf x hx.1).differentiableWithinAt).analyticOnNhd hopen
  have hza : AnalyticOnNhd ℂ (fun x : ℂ => (x - 1) * riemannZeta x) U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro x hx
    have hx₁ : x ≠ 1 := by
      rintro rfl
      simpa [U] using hx
    exact (((differentiableAt_id.sub_const (1 : ℂ)).mul
      (differentiableAt_riemannZeta hx₁))).differentiableWithinAt
  have hnear : f =ᶠ[𝓝 w] (fun x : ℂ => (x - 1) * riemannZeta x) := by
    have ho : IsOpen {x : ℂ | 1 < x.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show w ∈ {x : ℂ | 1 < x.re} by norm_num [w])]
      with x hx using hagree x hx
  have heq := hfa.eqOn_of_preconnected_of_eventuallyEq hza hconv.isPreconnected hwU hnear
  have h := err hs hN
  rw [heq hsU, hA hN, dist_eq_norm] at h
  exact h



end Problem
