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

open MeasureTheory Set

theorem block_cpow_deriv {x : ℝ} (hx : 0 < x) (p : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ p) (p * (x : ℂ) ^ (p - 1)) x := by
  have hx' : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  suffices H : HasDerivAt (fun z : ℂ => z ^ p) (p * (x : ℂ) ^ (p - 1)) (x : ℂ) from
    H.comp_ofReal
  exact (Complex.hasStrictDerivAt_cpow_const hx').hasDerivAt

theorem block_double_integral {f g h : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ≥ a, HasDerivAt f (g x) x)
    (hg : ∀ x ≥ a, HasDerivAt g (h x) x)
    (hh : ∀ x ≥ a, ContinuousAt h x) :
    f a - 2 * f (a + 1) + f (a + 2) =
      ∫ x in a..a + 1, ∫ y in x..x + 1, h y := by
  have hmem {x y : ℝ} (hy : y ∈ uIcc x (x + 1)) : x ≤ y := by
    rw [uIcc_of_le (by linarith)] at hy
    exact hy.1
  have inner (x : ℝ) (hx : a ≤ x) :
      (∫ y in x..x + 1, h y) = g (x + 1) - g x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun y hy => hg y (hx.trans (hmem hy))
    · apply ContinuousOn.intervalIntegrable
      exact fun y hy => (hh y (hx.trans (hmem hy))).continuousWithinAt
  have shift (x : ℝ) : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have translated {v : ℝ → ℂ} {c : ℂ} {x : ℝ} (hv : HasDerivAt v c (x + 1)) :
      HasDerivAt (fun t => v (t + 1)) c x := by
    simpa only [Function.comp_def, one_smul] using hv.scomp x (shift x)
  have hd (x : ℝ) (hx : a ≤ x) :
      HasDerivAt (fun t => f (t + 1) - f t) (g (x + 1) - g x) x :=
    (translated (x := x) (hf (x + 1) (by linarith))).sub (hf x hx)
  have hc : ContinuousOn (fun x => g (x + 1) - g x) (uIcc a (a + 1)) := by
    intro x hx
    have H := hmem hx
    exact ((translated (x := x) (hg (x + 1) (by linarith))).continuousAt.sub
      (hg x H).continuousAt).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := a + 1) (fun x hx => hd x (hmem hx)) hc.intervalIntegrable
  calc
    _ = (f ((a + 1) + 1) - f (a + 1)) - (f (a + 1) - f a) := by
      rw [show (a + 1) + 1 = a + 2 by ring]; ring
    _ = ∫ x in a..a + 1, (g (x + 1) - g x) := he.symm
    _ = _ := intervalIntegral.integral_congr (fun x hx => (inner x (hmem hx)).symm)

theorem block_double_integral_bound {a C : ℝ} {h : ℝ → ℂ}
    (H : ∀ y ≥ a, ‖h y‖ ≤ C) :
    ‖∫ x in a..a + 1, ∫ y in x..x + 1, h y‖ ≤ C := by
  have step {t : ℝ} {v : ℝ → ℂ} (hv : ∀ y ≥ t, ‖v y‖ ≤ C) :
      ‖∫ y in t..t + 1, v y‖ ≤ C := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t) (b := t + 1) (f := v) (C := C) (fun y hy => hv y (by
        rw [uIoc_of_le (by linarith)] at hy
        exact hy.1.le))
    simpa using hi
  exact step (fun x hx => step (fun y hy => H y (hx.trans hy)))

noncomputable def blockDiff (s : ℂ) (a : ℝ) : ℂ :=
  (a : ℂ) ^ (-s) - 2 * ((a + 1 : ℝ) : ℂ) ^ (-s) + ((a + 2 : ℝ) : ℂ) ^ (-s)

theorem block_cpow_norm {a : ℝ} (ha : 1 ≤ a) (s : ℂ) (hs : 0 ≤ s.re + 2) :
    ‖blockDiff s a‖ ≤ ‖s * (s + 1)‖ * a ^ (-s.re - 2) := by
  let f := fun t : ℝ => (t : ℂ) ^ (-s)
  let g := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)
  let h := fun t : ℝ => (s * (s + 1)) * (t : ℂ) ^ (-s - 2)
  have pos (x : ℝ) (hx : a ≤ x) : 0 < x := by linarith
  have hf (x : ℝ) (hx : a ≤ x) : HasDerivAt f (g x) x := block_cpow_deriv (pos x hx) _
  have hg (x : ℝ) (hx : a ≤ x) : HasDerivAt g (h x) x := by
    have hd := (block_cpow_deriv (pos x hx) (-s - 1)).const_mul (-s)
    convert hd using 1 <;> dsimp [h, g] <;> ring_nf
  have hh (x : ℝ) (hx : a ≤ x) : ContinuousAt h x :=
    continuousAt_const.mul (block_cpow_deriv (pos x hx) (-s - 2)).continuousAt
  change ‖f a - 2 * f (a + 1) + f (a + 2)‖ ≤ _
  rw [block_double_integral hf hg hh]
  apply block_double_integral_bound
  intro y hy
  dsimp only [h]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (pos y hy),
    show (-s - 2).re = -s.re - 2 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (pos a le_rfl) hy (by linarith)) (norm_nonneg _)

theorem block_deriv_factor_bound {s : ℂ}
    (hl : 1 / 2 ≤ s.re) (hu : s.re ≤ 3 / 4) (ht : |s.im| ≤ 2) :
    ‖s * (s + 1)‖ ≤ 6 := by
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  have hr : s.re * s.re ≤ 9 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 3 / 4 + s.re by linarith)]
  have hi : s.im * s.im ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htu) (show 0 ≤ 2 + s.im by linarith)]
  have h₁ : ‖s‖ ≤ 9 / 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  have h₂ : ‖s + 1‖ ≤ 8 / 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    nlinarith
  rw [norm_mul]
  calc
    _ ≤ (9 / 4 : ℝ) * (8 / 3) := mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)
    _ = 6 := by norm_num

theorem block_tail_step {x : ℝ} (hx : 0 < x) :
    6 * (x + 4) ^ (-5 / 2 : ℝ) ≤ x ^ (-3 / 2 : ℝ) - (x + 4) ^ (-3 / 2 : ℝ) := by
  let f := fun t : ℝ => t ^ (-3 / 2 : ℝ)
  let g := fun t : ℝ => (-3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)
  have hd (t : ℝ) (ht : x ≤ t) : HasDerivAt f (g t) t := by
    simpa only [f, g, show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num] using
      (Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ)) (Or.inl (ne_of_gt (hx.trans_le ht))))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g
    (show x < x + 4 by linarith) (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hd t ht.1.le)
  dsimp only [f, g] at he
  rw [show x + 4 - x = 4 by ring] at he
  have hm := Real.rpow_le_rpow_of_nonpos (hx.trans ht.1) ht.2.le
    (show (-5 / 2 : ℝ) ≤ 0 by norm_num)
  linarith

theorem block16_numeric_bound :
    6 * ((65 : ℝ) ^ (-5 / 2 : ℝ) + 65 ^ (-3 / 2 : ℝ) / 6) < 1 / 400 := by
  have h : (8 : ℝ) ≤ Real.sqrt 65 := calc
    (8 : ℝ) = Real.sqrt 64 := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 65 := by linarith
  rw [show (-5 / 2 : ℝ) = -(1 + (1 + 1 / 2)) by norm_num,
    show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num]
  simp only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 65),
    Real.rpow_add (by norm_num : (0 : ℝ) < 65), Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp [ne_of_gt hp] <;> nlinarith

theorem block_tail_majorant {a : ℝ} (ha : 0 < a) (B : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ B n)
    (hb : ∀ n : ℕ, B n ≤ 6 * (a + 4 * (n : ℝ)) ^ (-5 / 2 : ℝ)) :
    Summable B ∧ ∑' n, B n ≤ 6 * a ^ (-5 / 2 : ℝ) + a ^ (-3 / 2 : ℝ) := by
  let A (n : ℕ) : ℝ := a + 4 * (n : ℝ)
  let T : ℝ := 6 * a ^ (-5 / 2 : ℝ) + a ^ (-3 / 2 : ℝ)
  have hApos (n : ℕ) : 0 < A n := by dsimp [A]; positivity
  have hsucc (n : ℕ) : A (n + 1) = A n + 4 := by simp [A, Nat.cast_add]; ring
  have H (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), B k) ≤ T - (A n) ^ (-3 / 2 : ℝ) := by
    induction n with
    | zero => simpa [T, A] using hb 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := block_tail_step (hApos n)
      rw [← hsucc] at h
      have hb' : B (n + 1) ≤ 6 * (A (n + 1)) ^ (-5 / 2 : ℝ) := hb _
      linarith only [ih, hb', h]
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, B k ≤ T := by
    cases n with
    | zero =>
      simp only [Finset.sum_range_zero]
      dsimp [T]
      positivity
    | succ n => exact (H n).trans (sub_le_self _ (Real.rpow_nonneg (hApos n).le _))
  exact ⟨summable_of_sum_range_le hn hsum, Real.tsum_le_of_sum_range_le hn hsum⟩

theorem block16_tail {s : ℂ} (hl : 1 / 2 ≤ s.re) (hu : s.re ≤ 3 / 4) (ht : |s.im| ≤ 2) :
    Summable (fun n : ℕ => ‖blockDiff s (65 + 4 * (n : ℝ))‖) ∧
      (∑' n : ℕ, ‖blockDiff s (65 + 4 * (n : ℝ))‖) < 1 / 400 := by
  let A (n : ℕ) : ℝ := 65 + 4 * (n : ℝ)
  have hA (n : ℕ) : 1 ≤ A n := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb (n : ℕ) : ‖blockDiff s (A n)‖ ≤ 6 * (A n) ^ (-5 / 2 : ℝ) := by
    refine (block_cpow_norm (hA n) s (by linarith)).trans ?_
    exact mul_le_mul (block_deriv_factor_bound hl hu ht)
      (Real.rpow_le_rpow_of_exponent_le (hA n) (by linarith))
      (Real.rpow_nonneg (zero_le_one.trans (hA n)) _) (by norm_num)
  obtain ⟨hc, hsum⟩ := block_tail_majorant (a := 65) (by norm_num)
    (fun n => ‖blockDiff s (A n)‖) (fun _ => norm_nonneg _) hb
  exact ⟨hc, hsum.trans_lt (by linarith only [block16_numeric_bound])⟩

theorem block_jump_combine {s : ℂ} (hs : s ≠ 1) :
    3 * ZMod.LFunction (fun j : ZMod 2 =>
        (2 : ℂ)⁻¹ - (if j = 0 then (1 : ℂ) else 0)) s -
    2 * ZMod.LFunction (fun j : ZMod 4 =>
        (4 : ℂ)⁻¹ - (if j = 0 then (1 : ℂ) else 0)) s =
    (1 - 3 * (2 : ℂ) ^ (-s) + 2 * (4 : ℂ) ^ (-s)) * riemannZeta s := by
  rw [residueJump_LFunction (k := 2) hs, residueJump_LFunction (k := 4) hs]
  norm_num <;> ring

theorem block_jump_weights (n : ℕ) :
    3 * ((2 : ℂ)⁻¹ - (if n % 2 = 0 then (1 : ℂ) else 0)) -
    2 * ((4 : ℂ)⁻¹ - (if n % 4 = 0 then (1 : ℂ) else 0)) =
    (if n % 4 = 0 then 0 else if n % 4 = 2 then -2 else 1) := by
  split_ifs <;> norm_num <;> omega



end Problem
