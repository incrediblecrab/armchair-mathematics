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

open Set MeasureTheory

noncomputable def cayleyFilledXi (s : ℂ) : ℂ :=
  1 + s * (s - 1) * completedRiemannZeta₀ s

theorem cayleyFilledXi_endpoints :
    cayleyFilledXi 0 = 1 ∧ cayleyFilledXi 1 = 1 := by simp [cayleyFilledXi]

theorem cayleyFilledXi_entire : Differentiable ℂ cayleyFilledXi := by
  have hd : Differentiable ℂ completedRiemannZeta₀ := differentiable_completedZeta₀
  unfold cayleyFilledXi
  fun_prop

theorem cayleyFilledXi_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    cayleyFilledXi s = s * (s - 1) * completedRiemannZeta s := by
  rw [cayleyFilledXi, completedRiemannZeta_eq]
  field_simp [h0, sub_ne_zero.mpr h1.symm] <;> ring

theorem cayleyFilledXi_symmetric (s : ℂ) : cayleyFilledXi (1 - s) = cayleyFilledXi s := by
  simp only [cayleyFilledXi, completedRiemannZeta₀_one_sub]
  ring

set_option maxRecDepth 8192 in
theorem cayley_bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel

theorem cayleyFilledXi_six : cayleyFilledXi 6 = 4 * (Real.pi : ℂ) ^ 3 / 63 := by
  have hZ := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [cayley_bernoulli_six, Nat.factorial] at hZ
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : Complex.Gammaℝ 6 = ((Real.pi : ℂ) ^ 3)⁻¹ * 2 := by
    rw [Complex.Gammaℝ_def, show -(6 : ℂ) / 2 = ((-3 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast, show (6 : ℂ) / 2 = 3 by norm_num]
    simp
  rw [cayleyFilledXi_eq (by norm_num) (by norm_num)]
  rw [riemannZeta_def_of_ne_zero (by norm_num : (6 : ℂ) ≠ 0), hG] at hZ
  field_simp [hp] at hZ ⊢
  linear_combination hZ / 16

theorem cayley_six_bounds :
    0 < (completedRiemannZeta₀ 6).re ∧ 30 * (completedRiemannZeta₀ 6).re < 1 := by
  have hcast : 4 * (Real.pi : ℂ) ^ 3 / 63 = ((4 * Real.pi ^ 3 / 63 : ℝ) : ℂ) := by
    push_cast
    rfl
  have h := cayleyFilledXi_six
  rw [hcast, cayleyFilledXi, show (6 : ℂ) * (6 - 1) = 30 by norm_num] at h
  have he := congrArg Complex.re h
  simp [Complex.mul_re] at he
  have hu := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
  have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 3
  constructor <;> linarith

theorem cayleyFilledXi_eq_zero_iff {s : ℂ} (hl : 1 / 2 < s.re) (h1 : s ≠ 1) :
    cayleyFilledXi s = 0 ↔ riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hl
  have hG : s.Gammaℝ ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
    subst s
    norm_num [Complex.mul_re] at hl <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [cayleyFilledXi_eq h0 h1, riemannZeta_def_of_ne_zero h0]
  simp [h0, sub_ne_zero.mpr h1, hG]

theorem cayley_theta_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ HurwitzZeta.evenKernel 0 t := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 ht
  have h₀ := h.summable.le_tsum (0 : ℤ) (fun n _ => (Real.exp_pos _).le)
  rw [h.tsum_eq] at h₀
  simpa using h₀

theorem cayley_cos_theta_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ HurwitzZeta.cosKernel 0 t := by
  have h : HasSum (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ)^2 * t))
      (HurwitzZeta.cosKernel 0 t) := by
    have hz := HurwitzZeta.hasSum_int_cosKernel 0 ht
    first
    | simpa using Complex.reCLM.hasSum hz
    | simpa using hz.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
    | have h' : HasSum (fun n : ℤ => ((Real.exp (-Real.pi * (n : ℝ)^2 * t) : ℝ) : ℂ))
          ((HurwitzZeta.cosKernel 0 t : ℝ) : ℂ) := by simpa using hz
      exact Complex.hasSum_ofReal.mp h'
  have h₀ := h.summable.le_tsum (0 : ℤ) (fun n _ => (Real.exp_pos _).le)
  rw [h.tsum_eq] at h₀
  simpa using h₀

theorem cayley_theta_ge_rpow {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) ≤ HurwitzZeta.evenKernel 0 t := by
  have he := (HurwitzZeta.hurwitzEvenFEPair 0).h_feq t⁻¹ (inv_pos.mpr ht)
  change (HurwitzZeta.evenKernel 0 (1 / t⁻¹) : ℂ) =
    (1 * (((t⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) • (HurwitzZeta.cosKernel 0 t⁻¹ : ℂ) at he
  have he' := congrArg Complex.re he
  simp only [one_div, inv_inv, one_mul, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re] at he'
  have hpow : (t⁻¹) ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  rw [he']
  convert le_mul_of_one_le_right (Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)))
    (cayley_cos_theta_ge_one (inv_pos.mpr ht)) using 1 <;> simp_all [one_div]

noncomputable def cayleyThetaKernel (t : ℝ) : ℝ :=
  (Ioi (1 : ℝ)).indicator (fun x => HurwitzZeta.evenKernel 0 x - 1) t +
    (Ioo (0 : ℝ) 1).indicator
      (fun x => HurwitzZeta.evenKernel 0 x - x ^ (-(1 / 2 : ℝ))) t

theorem cayleyThetaKernel_nonneg (t : ℝ) : 0 ≤ cayleyThetaKernel t := by
  unfold cayleyThetaKernel
  apply add_nonneg
  · apply Set.indicator_nonneg
    intro x hx
    exact sub_nonneg.mpr (cayley_theta_ge_one (lt_trans zero_lt_one hx))
  · apply Set.indicator_nonneg
    intro x hx
    exact sub_nonneg.mpr (cayley_theta_ge_rpow hx.1)

theorem cayleyThetaKernel_eq (t : ℝ) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t = (cayleyThetaKernel t : ℂ) := by
  by_cases h : 1 < t <;> by_cases h' : 0 < t ∧ t < 1 <;>
    simp [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, cayleyThetaKernel,
      Set.indicator, h, h', Function.comp_def]

noncomputable def cayleyMellinTerm (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s / 2 - 1) * (cayleyThetaKernel t : ℂ)

theorem cayleyMellin_eq (s : ℂ) :
    completedRiemannZeta₀ s = (∫ t in Ioi (0 : ℝ), cayleyMellinTerm s t) / 2 := by
  unfold completedRiemannZeta₀ HurwitzZeta.completedHurwitzZetaEven₀ WeakFEPair.Λ₀ mellin
  simp only [cayleyThetaKernel_eq, smul_eq_mul, cayleyMellinTerm]

theorem cayleyMellinTerm_norm {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖cayleyMellinTerm s t‖ = t ^ (s.re / 2 - 1) * cayleyThetaKernel t := by
  rw [cayleyMellinTerm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cayleyThetaKernel_nonneg t)]
  congr 2
  simp

theorem cayleyMellinTerm_real {t : ℝ} (ht : 0 < t) (u : ℝ) :
    cayleyMellinTerm (u : ℂ) t = (‖cayleyMellinTerm (u : ℂ) t‖ : ℂ) := by
  rw [cayleyMellinTerm_norm ht, Complex.ofReal_re]
  unfold cayleyMellinTerm
  push_cast [Complex.ofReal_cpow ht.le]
  rfl

theorem cayleyMellinTerm_interpolate {t : ℝ} (ht : 0 < t) (s : ℂ) {a b θ η : ℝ}
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hsum : θ + η = 1) (hu : s.re = θ * a + η * b) :
    ‖cayleyMellinTerm s t‖ ≤ θ * ‖cayleyMellinTerm (a : ℂ) t‖ +
      η * ‖cayleyMellinTerm (b : ℂ) t‖ := by
  simp only [cayleyMellinTerm_norm ht, Complex.ofReal_re]
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (cayleyThetaKernel_nonneg _)
  simp only [Real.rpow_def_of_pos ht]
  have hc := convexOn_exp.2 (Set.mem_univ (Real.log t * (a / 2 - 1)))
    (Set.mem_univ (Real.log t * (b / 2 - 1))) hθ hη hsum
  simp only [smul_eq_mul] at hc
  convert hc using 2 <;> rw [hu] <;> linear_combination Real.log t * hsum

theorem cayley_real_integrals (a : ℝ) (hne : completedRiemannZeta₀ (a : ℂ) ≠ 0) :
    IntegrableOn (cayleyMellinTerm (a : ℂ)) (Ioi (0 : ℝ)) ∧
    (∫ t in Ioi (0 : ℝ), ‖cayleyMellinTerm (a : ℂ) t‖) =
      2 * (completedRiemannZeta₀ (a : ℂ)).re := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have he := cayleyMellin_eq (a : ℂ)
  change completedRiemannZeta₀ (a : ℂ) = (∫ t, cayleyMellinTerm (a : ℂ) t ∂μ) / 2 at he
  have hi : Integrable (cayleyMellinTerm (a : ℂ)) μ := by
    by_contra hn
    rw [integral_undef hn, zero_div] at he
    exact hne he
  have hae : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hreal : (∫ t, cayleyMellinTerm (a : ℂ) t ∂μ) =
      ((∫ t, ‖cayleyMellinTerm (a : ℂ) t‖ ∂μ : ℝ) : ℂ) := calc
    _ = ∫ t, Complex.ofRealCLM ‖cayleyMellinTerm (a : ℂ) t‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      exact cayleyMellinTerm_real ht a
    _ = _ := Complex.ofRealCLM.integral_comp_comm hi.norm
  rw [hreal] at he
  have he' := (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mp he
  refine ⟨hi, ?_⟩
  simpa [Complex.mul_re, mul_comm, μ] using (congrArg Complex.re he').symm

theorem cayley_completed_bound (s : ℂ) (hl : -5 ≤ s.re) (hu : s.re ≤ 6) :
    ‖completedRiemannZeta₀ s‖ ≤ (completedRiemannZeta₀ 6).re := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hne : completedRiemannZeta₀ 6 ≠ 0 := by
    intro hz
    have h := cayley_six_bounds.1
    simpa [hz] using h
  have he : completedRiemannZeta₀ ((-5 : ℝ) : ℂ) = completedRiemannZeta₀ ((6 : ℝ) : ℂ) := by
    convert completedRiemannZeta₀_one_sub (6 : ℂ) using 1 <;> norm_num
  obtain ⟨ha, ha'⟩ := cayley_real_integrals (-5) (by rw [he]; simpa using hne)
  obtain ⟨hb, hb'⟩ := cayley_real_integrals 6 (by simpa using hne)
  let θ := (6 - s.re) / 11
  let η := (s.re + 5) / 11
  have ht : 0 ≤ θ := by dsimp [θ]; linarith
  have hv : 0 ≤ η := by dsimp [η]; linarith
  have hsum : θ + η = 1 := by dsimp [θ, η]; ring
  have hre : s.re = θ * (-5) + η * 6 := by dsimp [θ, η]; ring
  have hAi : Integrable (fun t => θ * ‖cayleyMellinTerm ((-5 : ℝ) : ℂ) t‖) μ :=
    ha.norm.const_mul θ
  have hBi : Integrable (fun t => η * ‖cayleyMellinTerm ((6 : ℝ) : ℂ) t‖) μ :=
    hb.norm.const_mul η
  have hae : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hmajor : (∫ t, ‖cayleyMellinTerm s t‖ ∂μ) ≤
      ∫ t, θ * ‖cayleyMellinTerm ((-5 : ℝ) : ℂ) t‖ +
        η * ‖cayleyMellinTerm ((6 : ℝ) : ℂ) t‖ ∂μ := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      (hAi.add hBi)
    filter_upwards [hae] with t hpos
    exact cayleyMellinTerm_interpolate hpos s ht hv hsum hre
  rw [integral_add hAi hBi, integral_const_mul, integral_const_mul] at hmajor
  change (∫ t, ‖cayleyMellinTerm ((-5 : ℝ) : ℂ) t‖ ∂μ) = _ at ha'
  change (∫ t, ‖cayleyMellinTerm ((6 : ℝ) : ℂ) t‖ ∂μ) = _ at hb'
  rw [ha', hb', he, ← add_mul, hsum, one_mul] at hmajor
  have hh := (norm_integral_le_integral_norm (μ := μ) (cayleyMellinTerm s)).trans hmajor
  rw [cayleyMellin_eq s, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  simpa [μ, mul_comm] using hh

theorem cayley_first_disk {w : ℂ} (hw : ‖w‖ ≤ 5 / 6) :
    cayleyFilledXi (1 - w)⁻¹ ≠ 0 := by
  let s := (1 - w)⁻¹
  have hd : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
  have hdpos : 0 < ‖1 - w‖ := by linarith
  have hs : ‖s‖ ≤ 6 := by
    rw [show ‖s‖ = 1 / ‖1 - w‖ by simp [s, one_div]]
    apply (div_le_iff₀ hdpos).mpr
    linarith
  have hdiff : s - 1 = w * s := by
    dsimp [s]
    field_simp [norm_pos_iff.mp hdpos] <;> ring
  have hdiffnorm : ‖s - 1‖ ≤ 5 := calc
    _ = ‖w‖ * ‖s‖ := by rw [hdiff, norm_mul]
    _ ≤ (5 / 6 : ℝ) * 6 := mul_le_mul hw hs (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num
  have hlo := (abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hdiffnorm)).1
  simp only [Complex.sub_re, Complex.one_re] at hlo
  have hcmp := cayley_completed_bound s (by linarith)
    ((le_abs_self _).trans ((Complex.abs_re_le_norm s).trans hs))
  have hprod : ‖s * (s - 1) * completedRiemannZeta₀ s‖ < 1 := calc
    _ = (‖s‖ * ‖s - 1‖) * ‖completedRiemannZeta₀ s‖ := by simp only [norm_mul]
    _ ≤ (6 * 5 : ℝ) * (completedRiemannZeta₀ 6).re := by
      exact mul_le_mul (mul_le_mul hs hdiffnorm (norm_nonneg _) (by norm_num))
        hcmp (norm_nonneg _) (by norm_num)
    _ < 1 := by linarith [cayley_six_bounds.2]
  change 1 + s * (s - 1) * completedRiemannZeta₀ s ≠ 0
  intro he
  have he' : s * (s - 1) * completedRiemannZeta₀ s = -1 := by linear_combination he
  simpa [he'] using hprod

theorem cayley_zeta_first_disk {s : ℂ} (hl : 1 / 2 < s.re) (h1 : s ≠ 1)
    (hw : ‖1 - s⁻¹‖ ≤ 5 / 6) : riemannZeta s ≠ 0 := by
  have h := cayley_first_disk hw
  simp only [sub_sub_cancel, inv_inv] at h
  exact fun hz => h ((cayleyFilledXi_eq_zero_iff hl h1).mpr hz)



end Problem
