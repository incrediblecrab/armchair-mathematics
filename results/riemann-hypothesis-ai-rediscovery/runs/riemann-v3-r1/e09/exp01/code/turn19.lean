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

-- from e03/library/l00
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

-- from e03/library/l01
open Filter
open scoped Topology

noncomputable def liXiPull (w : ℂ) : ℂ :=
  let s := (1 - w)⁻¹
  1 + s * (s - 1) * completedRiemannZeta₀ s

theorem P_of_liXiPull_log (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hlocal : liXiPull =ᶠ[𝓝 0] (fun w => Complex.exp (g w))) : P := by
  let U := Metric.ball (0 : ℂ) 1
  have hU : IsOpen U := Metric.isOpen_ball
  have hcv : Convex ℝ U := convex_ball _ _
  have hzero : (0 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
  have hd : Differentiable ℂ completedRiemannZeta₀ := by exact?
  have hX : DifferentiableOn ℂ liXiPull U := by
    intro w hw
    have hn : (1 : ℂ) - w ≠ 0 := by
      intro he
      have hw1 := sub_eq_zero.mp he
      rw [← hw1] at hw
      norm_num [U, Metric.mem_ball] at hw
    have hS : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹) w := by
      fun_prop (disch := assumption)
    have hF : DifferentiableAt ℂ
        (fun s : ℂ => 1 + s * (s - 1) * completedRiemannZeta₀ s) ((1 - w)⁻¹) := by
      fun_prop
    exact (hF.comp w hS).differentiableWithinAt
  have hE : DifferentiableOn ℂ (fun w => Complex.exp (g w)) U := by
    intro w hw
    exact (Complex.differentiableAt_exp.comp w (hg w hw).differentiableAt).differentiableWithinAt
  have heq := (hX.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hE.analyticOnNhd hU) hcv.isPreconnected hzero hlocal
  apply P_iff_right_half_strip.mpr
  intro s hhalf htop hz
  have hs : s ≠ 0 := by rintro rfl; norm_num at hhalf
  have h1 : s ≠ 1 := by rintro rfl; norm_num at htop
  let w := 1 - s⁻¹
  have hw : w ∈ U := by
    change dist w 0 < 1
    rw [dist_zero_right, show w = (s - 1) / s by dsimp [w]; field_simp [hs],
      norm_div, div_lt_one (norm_pos_iff.mpr hs)]
    by_contra! hle
    have hsq := pow_le_pow_left₀ (norm_nonneg s) hle 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hsq
    nlinarith
  have hgamm : s.Gammaℝ ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    have hreal := congrArg Complex.re hn
    norm_num [Complex.mul_re] at hreal
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [riemannZeta_def_of_ne_zero hs] at hz
  have hcomp := (div_eq_zero_iff.mp hz).resolve_right hgamm
  have hid : 1 + s * (s - 1) * completedRiemannZeta₀ s =
      s * (s - 1) * completedRiemannZeta s := by
    rw [completedRiemannZeta_eq]
    field_simp [hs, sub_ne_zero.mpr (Ne.symm h1)] <;> ring
  have hcoord : (1 - w)⁻¹ = s := by simp [w]
  have hval : liXiPull w = 0 := by simp only [liXiPull, hcoord, hid, hcomp, mul_zero]
  exact Complex.exp_ne_zero (g w) ((heq hw).symm.trans hval)

-- from e03/library/l02
theorem cayley_tail_bound (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    {r R : ℝ} (hR : 0 < R) (hrR : r ≤ R) {w : ℂ} (hw : ‖w‖ ≤ r)
    (hs : Summable (fun j : ℕ => c j * R ^ j)) (k : ℕ) :
    ‖(∑' j : ℕ, (c j : ℂ) * w ^ j) -
      ∑ j ∈ Finset.range k, (c j : ℂ) * w ^ j‖ ≤
      (r / R) ^ k * ((∑' j : ℕ, c j * R ^ j) -
        ∑ j ∈ Finset.range k, c j * R ^ j) := by
  let f (j : ℕ) : ℂ := (c j : ℂ) * w ^ j
  let g (j : ℕ) : ℝ := c j * R ^ j
  change Summable g at hs
  change ‖(∑' j, f j) - ∑ j ∈ Finset.range k, f j‖ ≤
    (r / R) ^ k * ((∑' j, g j) - ∑ j ∈ Finset.range k, g j)
  have ht (n d : ℕ) : ‖f (n + d)‖ ≤ (r / R) ^ d * g (n + d) := by
    calc
      ‖f (n + d)‖ = c (n + d) * (‖w‖ ^ n * ‖w‖ ^ d) := by
        simp [f, norm_pow, pow_add, Real.norm_eq_abs, abs_of_nonneg (hc _)]
      _ ≤ c (n + d) * (R ^ n * r ^ d) := by
        apply mul_le_mul_of_nonneg_left _ (hc _)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw.trans hrR) n)
          (pow_le_pow_left₀ (norm_nonneg _) hw d) (by positivity) (by positivity)
      _ = (r / R) ^ d * g (n + d) := by
        dsimp only [g]
        rw [div_pow, pow_add]
        field_simp [hR.ne']
  have hf : Summable f := hs.of_norm_bounded (fun n => by simpa using ht n 0)
  have hgk : Summable (fun n : ℕ => g (n + k)) := (summable_nat_add_iff k).mpr hs
  have hb := hgk.mul_left ((r / R) ^ k)
  have hn : Summable (fun n : ℕ => ‖f (n + k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ht n k) hb
  rw [← hf.sum_add_tsum_nat_add k, ← hs.sum_add_tsum_nat_add k]
  simp only [add_sub_cancel_left]
  calc
    ‖∑' n : ℕ, f (n + k)‖ ≤ ∑' n : ℕ, ‖f (n + k)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (r / R) ^ k * g (n + k) := hn.tsum_le_tsum (fun n => ht n k) hb
    _ = _ := tsum_mul_left

theorem cayley_nonzero_of_real_sum_lt_two (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hc0 : c 0 = 1) {R : ℝ} (hR : 0 < R)
    (hs : Summable (fun j : ℕ => c j * R ^ j))
    (hsmall : (∑' j : ℕ, c j * R ^ j) < 2)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    (∑' j : ℕ, (c j : ℂ) * w ^ j) ≠ 0 := by
  intro hz
  have h := cayley_tail_bound c hc hR le_rfl hw hs 1
  have h' : (1 : ℝ) ≤ (∑' j : ℕ, c j * R ^ j) - 1 := by
    simpa [hz, hc0, hR.ne'] using h
  linarith

-- from e03/library/l03
open scoped ComplexConjugate BigOperators
open InnerProductSpace

abbrev MellinNode := {z : ℂ // 0 < z.re}

def mellinDen (x y : MellinNode) : ℂ := (x : ℂ) + conj (y : ℂ)

noncomputable def mellinFactor (t x : MellinNode) : ℂ :=
  ((x : ℂ) - (t : ℂ)) / mellinDen x t

theorem mellinDen_ne (x y : MellinNode) : mellinDen x y ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp only [mellinDen, Complex.add_re, Complex.conj_re, Complex.zero_re] at hh
  linarith [x.property, y.property]

theorem mellinFactor_ne {t x : MellinNode} (h : x ≠ t) : mellinFactor t x ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (fun e => h (Subtype.ext e))) (mellinDen_ne x t)

theorem mellin_cauchy_update (x y t : MellinNode) (u v w : ℂ) (hw : w ≠ 0) :
    u * conj v / mellinDen x y -
      ((w * conj v / mellinDen t y) / (w * conj w / mellinDen t t)) *
        (u * conj w / mellinDen x t) =
    (mellinFactor t x * u) * conj (mellinFactor t y * v) / mellinDen x y := by
  have hcw : conj w ≠ 0 := by
    intro h
    exact hw (by simpa using congrArg (fun a : ℂ => conj a) h)
  have hd (a b : MellinNode) : (a : ℂ) + conj (b : ℂ) ≠ 0 := mellinDen_ne a b
  have hflip : conj (y : ℂ) + (t : ℂ) ≠ 0 := by
    simpa only [add_comm] using hd t y
  simp only [mellinFactor, mellinDen, map_mul, map_div₀, map_sub, map_add, Complex.conj_conj]
  field_simp [hd, hflip, hw, hcw] <;> ring

theorem mellin_project_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (k : MellinNode → E) (hk : ∀ x y, inner ℂ (k x) (k y) = 1 / mellinDen x y)
    (T : Finset MellinNode) :
    ∃ r : MellinNode → E,
      (∀ x y, inner ℂ (r x) (r y) =
        (∏ t ∈ T, mellinFactor t x) * conj (∏ t ∈ T, mellinFactor t y) / mellinDen x y) ∧
      ∀ f : E, (∀ t ∈ T, inner ℂ (k t) f = 0) →
        ∀ x, inner ℂ (r x) f = inner ℂ (k x) f := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨k, by simpa using hk, by simp⟩
  | @insert t T ht ih =>
    obtain ⟨r, hr, hkeep⟩ := ih
    let A (x : MellinNode) := ∏ q ∈ T, mellinFactor q x
    have hu : A t ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro q hq
      apply mellinFactor_ne
      rintro rfl
      exact ht hq
    have hcu : conj (A t) ≠ 0 := by
      intro h
      exact hu (by simpa using congrArg (fun a : ℂ => conj a) h)
    have hself : inner ℂ (r t) (r t) ≠ 0 := by
      rw [hr t t]
      exact div_ne_zero (mul_ne_zero hu hcu) (mellinDen_ne t t)
    let c (x : MellinNode) := inner ℂ (r t) (r x) / inner ℂ (r t) (r t)
    have hz (y : MellinNode) : inner ℂ (r t) (r y - c y • r t) = 0 := by
      rw [inner_sub_right, inner_smul_right]
      dsimp only [c]
      field_simp [hself] <;> ring
    refine ⟨fun x => r x - c x • r t, ?_, ?_⟩
    · intro x y
      rw [inner_sub_left, inner_smul_left, hz, mul_zero, sub_zero, inner_sub_right,
        inner_smul_right]
      dsimp only [c]
      rw [hr x y, hr t y, hr t t, hr x t]
      simp only [Finset.prod_insert ht]
      exact mellin_cauchy_update x y t (A x) (A y) (A t) hu
    · intro f hf x
      have h := hkeep f (fun w hw => hf w (Finset.mem_insert_of_mem hw))
      rw [inner_sub_left, inner_smul_left, h t, hf t (Finset.mem_insert_self _ _),
        mul_zero, sub_zero, h x]

theorem mellin_fit_deficit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (k : MellinNode → E) (hk : ∀ x y, inner ℂ (k x) (k y) = 1 / mellinDen x y)
    (T : Finset MellinNode) (f : E) (hf : ∀ t ∈ T, inner ℂ (k t) f = 0)
    (x : MellinNode) :
    ‖k x‖ ^ 2 * (1 - ‖∏ t ∈ T, mellinFactor t x‖ ^ 2) ≤ ‖k x - f‖ ^ 2 := by
  classical
  obtain ⟨r, hr, hkeep⟩ := mellin_project_gram k hk T
  let A : ℂ := ∏ t ∈ T, mellinFactor t x
  have hg : inner ℂ (r x) (r x) = (A * conj A) * inner ℂ (k x) (k x) := by
    simp only [A, hr, hk, div_eq_mul_inv, one_mul]
  have hnorm (e : E) : ‖inner ℂ e e‖ = ‖e‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [norm_pow, Real.norm_eq_abs]
  have hrnorm : ‖r x‖ ^ 2 = ‖A‖ ^ 2 * ‖k x‖ ^ 2 := by
    calc
      _ = ‖inner ℂ (r x) (r x)‖ := (hnorm _).symm
      _ = _ := by simp only [hg, norm_mul, Complex.norm_conj, hnorm, pow_two]
  have hin : (inner ℂ (k x) f).re ≤ ‖r x‖ * ‖f‖ := by
    rw [← hkeep f hf x]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  change ‖k x‖ ^ 2 * (1 - ‖A‖ ^ 2) ≤ _
  calc
    _ = ‖k x‖ ^ 2 - ‖r x‖ ^ 2 := by rw [hrnorm]; ring
    _ ≤ ‖k x - f‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ)]
      change ‖k x‖ ^ 2 - ‖r x‖ ^ 2 ≤
        ‖k x‖ ^ 2 - 2 * (inner ℂ (k x) f).re + ‖f‖ ^ 2
      nlinarith only [sq_nonneg (‖r x‖ - ‖f‖), hin]

theorem height14_box_deficit {σ γ : ℝ} (hl : 3 / 5 ≤ σ) (hu : σ ≤ 1)
    (ht : |γ - 14| ≤ 1 / 2) :
    20 / 61 ≤ (2 * σ - 1) / (σ ^ 2 + (γ - 14) ^ 2) := by
  have hs : 0 < σ := by linarith
  apply (le_div_iff₀ (show 0 < σ ^ 2 + (γ - 14) ^ 2 by positivity)).2
  obtain ⟨hlag, huag⟩ := abs_le.mp ht
  have hgap := mul_nonneg (sub_nonneg.mpr hlag) (sub_nonneg.mpr huag)
  have hshape := mul_nonneg (show 0 ≤ 5 * σ - 3 by linarith)
    (show 0 ≤ 22 - 4 * σ by linarith)
  nlinarith only [hgap, hshape]

-- from e03/library/l04
theorem unique_zero_of_disk_estimates (f : ℂ → ℂ) (c : ℂ)
    (hf : ∀ z ∈ Metric.closedBall c (1 / 100), DifferentiableAt ℂ f z)
    (hd : ∀ z ∈ Metric.closedBall c (1 / 100), DifferentiableAt ℂ (deriv f) z)
    (hval : ‖f c‖ < 1 / 1000) (hslope : 1 / 2 < ‖deriv f c‖)
    (hcurv : ∀ z ∈ Metric.closedBall c (1 / 100), ‖deriv (deriv f) z‖ ≤ 20) :
    ∃! z : ℂ, z ∈ Metric.closedBall c (1 / 100) ∧ f z = 0 := by
  let D := Metric.closedBall c (1 / 100)
  have hc : c ∈ D := Metric.mem_closedBall_self (by norm_num)
  have hconv : Convex ℝ D := convex_closedBall _ _
  have hpos : 0 < ‖deriv f c‖ := by linarith
  have hne := norm_pos_iff.mp hpos
  let T := fun z => z - f z / deriv f c
  have hT (z : ℂ) (hz : z ∈ D) :
      HasDerivAt T (1 - deriv f z / deriv f c) z :=
    (hasDerivAt_id z).sub ((hf z hz).hasDerivAt.div_const _)
  have hbound (z : ℂ) (hz : z ∈ D) : ‖1 - deriv f z / deriv f c‖ ≤ 2 / 5 := by
    have hg := hconv.norm_image_sub_le_of_norm_deriv_le hd hcurv hc hz
    have hr := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hr
    rw [show 1 - deriv f z / deriv f c = (deriv f c - deriv f z) / deriv f c by
      field_simp [hne], norm_div, norm_sub_rev, div_le_iff₀ hpos]
    linarith
  have hlip (x : ℂ) (hx : x ∈ D) (y : ℂ) (hy : y ∈ D) :
      dist (T x) (T y) ≤ (2 / 5) * dist x y := by
    simp only [dist_eq_norm]
    exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hT z hz).hasDerivWithinAt) hbound hy hx
  have hmove : dist (T c) c ≤ 1 / 500 := by
    rw [dist_eq_norm, show T c - c = -(f c / deriv f c) by dsimp [T]; ring,
      norm_neg, norm_div, div_le_iff₀ hpos]
    linarith
  have hmap (x : ℂ) (hx : x ∈ D) : T x ∈ D := by
    apply Metric.mem_closedBall.mpr
    have hh := dist_triangle (T x) (T c) c
    have hl := hlip x hx c hc
    have hr := Metric.mem_closedBall.mp hx
    linarith
  let S : D → D := fun x => ⟨T x, hmap x x.property⟩
  letI : Nonempty D := ⟨⟨c, hc⟩⟩
  letI : CompleteSpace D := Metric.isClosed_closedBall.completeSpace_coe
  have hS : ContractingWith (2 / 5 : NNReal) S := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (T x) (T y) ≤ ((2 / 5 : NNReal) : ℝ) * dist (x : ℂ) (y : ℂ)
    simpa using hlip x x.property y y.property
  let p := ContractingWith.fixedPoint S hS
  have zero_iff (z : ℂ) : T z = z ↔ f z = 0 := by
    constructor
    · intro h
      change z - f z / deriv f c = z at h
      have hh : f z / deriv f c = 0 := by linear_combination -h
      exact (div_eq_zero_iff.mp hh).resolve_right hne
    · intro h
      simp [T, h]
  have hfix : S p = p := hS.fixedPoint_isFixedPt
  refine ⟨p, ⟨p.property, (zero_iff p).mp (congrArg (Subtype.val : D → ℂ) hfix)⟩, ?_⟩
  rintro w ⟨hw, hwz⟩
  let v : D := ⟨w, hw⟩
  have hv : S v = v := Subtype.ext ((zero_iff w).mpr hwz)
  exact congrArg (Subtype.val : D → ℂ) (hS.fixedPoint_unique hv)

theorem critical_line_of_disk_uniqueness {c : ℂ} (hc : c.re = 1 / 2)
    (hu : ∃! z : ℂ, z ∈ Metric.closedBall c (1 / 100) ∧ riemannZeta z = 0) :
    ∃ z ∈ Metric.closedBall c (1 / 100), riemannZeta z = 0 ∧ z.re = 1 / 2 ∧
      ∀ w ∈ Metric.closedBall c (1 / 100), riemannZeta w = 0 → w = z := by
  obtain ⟨z, ⟨hz, hzeta⟩, huniq⟩ := hu
  have hr := Metric.mem_closedBall.mp hz
  rw [dist_eq_norm] at hr
  have hx := abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hr)
  rw [Complex.sub_re, hc] at hx
  have hnt : ¬ ∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hx
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : z ≠ 1 := by
    rintro rfl
    norm_num at hx
  have href := reflect_nontrivial_zero hzeta hnt h1
  have href' : riemannZeta ((starRingEnd ℂ) (1 - z)) = 0 := by
    rw [riemannZeta_conj, href, map_zero]
  rw [map_sub, map_one] at href'
  have hcenter : 1 - (starRingEnd ℂ) c = c := by
    apply Complex.ext
    · simp [Complex.sub_re, hc] <;> norm_num
    · simp [Complex.sub_im]
  have hdist : dist (1 - (starRingEnd ℂ) z) c = dist z c := calc
    _ = dist (1 - (starRingEnd ℂ) z) (1 - (starRingEnd ℂ) c) := by rw [hcenter]
    _ = dist ((starRingEnd ℂ) z) ((starRingEnd ℂ) c) := by
      simp only [dist_eq_norm]
      rw [show 1 - (starRingEnd ℂ) z - (1 - (starRingEnd ℂ) c) =
        -((starRingEnd ℂ) z - (starRingEnd ℂ) c) by ring, norm_neg]
    _ = _ := Complex.dist_conj_conj _ _
  have hm : 1 - (starRingEnd ℂ) z ∈ Metric.closedBall c (1 / 100) :=
    Metric.mem_closedBall.mpr (hdist.trans_le (Metric.mem_closedBall.mp hz))
  have he := congrArg Complex.re (huniq _ ⟨hm, href'⟩)
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at he
  exact ⟨z, hz, hzeta, by linarith, fun w hw hew => huniq w ⟨hw, hew⟩⟩

-- from e03/library/l05
open Metric

theorem unit_disk_quadratic_error {f : ℂ → ℂ} {c : ℂ}
    (hf : DiffContOnCl ℂ f (ball c 1))
    (hM : ∀ w ∈ sphere c 1, ‖f w‖ ≤ 70)
    {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hz : ‖z - c‖ ≤ r) :
    ‖f z - (f c + deriv f c * (z - c) + deriv (deriv f) c / 2 * (z - c)^2)‖
      ≤ 70 * r^3 / (1 - r) := by
  let A (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f c
  have hA (n : ℕ) : ‖A n‖ ≤ 70 := by
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (show (0 : ℝ) < 1 by norm_num) hf hM
    have hpos : 0 < (n.factorial : ℝ) := by positivity
    rw [show A n = iteratedDeriv n f c / (n.factorial : ℂ) by dsimp [A]; ring,
      norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
    simpa [mul_comm] using H
  let u (n : ℕ) := A n * (z - c)^n
  have hu (n : ℕ) : ‖u n‖ ≤ 70 * r^n := by
    dsimp only [u]
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hA n) (pow_le_pow_left₀ (norm_nonneg _) hz n)
      (by positivity) (by norm_num)
  have hg := hasSum_geometric_of_lt_one hr hr1
  have hs : Summable (fun n => ‖u n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu (hg.mul_left 70).summable
  have hb : z ∈ ball c 1 := by simpa [mem_ball, dist_eq_norm] using hz.trans_lt hr1
  have hall : ∑' n, u n = f z := Complex.taylorSeries_eq_on_ball' hb hf.differentiableOn
  have hpoly : ∑ i ∈ Finset.range 3, u i =
      f c + deriv f c * (z - c) + deriv (deriv f) c / 2 * (z - c)^2 := by
    norm_num [Finset.sum_range_succ, u, A, iteratedDeriv_succ, Nat.factorial_succ] <;>
      ring <;> simp
  have he := hs.of_norm.sum_add_tsum_nat_add 3
  rw [hpoly, hall] at he
  rw [show f z - (f c + deriv f c * (z - c) + deriv (deriv f) c / 2 * (z - c)^2)
      = ∑' n : ℕ, u (n + 3) by linear_combination -he]
  have hshift (n : ℕ) : ‖u (n + 3)‖ ≤ (70 * r^3) * r^n :=
    (hu (n + 3)).trans_eq (by rw [pow_add]; ring)
  have hgeom := hg.mul_left (70 * r^3)
  have hsn := Summable.of_nonneg_of_le (fun n => norm_nonneg (u (n + 3))) hshift hgeom.summable
  calc
    _ ≤ ∑' n : ℕ, ‖u (n + 3)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, (70 * r^3) * r^n := hsn.tsum_le_tsum hshift hgeom.summable
    _ = _ := by rw [hgeom.tsum_eq, div_eq_mul_inv]

theorem disk_samples_control_derivatives {f : ℂ → ℂ} {c : ℂ}
    (hf : DiffContOnCl ℂ f (ball c 1))
    (hM : ∀ w ∈ sphere c 1, ‖f w‖ ≤ 70)
    (hodd : 7 / 160 ≤ ‖f (c + 1/32) - f (c - 1/32)‖)
    (heven : ‖f (c + 1/32) + f (c - 1/32) - 2 * f c‖ ≤ 2 / 1024) :
    1 / 2 < ‖deriv f c‖ ∧ ‖deriv (deriv f) c‖ ≤ 7 := by
  let R (w : ℂ) := f w -
    (f c + deriv f c * (w - c) + deriv (deriv f) c / 2 * (w - c)^2)
  have herr (w : ℂ) (hw : ‖w - c‖ ≤ 1 / 32) :
      ‖R w‖ ≤ 70 * (1/32 : ℝ)^3 / (1 - 1/32) :=
    unit_disk_quadratic_error hf hM (by norm_num) (by norm_num) hw
  have hp := herr (c + 1/32) (by simp [norm_div])
  have hm := herr (c - 1/32) (by
    rw [show c - 1/32 - c = -(1/32 : ℂ) by ring]; simp [norm_div])
  let ep := R (c + 1/32)
  let em := R (c - 1/32)
  change ‖ep‖ ≤ _ at hp
  change ‖em‖ ≤ _ at hm
  have ho : deriv f c / 16 + (ep - em) = f (c + 1/32) - f (c - 1/32) := by
    dsimp only [ep, em, R]; ring
  have he : deriv (deriv f) c / 1024 + (ep + em) =
      f (c + 1/32) + f (c - 1/32) - 2 * f c := by
    dsimp only [ep, em, R]; ring
  rw [← ho] at hodd
  rw [← he] at heven
  have ht := norm_add_le (deriv f c / 16) (ep - em)
  have hd := norm_sub_le ep em
  have hu := norm_sub_le (deriv (deriv f) c / 1024 + (ep + em)) (ep + em)
  rw [add_sub_cancel_right] at hu
  have hs := norm_add_le ep em
  norm_num [norm_div] at ht hu
  constructor <;> linarith

theorem disk_curvature_from_center {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ w ∈ ball c 1, AnalyticAt ℂ f w)
    (hM : ∀ w ∈ closedBall c 1, ‖f w‖ ≤ 70)
    (hcenter : ‖deriv (deriv f) c‖ ≤ 7) :
    ∀ z ∈ closedBall c (1/100), ‖deriv (deriv f) z‖ ≤ 20 := by
  have inside (z : ℂ) (hz : z ∈ closedBall c (1/100))
      (w : ℂ) (hw : w ∈ closedBall z (3/4)) : w ∈ ball c 1 := by
    apply mem_ball.mpr
    linarith [dist_triangle w z c, mem_closedBall.mp hz, mem_closedBall.mp hw]
  have h3 (z : ℂ) (hz : z ∈ closedBall c (1/100)) :
      ‖deriv (deriv (deriv f)) z‖ ≤ 1000 := by
    have ha (w : ℂ) (hw : w ∈ closedBall z (3/4)) :=
      (hf w (inside z hz w hw)).differentiableAt
    have hd : DiffContOnCl ℂ f (ball z (3/4)) := by
      refine ⟨fun w hw => (ha w (ball_subset_closedBall hw)).differentiableWithinAt, ?_⟩
      intro w hw
      exact (ha w ((closure_minimal ball_subset_closedBall isClosed_closedBall) hw)).continuousAt.continuousWithinAt
    have est := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3
      (show (0 : ℝ) < 3/4 by norm_num) hd
      (fun w hw => hM w (ball_subset_closedBall (inside z hz w
        (mem_closedBall.mpr (mem_sphere.mp hw).le))))
    have heq : iteratedDeriv 3 f = deriv (deriv (deriv f)) := calc
      _ = deriv (iteratedDeriv 2 f) := iteratedDeriv_succ
      _ = _ := by rw [show iteratedDeriv 2 f = deriv (iteratedDeriv 1 f) from iteratedDeriv_succ,
        iteratedDeriv_one]
    rw [← heq]
    exact est.trans (by norm_num [Nat.factorial])
  have hd (w : ℂ) (hw : w ∈ closedBall c (1/100)) :
      DifferentiableAt ℂ (deriv (deriv f)) w :=
    (hf w (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by norm_num)))).deriv.deriv.differentiableAt
  intro z hz
  have hv := (convex_closedBall c (1/100)).norm_image_sub_le_of_norm_deriv_le hd h3
    (mem_closedBall_self (by norm_num)) hz
  have ht := norm_add_le (deriv (deriv f) z - deriv (deriv f) c) (deriv (deriv f) c)
  rw [sub_add_cancel] at ht
  have hr := mem_closedBall.mp hz
  rw [dist_eq_norm] at hr
  linarith

-- from e03/library/l06
open scoped ComplexConjugate

theorem cayley_reciprocal_tail {ρ w : ℂ} (hρ : ρ ≠ 2)
    (hw : ‖(-(1 + ρ) / (2 - ρ)) * w‖ < 1) :
    HasSum (fun k : ℕ => (-3 * w / (2 - ρ)^2) * ((-(1 + ρ) / (2 - ρ)) * w)^k)
      ((1 - w) / ((2 - ρ) + (1 + ρ) * w) - 1 / (2 - ρ)) := by
  let q : ℂ := -(1 + ρ) / (2 - ρ)
  have hz : 2 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hw' : ‖q * w‖ < 1 := hw
  have hn : 1 - q * w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hw'
    exact lt_irrefl _ hw'
  have hq : q * (2 - ρ) = -(1 + ρ) := by
    dsimp [q]
    field_simp [hz]
  have hd : (2 - ρ) + (1 + ρ) * w = (2 - ρ) * (1 - q * w) := by
    linear_combination w * hq
  have he : -3 * w / (2 - ρ)^2 = w * (q - 1) / (2 - ρ) := by
    dsimp [q]
    field_simp [hz] <;> ring
  change HasSum (fun k : ℕ => (-3 * w / (2 - ρ)^2) * (q * w)^k) _
  have hid : (1 - w) / ((2 - ρ) + (1 + ρ) * w) - 1 / (2 - ρ) =
      (-3 * w / (2 - ρ)^2) * (1 - q * w)⁻¹ := calc
    _ = (w * (q - 1)) / ((2 - ρ) * (1 - q * w)) := by
      rw [hd]
      apply (eq_div_iff (mul_ne_zero hz hn)).mpr
      rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero hz hn), ← mul_assoc, div_mul_cancel₀ _ hz]
      ring
    _ = _ := by rw [he, ← div_eq_mul_inv, div_div]
  rw [hid]
  exact (hasSum_geometric_of_norm_lt_one hw').mul_left _

theorem cayley_factor_coeff_norm {ρ : ℂ} (hρ : ρ.re = 1 / 2) (k : ℕ) :
    ‖(-3 : ℂ) * (-(1 + ρ) / (2 - ρ))^k / (2 - ρ)^2‖ =
      2 * ((2 - ρ)⁻¹).re := by
  have hre : ((2 : ℂ) - ρ).re = 3 / 2 := by norm_num [Complex.sub_re, hρ]
  have hz : 2 - ρ ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hc : 1 + ρ = conj (2 - ρ) := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, hρ]
  have hq : ‖-(1 + ρ) / (2 - ρ)‖ = 1 := by
    rw [norm_div, norm_neg, hc, Complex.norm_conj, div_self (ne_of_gt (norm_pos_iff.mpr hz))]
  rw [norm_div, norm_mul, norm_pow, hq, one_pow, mul_one, norm_pow, Complex.inv_re, hre,
    ← Complex.sq_norm]
  norm_num <;> ring

theorem cayley_line_coeff_bound {ι : Type*} (ρ : ι → ℂ)
    (hρ : ∀ i, (ρ i).re = 1 / 2)
    (hs : Summable (fun i => ((2 - ρ i)⁻¹).re)) (k : ℕ) :
    ‖∑' i, (-3 : ℂ) * (-(1 + ρ i) / (2 - ρ i))^k / (2 - ρ i)^2‖ ≤
      2 * ∑' i, ((2 - ρ i)⁻¹).re := by
  let f : ι → ℂ := fun i => (-3 : ℂ) * (-(1 + ρ i) / (2 - ρ i))^k / (2 - ρ i)^2
  have hn (i : ι) : ‖f i‖ = 2 * ((2 - ρ i)⁻¹).re := cayley_factor_coeff_norm (hρ i) k
  have hsum : Summable (fun i => ‖f i‖) := by
    simpa only [hn] using hs.mul_left 2
  change ‖∑' i, f i‖ ≤ _
  calc
    ‖∑' i, f i‖ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm hsum
    _ = _ := by simp_rw [hn]; rw [tsum_mul_left]

open scoped BigOperators ComplexConjugate

theorem cayley_factor_is_moment {ρ : ℂ} (hρ : ρ.re = 1 / 2) (n : ℕ) :
    (-3 : ℂ) * (-(1 + ρ) / (2 - ρ))^n / (2 - ρ)^2 =
      (↑(2 * ((2 - ρ)⁻¹).re) : ℂ) * (-(1 + ρ) / (2 - ρ))^(n+1) := by
  let z : ℂ := 2 - ρ
  let q : ℂ := -(1 + ρ) / z
  have hre : z.re = 3 / 2 := by norm_num [z, Complex.sub_re, hρ]
  have hz : z ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hc : 1 + ρ = conj z := by
    apply Complex.ext <;> norm_num [z, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, hρ]
  have hcz : conj z ≠ 0 := by simpa using hz
  have hsum : z + conj z = 3 := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, hre]
  have hm : (↑(2 * (z⁻¹).re) : ℂ) = z⁻¹ + conj (z⁻¹) := by
    apply Complex.ext <;> simp <;> ring
  have hb : (↑(2 * (z⁻¹).re) : ℂ) * q = -3 / z^2 := by
    dsimp only [q]
    rw [hc, hm, map_inv₀, ← hsum]
    field_simp [hz, hcz] <;> ring
  change -3 * q^n / z^2 = (↑(2 * (z⁻¹).re) : ℂ) * q^(n+1)
  calc
    _ = (-3 / z^2) * q^n := by ring
    _ = _ := by rw [← hb, pow_succ]; ring

theorem cayley_unit_kernel (u : ℂ) (hu : ‖u‖ = 1) (j k : ℕ) :
    (u^j * conj (u^k)).re = (u^(if k ≤ j then j-k else k-j)).re := by
  have hunit (n : ℕ) : u^n * conj (u^n) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, hu]
    simp
  by_cases h : k ≤ j
  · have hp : u^j = u^(j-k) * u^k := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [if_pos h, hp, mul_assoc, hunit, mul_one]
  · have hp : u^k = u^j * u^(k-j) := by rw [← pow_add]; congr 1 <;> omega
    rw [if_neg h, hp, map_mul, ← mul_assoc, hunit, one_mul, Complex.conj_re]

theorem cayley_single_phase_form {κ : Type*} [Fintype κ] (u : ℂ) (hu : ‖u‖ = 1)
    (a : κ → ℝ) (e : κ → ℕ) :
    0 ≤ ∑ j, ∑ k, a j * a k * (u^(if e k ≤ e j then e j-e k else e k-e j)).re := by
  classical
  let A (j : κ) : ℂ := (a j : ℂ) * u^(e j)
  have ht (j k : κ) : a j * a k * (u^(if e k ≤ e j then e j-e k else e k-e j)).re =
      (A j * conj (A k)).re := by
    rw [← cayley_unit_kernel u hu]
    dsimp only [A]
    rw [map_mul, Complex.conj_ofReal]
    have h : (a j : ℂ) * u^e j * ((a k : ℂ) * conj (u^e k)) =
        (↑(a j * a k) : ℂ) * (u^e j * conj (u^e k)) := by push_cast; ring
    rw [h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hid : (∑ j, A j) * conj (∑ k, A k) = ∑ j, ∑ k, A j * conj (A k) := by
    rw [map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [ht]
  have hx := congrArg Complex.re hid
  simp only [Complex.mul_conj, Complex.ofReal_re, Complex.re_sum] at hx
  rw [← hx]
  exact Complex.normSq_nonneg _

theorem cayley_toeplitz_moment_form {ι κ : Type*} [Fintype κ]
    (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hs : Summable m) (a : κ → ℝ) (e : κ → ℕ) :
    0 ≤ ∑ j, ∑ k, a j * a k *
      ∑' i, m i * ((u i)^(if e k ≤ e j then e j-e k else e k-e j)).re := by
  classical
  let f (n : ℕ) (i : ι) : ℝ := m i * ((u i)^n).re
  let d (j k : κ) := if e k ≤ e j then e j-e k else e k-e j
  let g (j k : κ) (i : ι) := a j * a k * f (d j k) i
  have hf (n : ℕ) : Summable (f n) := by
    apply Summable.of_norm_bounded hs
    intro i
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm i)]
    have h : |((u i)^n).re| ≤ 1 := by
      simpa only [norm_pow, hu, one_pow] using Complex.abs_re_le_norm ((u i)^n)
    simpa using mul_le_mul_of_nonneg_left h (hm i)
  have hg (j k : κ) : HasSum (g j k) (a j * a k * ∑' i, f (d j k) i) :=
    (hf (d j k)).hasSum.mul_left _
  have H : HasSum (fun i => ∑ j, ∑ k, g j k i)
      (∑ j, ∑ k, a j * a k * ∑' i, f (d j k) i) :=
    hasSum_sum (fun j _ => hasSum_sum (fun k _ => hg j k))
  change 0 ≤ ∑ j, ∑ k, a j * a k * ∑' i, f (d j k) i
  rw [← H.tsum_eq]
  apply tsum_nonneg
  intro i
  have h := mul_nonneg (hm i) (cayley_single_phase_form (u i) (hu i) a e)
  convert h using 1
  simp only [Finset.mul_sum, g, f, d]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

-- from e03/library/l07
theorem folded_inverse_on_line {s : ℂ} (h : s.re = 1 / 2) :
    (-(s - 1 / 2) ^ 2)⁻¹ = (((s.im ^ 2)⁻¹ : ℝ) : ℂ) := by
  have he : s - 1 / 2 = (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;>
      norm_num [Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, h]
  rw [he, mul_pow, Complex.I_sq]
  simp

theorem hankel_quadratic_of_power_sums {ι : Type*} (x : ι → ℝ)
    (hx : ∀ a, 0 ≤ x a) (m : ℕ → ℝ)
    (hs : ∀ n : ℕ, HasSum (fun a => x a ^ (n + 1)) (m n))
    (N : ℕ) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j * m (i + j) := by
  classical
  have exch (S : Finset ℕ) (f : ℕ → ι → ℝ) (g : ℕ → ℝ)
      (hf : ∀ i, HasSum (f i) (g i)) :
      HasSum (fun a => ∑ i ∈ S, f i a) (∑ i ∈ S, g i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _ : ι => (0 : ℝ)) 0)
    | @insert i S hi ih =>
      simpa only [Finset.sum_insert hi] using (hf i).add ih
  have ht : HasSum
      (fun a => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        v i * v j * x a ^ (i + j + 1))
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j * m (i + j)) := by
    apply exch
    intro i
    apply exch
    intro j
    exact (hs (i + j)).mul_left (v i * v j)
  rw [← ht.tsum_eq]
  apply tsum_nonneg
  intro a
  calc
    0 ≤ (∑ i ∈ Finset.range N, v i * x a ^ i) ^ 2 * x a :=
      mul_nonneg (sq_nonneg _) (hx a)
    _ = _ := by
      rw [pow_two]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ (x a) (i + j), pow_add]
      ring

theorem zeta_folded_hankel_of_P {ι : Type*} (hP : P) (ρ : ι → ℂ)
    (hz : ∀ a, riemannZeta (ρ a) = 0)
    (hnt : ∀ a, ¬ ∃ n : ℕ, ρ a = -2 * ((n : ℂ) + 1))
    (h1 : ∀ a, ρ a ≠ 1) (m : ℕ → ℝ)
    (hs : ∀ n : ℕ, HasSum
      (fun a => (((-(ρ a - 1 / 2) ^ 2)⁻¹) ^ (n + 1)).re) (m n))
    (N : ℕ) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j * m (i + j) := by
  apply hankel_quadratic_of_power_sums (fun a => ((ρ a).im ^ 2)⁻¹)
    (fun a => inv_nonneg.mpr (sq_nonneg _)) m _ N v
  intro n
  have he (a : ι) := folded_inverse_on_line (hP (ρ a) (hz a) (hnt a) (h1 a))
  simpa only [he, ← Complex.ofReal_pow, Complex.ofReal_re] using hs n

theorem li_toeplitz_of_cosine_sums {ι : Type*} (θ : ι → ℝ) (L : ℤ → ℝ)
    (hL : ∀ n : ℤ, HasSum (fun a => 1 - Real.cos ((n : ℝ) * θ a)) (L n))
    (N : ℕ) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j *
      (L ((i : ℤ) - (j : ℤ) + 1) - 2 * L ((i : ℤ) - (j : ℤ)) +
       L ((i : ℤ) - (j : ℤ) - 1)) := by
  classical
  let c (a : ι) (i : ℕ) := Real.cos ((i : ℝ) * θ a)
  let d (a : ι) (i : ℕ) := Real.sin ((i : ℝ) * θ a)
  let k (a : ι) := 2 * (1 - Real.cos (θ a))
  have hb (i j : ℕ) : HasSum
      (fun a => k a * (c a i * c a j + d a i * d a j))
      (L ((i : ℤ) - (j : ℤ) + 1) - 2 * L ((i : ℤ) - (j : ℤ)) +
        L ((i : ℤ) - (j : ℤ) - 1)) := by
    let n : ℤ := (i : ℤ) - (j : ℤ)
    have he (a : ι) :
        1 - Real.cos (((n + 1 : ℤ) : ℝ) * θ a) -
        2 * (1 - Real.cos ((n : ℝ) * θ a)) +
        (1 - Real.cos (((n - 1 : ℤ) : ℝ) * θ a)) =
        k a * (c a i * c a j + d a i * d a j) := by
      dsimp only [n, k, c, d]
      push_cast
      simp only [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, Real.sin_sub]
      ring
    simpa only [Pi.add_apply, Pi.sub_apply, he] using
      (((hL (n + 1)).sub ((hL n).mul_left 2)).add (hL (n - 1)))
  have exch (S : Finset ℕ) (f : ℕ → ι → ℝ) (g : ℕ → ℝ)
      (hf : ∀ i, HasSum (f i) (g i)) :
      HasSum (fun a => ∑ i ∈ S, f i a) (∑ i ∈ S, g i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _ : ι => (0 : ℝ)) 0)
    | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih
  have ht : HasSum
      (fun a => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        v i * v j * (k a * (c a i * c a j + d a i * d a j)))
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j *
        (L ((i : ℤ) - (j : ℤ) + 1) - 2 * L ((i : ℤ) - (j : ℤ)) +
         L ((i : ℤ) - (j : ℤ) - 1))) := by
    apply exch
    intro i
    apply exch
    intro j
    exact (hb i j).mul_left (v i * v j)
  rw [← ht.tsum_eq]
  apply tsum_nonneg
  intro a
  calc
    0 ≤ k a * ((∑ i ∈ Finset.range N, v i * c a i) ^ 2 +
        (∑ i ∈ Finset.range N, v i * d a i) ^ 2) :=
      mul_nonneg (by dsimp [k]; linarith [Real.cos_le_one (θ a)])
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

-- from e04/library/l00
open MeasureTheory Set Filter
open scoped Topology

theorem hardy_fit_zero_gap (c : ℕ → ℂ) {a : ℂ} (ha : ‖a‖ < 1)
    {E : ℝ} (hb : ∀ N, (∑ k ∈ Finset.range N, ‖c k‖ ^ 2) ≤ E)
    (hz : HasSum (fun k : ℕ => c k * a ^ (k + 1)) (-1)) :
    1 - ‖a‖ ^ 2 ≤ E * ‖a‖ ^ 2 := by
  let u := ‖a‖ ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hu1 : u < 1 := by
    dsimp [u]
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + ‖a‖ by positivity)]
  have he : 0 ≤ E := by simpa using hb 0
  have hk (k : ℕ) : (‖a‖ ^ (k + 1)) ^ 2 = u * u ^ k := by
    calc
      _ = (‖a‖ ^ 2) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by dsimp [u]; rw [pow_succ, mul_comm]
  have hN (N : ℕ) :
      ‖∑ k ∈ Finset.range N, c k * a ^ (k + 1)‖ ^ 2 ≤
        E * ∑ k ∈ Finset.range N, u * u ^ k := by
    have hh := norm_sum_le (Finset.range N) (fun k => c k * a ^ (k + 1))
    simp only [norm_mul, norm_pow] at hh
    calc
      _ ≤ (∑ k ∈ Finset.range N, ‖c k‖ * ‖a‖ ^ (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun k => ‖c k‖)
        (fun k => ‖a‖ ^ (k + 1))).trans (by
          simp_rw [hk]
          exact mul_le_mul_of_nonneg_right (hb N)
            (Finset.sum_nonneg (fun _ _ => mul_nonneg hu (pow_nonneg hu _))))
  have hg := ((hasSum_geometric_of_lt_one hu hu1).mul_left u).tendsto_sum_nat
  have h := le_of_tendsto_of_tendsto' (hz.tendsto_sum_nat.norm.pow 2)
    (tendsto_const_nhds.mul hg) hN
  have h' : (1 : ℝ) ≤ (E * u) / (1 - u) := by
    simpa [div_eq_mul_inv, mul_assoc] using h
  simpa only [one_mul] using (le_div_iff₀ (sub_pos.mpr hu1)).mp h'

-- from e04/library/l01
theorem P_of_hardy_polynomial_fits (Q : ℕ → Polynomial ℂ) (c : ℕ → ℕ → ℂ)
    (E : ℕ → ℝ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, E n < ε)
    (henergy : ∀ n N, (∑ k ∈ Finset.range N, ‖c n k‖ ^ 2) ≤ E n)
    (hseries : ∀ n (s : ℂ), 1 / 2 < s.re → s.re < 1 →
      HasSum (fun k : ℕ => c n k * (1 - s⁻¹) ^ (k + 1))
        ((Q n).eval (1 - s⁻¹) * ((1 - s⁻¹) * riemannZeta s) - 1)) : P := by
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have hs : s ≠ 0 := by rintro rfl; norm_num at hl
  let a := 1 - s⁻¹
  have ha : ‖a‖ < 1 := by
    rw [show a = (s - 1) / s by dsimp [a]; field_simp [hs], norm_div,
      div_lt_one (norm_pos_iff.mpr hs)]
    by_contra! hle
    have hsq := pow_le_pow_left₀ (norm_nonneg s) hle 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hsq
    nlinarith
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + ‖a‖ by positivity)]
  obtain ⟨n, hn⟩ := hsmall _ hpos
  have hc : HasSum (fun k : ℕ => c n k * a ^ (k + 1)) (-1) := by
    simpa only [hz, mul_zero, zero_sub, a] using hseries n s hl hu
  have hE : 0 ≤ E n := by simpa using henergy n 0
  have h := hardy_fit_zero_gap (c n) ha (henergy n) hc
  exact (not_lt_of_ge (h.trans (mul_le_of_le_one_right hE (by linarith only [hpos])))) hn

-- from e05/library/l00
open Set Filter
open scoped Topology

theorem dyadic_cpow_step (s : ℂ) (hs : -1 ≤ s.re)
    {X x : ℝ} (hX : 0 < X) (hx : X ≤ x) :
    ‖(x : ℂ) ^ (-s) - ((x : ℂ) + 1) ^ (-s)‖ ≤
      ‖s‖ * X ^ (-s.re - 1) := by
  let f (t : ℝ) := (t : ℂ) ^ (-s)
  let g (t : ℝ) := (-s) * (t : ℂ) ^ (-s - 1)
  have hd (t : ℝ) (ht : t ∈ Set.Ici X) :
      HasDerivWithinAt f (g t) (Set.Ici X) t := by
    have ht0 : 0 < t := hX.trans_le ht
    have hsl : (t : ℂ) ∈ Complex.slitPlane := Or.inl ht0
    have hc : HasDerivAt (fun z : ℂ => z ^ (-s)) (g t) (t : ℂ) := by
      simpa only [g, id_eq, mul_one] using
        ((hasDerivAt_id (t : ℂ)).cpow_const (c := -s) hsl)
    exact hc.comp_ofReal.hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Set.Ici X) : ‖g t‖ ≤ ‖s‖ * X ^ (-s.re - 1) := by
    have ht0 : 0 < t := hX.trans_le ht
    simp only [g, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX ht (by linarith))
      (norm_nonneg _)
  have hconv : Convex ℝ (Set.Ici X) := convex_Ici ..
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show x + 1 ∈ Set.Ici X from by change X ≤ x + 1; linarith)
    (show x ∈ Set.Ici X from hx)
  rw [show x - (x + 1) = -(1 : ℝ) by ring, norm_neg, norm_one, mul_one] at h
  simpa only [f, Complex.ofReal_add, Complex.ofReal_one] using h

theorem dyadic_cpow_block (m : ℕ → ℝ) (s : ℂ) (hs : -1 ≤ s.re)
    (X : ℕ) (hX : 0 < X) :
    (∑ n ∈ Finset.Ico X (2 * X),
      ‖(m n : ℂ) * ((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s))‖) ≤
      ‖s‖ * (X : ℝ) ^ (-s.re - 1) *
        Real.sqrt ((X : ℝ) * ∑ n ∈ Finset.Ico X (2 * X), m n ^ 2) := by
  let S := Finset.Ico X (2 * X)
  let A := ‖s‖ * (X : ℝ) ^ (-s.re - 1)
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hX'.le _)
  have hcard : S.card = X := by
    change (Finset.Ico X (2 * X)).card = X
    rw [Nat.card_Ico]
    omega
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => |m n|)
  have hsq : (∑ n ∈ S, |m n|) ^ 2 ≤ (X : ℝ) * ∑ n ∈ S, m n ^ 2 := by
    simpa [hcard, sq_abs] using hcs
  change (∑ n ∈ S, _) ≤ A * Real.sqrt ((X : ℝ) * ∑ n ∈ S, m n ^ 2)
  calc
    _ ≤ ∑ n ∈ S, A * |m n| := by
      apply Finset.sum_le_sum
      intro n hn
      have hxn : X ≤ n := (Finset.mem_Ico.mp hn).1
      have hstep := dyadic_cpow_step s hs hX' (show (X : ℝ) ≤ n by exact_mod_cast hxn)
      calc
        _ = |m n| * ‖(n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s)‖ := by
          simp [Real.norm_eq_abs]
        _ ≤ |m n| * A := mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
        _ = _ := mul_comm _ _
    _ = A * ∑ n ∈ S, |m n| := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) hA

theorem dyadic_rpow_two (j : ℕ) (v : ℝ) :
    ((2 : ℝ) ^ j) ^ v = ((2 : ℝ) ^ v) ^ j := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ v) j,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ)]

theorem dyadic_geometric_majorant {B C δ σ R t : ℝ} (j : ℕ)
    (hC : 0 ≤ C) (hσ : 1 / 2 + δ ≤ σ) (ht : 0 ≤ t) (htR : t ≤ R)
    (hB : B ≤ C ^ 2 * ((2 : ℝ) ^ j) ^ (2 + δ)) :
    t * ((2 : ℝ) ^ j) ^ (-σ - 1) * Real.sqrt ((2 : ℝ) ^ j * B) ≤
      R * C * ((2 : ℝ) ^ (-δ / 2)) ^ j := by
  let X : ℝ := 2 ^ j
  have hX : 0 < X := by positivity
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  change B ≤ C ^ 2 * X ^ (2 + δ) at hB
  have hsqrt : Real.sqrt (X * B) ≤ C * X ^ ((3 + δ) / 2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hC (Real.rpow_nonneg hX.le _), ?_⟩
    have hp : X ^ (1 : ℝ) * X ^ (2 + δ) = (X ^ ((3 + δ) / 2)) ^ 2 := by
      rw [pow_two, ← Real.rpow_add hX, ← Real.rpow_add hX]
      congr 1 <;> ring
    calc
      X * B ≤ X * (C ^ 2 * X ^ (2 + δ)) := mul_le_mul_of_nonneg_left hB hX.le
      _ = C ^ 2 * (X ^ (1 : ℝ) * X ^ (2 + δ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [hp, mul_pow]
  have he : X ^ ((-σ - 1) + (3 + δ) / 2) ≤ X ^ (-δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  change t * X ^ (-σ - 1) * _ ≤ _
  calc
    _ ≤ t * X ^ (-σ - 1) * (C * X ^ ((3 + δ) / 2)) :=
      mul_le_mul_of_nonneg_left hsqrt (mul_nonneg ht (Real.rpow_nonneg hX.le _))
    _ = (t * C) * X ^ ((-σ - 1) + (3 + δ) / 2) := by rw [Real.rpow_add hX]; ring
    _ ≤ (R * C) * X ^ (-δ / 2) := mul_le_mul (mul_le_mul_of_nonneg_right htR hC)
      he (Real.rpow_nonneg hX.le _) (mul_nonneg (ht.trans htR) hC)
    _ = _ := congrArg (fun y : ℝ => R * C * y) (dyadic_rpow_two j _)

def DyadicMeanSquare (m : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
    (∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), m n ^ 2) ≤
      C ^ 2 * ((2 : ℝ) ^ j) ^ (2 + δ)

noncomputable def dyadicAbelBlock (m : ℕ → ℝ) (j : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j),
    (m n : ℂ) * ((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s))

noncomputable def dyadicAbel (m : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' j, dyadicAbelBlock m j s

theorem dyadicAbelBlock_diff (m : ℕ → ℝ) (j : ℕ) :
    Differentiable ℂ (dyadicAbelBlock m j) := by
  let S : Finset ℕ := Finset.Ico (2 ^ j) (2 * 2 ^ j)
  have he : dyadicAbelBlock m j = fun z : ℂ => ∑ n ∈ S,
      (m n : ℂ) * (Complex.exp (Complex.log (n : ℂ) * (-z)) -
        Complex.exp (Complex.log ((n : ℂ) + 1) * (-z))) := by
    funext z
    unfold dyadicAbelBlock
    apply Finset.sum_congr rfl
    intro n hn
    have hp : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) j)
      (Finset.mem_Ico.mp hn).1
    have hn₁ : (n : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hn₂ : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
    rw [Complex.cpow_def_of_ne_zero hn₁, Complex.cpow_def_of_ne_zero hn₂]
  rw [he]
  fun_prop

theorem dyadic_local_majorant {m : ℕ → ℝ} (h : DyadicMeanSquare m)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    ∃ U : Set ℂ, IsOpen U ∧ s ∈ U ∧ ∃ u : ℕ → ℝ,
      Summable u ∧ ∀ j, ∀ z ∈ U, ‖dyadicAbelBlock m j z‖ ≤ u j := by
  let δ := (s.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, hC, hB⟩ := h δ hδ
  let R := ‖s‖ + 1
  let U := {z : ℂ | 1 / 2 + δ < z.re} ∩ Metric.ball 0 R
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsu : s ∈ U := by
    constructor
    · change 1 / 2 + δ < s.re
      dsimp [δ]; linarith
    · simp [Metric.mem_ball, R]
  let q := (2 : ℝ) ^ (-δ / 2)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨U, ho, hsu, fun j => R * C * q ^ j,
    (summable_geometric_of_lt_one hq0 hq1).mul_left _, ?_⟩
  intro j z hz
  have hzσ : 1 / 2 + δ < z.re := hz.1
  have hzR : ‖z‖ ≤ R := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hz.2).le
  have hb := dyadic_cpow_block m z (by linarith : -1 ≤ z.re)
    ((2 : ℕ) ^ j) (by positivity)
  have hg := dyadic_geometric_majorant j hC hzσ.le (norm_nonneg z) hzR (hB j)
  apply le_trans (norm_sum_le _ _)
  exact (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb :
    (∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), ‖(m n : ℂ) *
      ((n : ℂ) ^ (-z) - ((n : ℂ) + 1) ^ (-z))‖) ≤ _).trans hg

theorem dyadicAbel_diff {m : ℕ → ℝ} (h : DyadicMeanSquare m) :
    DifferentiableOn ℂ (dyadicAbel m) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  obtain ⟨U, ho, hsu, u, hu, hb⟩ := dyadic_local_majorant h hs
  have hd : DifferentiableOn ℂ (dyadicAbel m) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun j => (dyadicAbelBlock_diff m j).differentiableOn) ho hb
  exact ((hd s hsu).differentiableAt (ho.mem_nhds hsu)).differentiableWithinAt

theorem dyadic_boundary_decay {m : ℕ → ℝ} (hm : DyadicMeanSquare m)
    {s : ℂ} (hs : 3 < s.re) :
    Tendsto (fun j : ℕ => (m (2 ^ j) : ℂ) * (((2 ^ j : ℕ) : ℂ) ^ (-s)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hB⟩ := hm 2 (by norm_num)
  let q := (2 : ℝ) ^ (2 - s.re)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have bound (j : ℕ) :
      ‖(m (2 ^ j) : ℂ) * (((2 ^ j : ℕ) : ℂ) ^ (-s))‖ ≤ C * q ^ j := by
    have hp : 0 < (2 : ℕ) ^ j := by positivity
    have hmem : (2 : ℕ)^j ∈ Finset.Ico (2^j) (2 * 2^j) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hsingle := Finset.single_le_sum
      (fun n (_ : n ∈ Finset.Ico ((2 : ℕ)^j) (2 * 2^j)) => sq_nonneg (m n)) hmem
    have h4 : ((2 : ℝ)^j)^((2 : ℝ)+2) = ((2 : ℝ)^j)^(4 : ℕ) := by norm_num
    have hh := hB j
    rw [h4] at hh
    have hmag : |m (2^j)| ≤ C * ((2 : ℝ)^j)^2 := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, (hsingle.trans hh).trans_eq (by ring)⟩
    have hnorm : ‖((2 ^ j : ℕ) : ℂ) ^ (-s)‖ = ((2 : ℝ)^j)^(-s.re) := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < (2 : ℝ)^j by positivity) (-s)
    rw [norm_mul, hnorm]
    calc
      _ = |m (2^j)| * ((2 : ℝ)^j)^(-s.re) := by simp [Real.norm_eq_abs]
      _ ≤ (C * ((2 : ℝ)^j)^2) * ((2 : ℝ)^j)^(-s.re) :=
        mul_le_mul_of_nonneg_right hmag (Real.rpow_nonneg (by positivity) _)
      _ = C * q^j := by
        dsimp only [q]
        rw [← dyadic_rpow_two, sub_eq_add_neg, Real.rpow_add (by positivity : 0 < (2 : ℝ)^j)]
        norm_num <;> ring
  exact squeeze_zero_norm bound (by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))

-- from e05/library/l01
open Filter
open scoped Topology

theorem hurwitz_half_seed_factor {s : ℂ} (hs : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) s =
      (Complex.exp (Complex.log 2 * s) - 1) * riemannZeta s := by
  let Z := fun j : ZMod 2 => HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s
  have hfull : (2 : ℂ) ^ (-s) * (∑ j, Z j) = riemannZeta s := by
    simpa [Z, ZMod.LFunction, HurwitzZeta.expZeta_zero] using
      (ZMod.LFunction_stdAddChar_eq_expZeta (0 : ZMod 2) (s := s) (Or.inr hs))
  have hsum : (∑ j, Z j) = Z 0 + Z 1 := Fin.sum_univ_two _
  have hzero : Z 0 = riemannZeta s := by simp [Z, HurwitzZeta.hurwitzZeta_zero]
  rw [hsum, hzero] at hfull
  have hinv : Complex.exp (Complex.log 2 * s) * (2 : ℂ) ^ (-s) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ← Complex.exp_add]
    simp
  change Z 1 = _
  linear_combination Complex.exp (Complex.log 2 * s) * hfull -
    (riemannZeta s + Z 1) * hinv

theorem hurwitz_half_simple_seed {s : ℂ} (hre : s.re = 0)
    (hphase : Complex.exp (Complex.log 2 * s) = 1) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) s = 0 ∧
    HasDerivAt (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)))
      (Complex.log 2 * riemannZeta s) s ∧
    Complex.log 2 * riemannZeta s ≠ 0 := by
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hre
  have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : riemannZeta s ≠ 0 := by
    intro h
    exact riemannZeta_ne_zero_of_one_le_re
      (show 1 ≤ (1 - s).re by simp [Complex.sub_re, hre])
      (reflect_nontrivial_zero h hnt h1)
  have hlog : Complex.log 2 ≠ 0 := by
    intro he
    have h := Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)
    rw [he, Complex.exp_zero] at h
    norm_num at h
  refine ⟨by rw [hurwitz_half_seed_factor h1, hphase, sub_self, zero_mul],
    ?_, mul_ne_zero hlog hz⟩
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (Complex.log 2 * z) - 1)
      (Complex.log 2) s := by
    convert (((Complex.hasDerivAt_exp _).comp s
      ((hasDerivAt_id s).const_mul (Complex.log 2))).sub_const 1) using 1 <;> simp [hphase]
  have hp := hd.mul (differentiableAt_riemannZeta h1).hasDerivAt
  simp only [hphase, sub_self, zero_mul, add_zero] at hp
  have heq : HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) =ᶠ[𝓝 s]
      (fun z => (Complex.exp (Complex.log 2 * z) - 1) * riemannZeta z) := by
    filter_upwards [eventually_ne_nhds h1] with z hz1
    exact hurwitz_half_seed_factor hz1
  exact hp.congr_of_eventuallyEq heq

noncomputable def hurwitzHalfSeed (k : ℤ) : ℂ :=
  ((2 * Real.pi * (k : ℝ) / Real.log 2 : ℝ) : ℂ) * Complex.I

theorem hurwitz_half_integer_simple_seed (k : ℤ) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) (hurwitzHalfSeed k) = 0 ∧
    HasDerivAt (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)))
      (Complex.log 2 * riemannZeta (hurwitzHalfSeed k)) (hurwitzHalfSeed k) ∧
    Complex.log 2 * riemannZeta (hurwitzHalfSeed k) ≠ 0 := by
  apply hurwitz_half_simple_seed
  · simp only [hurwitzHalfSeed, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero]
  · have hl : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
      simpa using Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)
    have hcancel : Real.log 2 * (2 * Real.pi * (k : ℝ) / Real.log 2) =
        2 * Real.pi * (k : ℝ) := by
      field_simp [(Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']
    rw [Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    rw [hurwitzHalfSeed, ← hl, ← mul_assoc, ← Complex.ofReal_mul, hcancel]
    push_cast
    ring

-- from e05/library/l02
theorem robin_envelope_le_endpoints {C t K l x u : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hl : 0 < l) (hlx : l ≤ x) (hxu : x ≤ u) :
    C * Real.exp (t * x) - K * Real.log x ≤
      max (C * Real.exp (t * l) - K * Real.log l)
          (C * Real.exp (t * u) - K * Real.log u) := by
  have hx : 0 < x := hl.trans_le hlx
  let m := C * Real.exp (t * x) * t - K / x
  have tangent (y : ℝ) (hy : 0 < y) :
      C * Real.exp (t * x) - K * Real.log x + m * (y - x) ≤
        C * Real.exp (t * y) - K * Real.log y := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * (y - x)))
      (mul_nonneg hC (Real.exp_pos (t * x)).le)
    have hex : C * Real.exp (t * x) * Real.exp (t * (y - x)) =
        C * Real.exp (t * y) := by
      rw [mul_assoc, ← Real.exp_add, show t * x + t * (y - x) = t * y by ring]
    rw [hex] at he
    have hg := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hg
    have hk := mul_le_mul_of_nonneg_left hg hK
    rw [show K * (y / x - 1) = K / x * (y - x) by
      field_simp [hx.ne'] <;> ring] at hk
    dsimp only [m]
    linarith only [he, hk]
  by_cases hm : 0 ≤ m
  · apply le_trans _ (le_max_right _ _)
    linarith only [tangent u (hx.trans_le hxu), mul_nonneg hm (sub_nonneg.mpr hxu)]
  · apply le_trans _ (le_max_left _ _)
    linarith only [tangent l hl,
      mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hm) (sub_nonpos.mpr hlx)]

theorem robin_gap_between_maximizers (r : ℕ → ℝ) {a n b : ℕ} {t C K : ℝ}
    (ha : 1 < a) (han : a ≤ n) (hnb : n ≤ b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hA : r a / (a : ℝ) ^ t = C) (hB : r b / (b : ℝ) ^ t = C)
    (hN : r n / (n : ℝ) ^ t ≤ C) :
    r n - K * Real.log (Real.log (n : ℝ)) ≤
      max (r a - K * Real.log (Real.log (a : ℝ)))
          (r b - K * Real.log (Real.log (b : ℝ))) := by
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hnb' : (n : ℝ) ≤ b := by exact_mod_cast hnb
  have hp (k : ℕ) (hk : 0 < k) :
      (k : ℝ) ^ t = Real.exp (t * Real.log (k : ℝ)) := by
    rw [Real.rpow_def_of_pos (show 0 < (k : ℝ) by exact_mod_cast hk), mul_comm]
  rw [hp a (by omega)] at hA
  rw [hp b (by omega)] at hB
  rw [hp n (by omega)] at hN
  have H := robin_envelope_le_endpoints (t := t) hC hK (Real.log_pos ha')
    (Real.log_le_log (by linarith) han') (Real.log_le_log (by linarith) hnb')
  rw [← (div_eq_iff (Real.exp_ne_zero _)).mp hA,
    ← (div_eq_iff (Real.exp_ne_zero _)).mp hB] at H
  exact (sub_le_sub_right ((div_le_iff₀ (Real.exp_pos _)).mp hN) _).trans H

-- from e06/library/l00
open scoped BigOperators ComplexConjugate
open Complex

theorem cluster_three_discriminant (x y z : ℂ) (S : ℕ → ℂ)
    (hS : ∀ k, S k = x^k + y^k + z^k) :
    S 0 * (S 2 * S 4 - S 3 ^ 2) - S 1 * (S 1 * S 4 - S 2 * S 3) +
      S 2 * (S 1 * S 3 - S 2 ^ 2) = ((x-y) * (x-z) * (y-z)) ^ 2 := by
  simp only [hS]
  ring

theorem cluster_three_conjugate_discriminant (x : ℝ) (z : ℂ) :
    ((((x : ℂ)-z) * ((x : ℂ)-conj z) * (z-conj z)) ^ 2).re =
      -4 * (Complex.normSq ((x : ℂ)-z)) ^ 2 * z.im ^ 2 := by
  simp [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im] <;> ring

-- from e06/library/l01
noncomputable def foldedFilterMoment (m : ℕ → ℝ) (a b : ℝ) (j : ℕ) : ℝ :=
  m j + 2*a*m (j+1) + (a^2+2*b)*m (j+2) + 2*a*b*m (j+3) + b^2*m (j+4)

theorem filtered_folded_det_of_hankel (m : ℕ → ℝ) (a b : ℝ)
    (h : ∀ v : ℕ → ℝ, 0 ≤ ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
      v i * v j * m (i+j)) :
    0 ≤ foldedFilterMoment m a b 0 * foldedFilterMoment m a b 2 -
      (foldedFilterMoment m a b 1)^2 := by
  let A := foldedFilterMoment m a b 0
  let B := foldedFilterMoment m a b 1
  let C := foldedFilterMoment m a b 2
  change 0 ≤ A*C - B^2
  have hQ (u w : ℝ) : 0 ≤ u^2*A + 2*u*w*B + w^2*C := by
    let v : ℕ → ℝ
      | 0 => u
      | 1 => a*u+w
      | 2 => b*u+a*w
      | 3 => b*w
      | _ => 0
    have H := h v
    norm_num [Finset.sum_range_succ, v] at H
    dsimp only [A, B, C, foldedFilterMoment]
    norm_num <;> linarith only [H]
  have hA : 0 ≤ A := by simpa using hQ 1 0
  by_cases h0 : A = 0
  · have H := hQ (-(C+1)) (2*B)
    rw [h0] at H ⊢
    linarith only [H]
  · have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm h0)
    have H : 0 ≤ A*(A*C-B^2) := by linarith only [hQ (-B) A]
    by_contra! hneg
    exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg hpos hneg)

theorem zeta_filtered_folded_det_of_P {ι : Type*} (hP : P) (ρ : ι → ℂ)
    (hz : ∀ i, riemannZeta (ρ i) = 0)
    (hnt : ∀ i, ¬ ∃ n : ℕ, ρ i = -2 * ((n : ℂ) + 1))
    (h1 : ∀ i, ρ i ≠ 1) (m : ℕ → ℝ)
    (hs : ∀ n : ℕ, HasSum
      (fun i => (((-(ρ i - 1 / 2)^2)⁻¹)^(n+1)).re) (m n))
    (a b : ℝ) :
    0 ≤ foldedFilterMoment m a b 0 * foldedFilterMoment m a b 2 -
      (foldedFilterMoment m a b 1)^2 := by
  exact filtered_folded_det_of_hankel m a b
    (zeta_folded_hankel_of_P hP ρ hz hnt h1 m hs 4)

-- from e06/library/l02
noncomputable def foldedBoxLower : ℕ → ℝ
  | 0 => 23104993115
  | 1 => 7434519857
  | 2 => 5766957256
  | 3 => 5304253442
  | 4 => 5141862640
  | 5 => 5080619044
  | _ => 5058128463

noncomputable def foldedBoxGram (h : ℕ → ℝ) (x y z t : ℝ) : ℝ :=
  h 0*x^2 + 2*h 1*x*y + h 2*(y^2+2*x*z) + 2*h 3*(x*t+y*z) +
  h 4*(z^2+2*y*t) + 2*h 5*z*t + h 6*t^2

set_option maxHeartbeats 2000000 in
theorem folded_box_coercive {h : ℕ → ℝ}
    (hh : ∀ i < 7, foldedBoxLower i ≤ h i ∧ h i ≤ foldedBoxLower i + 1)
    (x y z t : ℝ) :
    1000000*(x^2+y^2+z^2+t^2) ≤ foldedBoxGram h x y z t := by
  let e (i : ℕ) := h i - foldedBoxLower i
  have he (i : ℕ) (hi : i < 7) : 0 ≤ e i ∧ e i ≤ 1 := by
    dsimp only [e]
    obtain ⟨hl, hu⟩ := hh i hi
    constructor <;> linarith only [hl, hu]
  have hc (i : ℕ) (hi : i < 7) (a b : ℝ) :
      0 ≤ a^2+b^2+2*e i*a*b := by
    obtain ⟨hl,hu⟩ := he i hi
    linarith only [mul_nonneg hl (sq_nonneg (a+b)),
      mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have herr : 0 ≤ foldedBoxGram e x y z t + 3*(x^2+y^2+z^2+t^2) := by
    dsimp only [foldedBoxGram]
    linarith only [hc 1 (by decide) x y, hc 2 (by decide) x z, hc 3 (by decide) x t,
      hc 3 (by decide) y z, hc 4 (by decide) y t, hc 5 (by decide) z t,
      mul_nonneg (he 0 (by decide)).1 (sq_nonneg x),
      mul_nonneg (he 2 (by decide)).1 (sq_nonneg y),
      mul_nonneg (he 4 (by decide)).1 (sq_nonneg z),
      mul_nonneg (he 6 (by decide)).1 (sq_nonneg t)]
  have hbase : 0 ≤ foldedBoxGram foldedBoxLower x y z t - 1000003*(x^2+y^2+z^2+t^2) := by
    calc
      (0 : ℝ) ≤
          (23103993112*x + 7434519857*y + 5766957256*z + 5304253442*t)^2 / 23103993112 +
          (77944551153271140887*y + 79674876754068059112*z + 79362981476300537886*t)^2 /
            1800830372963108095321629570344 +
          (13740984583963472858804284171*z + 19123103121167568425821105840*t)^2 /
            1071034875801051076474946855988594318532524999677 +
          (5309883837515617747446244122632384 / 13740984583963472858804284171)*t^2 := by
        positivity
      _ = _ := by norm_num [foldedBoxGram, foldedBoxLower] <;> ring
  have hadd : foldedBoxGram h x y z t =
      foldedBoxGram foldedBoxLower x y z t + foldedBoxGram e x y z t := by
    dsimp only [foldedBoxGram, e]
    ring
  rw [hadd]
  linarith only [hbase, herr]

set_option maxHeartbeats 2000000 in
theorem folded_box_uniform_filter (m : ℕ → ℝ)
    (hh : ∀ i < 7, foldedBoxLower i ≤ 10^12 * 200^i * m i ∧
      10^12 * 200^i * m i ≤ foldedBoxLower i + 1) (a b : ℝ) :
    let f := fun j : ℕ =>
      m j + 2*a*m (j+1) + (a^2+2*b)*m (j+2) + 2*a*b*m (j+3) + b^2*m (j+4)
    1 / 40000000000000000 ≤ f 0 * f 2 - (f 1)^2 := by
  let f (j : ℕ) :=
    m j + 2*a*m (j+1) + (a^2+2*b)*m (j+2) + 2*a*b*m (j+3) + b^2*m (j+4)
  change 1 / 40000000000000000 ≤ f 0 * f 2 - (f 1)^2
  let h (i : ℕ) := (10:ℝ)^12 * 200^i * m i
  have hQ (u w : ℝ) :
      1000000*(u^2+((a*u+w)/200)^2+((b*u+a*w)/40000)^2+(b*w/8000000)^2) ≤
      10^12*(u^2*f 0+2*u*w*f 1+w^2*f 2) :=
    (folded_box_coercive (h := h) hh u ((a*u+w)/200)
      ((b*u+a*w)/40000) (b*w/8000000)).trans_eq (by
        norm_num [foldedBoxGram, h, f] <;> ring)
  have hC : 1 / 40000000000 ≤ f 2 := by
    linarith only [hQ 0 1, sq_nonneg (a/40000), sq_nonneg (b/8000000)]
  have hpos : 0 < f 2 :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 40000000000) hC
  have hu (u w : ℝ) : u^2 / 1000000 ≤ u^2*f 0+2*u*w*f 1+w^2*f 2 := by
    linarith only [hQ u w, sq_nonneg ((a*u+w)/200),
      sq_nonneg ((b*u+a*w)/40000), sq_nonneg (b*w/8000000)]
  have hd : f 2 / 1000000 ≤ f 0*f 2-(f 1)^2 := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hu (f 2) (-(f 1))]
  linarith only [hd, hC]

-- from e08/library/l00
theorem nmShell_dyadic_decay (h : ℕ) : (3/5 : ℝ)^(2*h) ≤ 1 / ((2^h : ℕ) : ℝ) := by
  simpa only [pow_mul, div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat] using
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (3/5)^2)
      (by norm_num : (3/5 : ℝ)^2 ≤ 1/2) h

-- from e08/library/l01
noncomputable def mobTent (x u : ℝ) : ℝ :=
  max (x - u) 0 - 3 * max (x / 2 - u) 0 + 2 * max (x / 4 - u) 0

theorem mobTent_eq (x u : ℝ) (hx : 0 ≤ x) :
    mobTent x u = max (min (2 * u - x / 2) (x - u)) 0 := by
  unfold mobTent
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem mobFilter_inverse_partial (F : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, ((2 : ℝ) ^ (j + 1) - 1) *
      (F j - 3 * F (j + 1) + 2 * F (j + 2))) =
      F 0 - ((2 : ℝ) ^ (J + 1) - 1) * F J +
        ((2 : ℝ) ^ (J + 1) - 2) * F (J + 1) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : ℝ) (J + 1)]
    ring

-- from e08/library/l02
open scoped BigOperators
open NormedSpace

theorem poissonNewton_partial_kernel (u : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, u * (1 - u)^k) = 1 - (1 - u)^K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem poissonNewton_scalar (x u : ℝ) :
    HasSum (fun K : ℕ =>
      (Real.exp (-x) * x^K / (K.factorial : ℝ)) * (1 - (1 - u)^K))
      (1 - Real.exp (-x * u)) := by
  have hex (t : ℝ) :
      HasSum (fun K : ℕ => t^K / (K.factorial : ℝ)) (Real.exp t) := by
    simpa only [Real.exp_eq_exp_ℝ] using expSeries_div_hasSum_exp t
  have he : Real.exp (-x) * (Real.exp x - Real.exp (x * (1 - u))) =
      1 - Real.exp (-x * u) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      show -x + x * (1 - u) = -x * u by ring]
  rw [← he]
  convert ((hex x).sub (hex (x * (1 - u)))).mul_left (Real.exp (-x)) using 1
  funext K
  simp only [mul_pow]
  ring

theorem poissonNewton_infinite {ι : Type*} (a u : ι → ℝ)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (ha : Summable (fun n => |a n| * u n)) {x : ℝ} (hx : 0 ≤ x) :
    let w := fun K : ℕ => Real.exp (-x) * x^K / (K.factorial : ℝ)
    Summable (fun p : ι × ℕ => a p.1 * (w p.2 * (1 - (1 - u p.1)^p.2))) ∧
    (∑' K : ℕ, w K * (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k))) =
      ∑' n, a n * (1 - Real.exp (-x * u n)) := by
  classical
  let w := fun K : ℕ => Real.exp (-x) * x^K / (K.factorial : ℝ)
  let f := fun (n : ι) (K : ℕ) => a n * (w K * (1 - (1 - u n)^K))
  let g := fun (n : ι) (K : ℕ) => |a n| * (w K * (1 - (1 - u n)^K))
  have hw (K : ℕ) : 0 ≤ w K := by dsimp [w]; positivity
  have hp (n : ι) (K : ℕ) : (1 - u n)^K ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (hu n).2) (by linarith [(hu n).1])
  have ht (n : ι) (K : ℕ) := sub_nonneg.mpr (hp n K)
  have hg (n : ι) : HasSum (g n) (|a n| * (1 - Real.exp (-x * u n))) :=
    (poissonNewton_scalar x (u n)).mul_left _
  have hg0 (n : ι) (K : ℕ) : 0 ≤ g n K :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (hw K) (ht n K))
  have hG : Summable (Function.uncurry g) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry g)
      (fun p => hg0 p.1 p.2)).mpr
    refine ⟨fun n => (hg n).summable, ?_⟩
    change Summable (fun n => ∑' K, g n K)
    apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (hg0 n)) _ (ha.mul_left x)
    intro n
    rw [(hg n).tsum_eq]
    calc
      _ ≤ |a n| * (x * u n) := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (-x * u n)]) (abs_nonneg _)
      _ = _ := by ring
  have hf : Summable (Function.uncurry f) := by
    apply hG.of_norm_bounded
    rintro ⟨n, K⟩
    change ‖a n * (w K * (1 - (1 - u n)^K))‖ ≤ |a n| * (w K * (1 - (1 - u n)^K))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hw K) (ht n K))]
  have hrow (k : ℕ) : Summable (fun n => a n * (u n * (1 - u n)^k)) := by
    apply ha.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (hu n).1 (pow_nonneg (sub_nonneg.mpr (hu n).2) k))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hu n).1 (hp n k)) (abs_nonneg _)
  have hS (K : ℕ) : HasSum (fun n => a n * (1 - (1 - u n)^K))
      (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k)) := by
    have H : HasSum (fun n => ∑ k ∈ Finset.range K, a n * (u n * (1 - u n)^k))
        (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k)) :=
      hasSum_sum (fun k _ => (hrow k).hasSum)
    convert H using 1
    funext n
    rw [← Finset.mul_sum, poissonNewton_partial_kernel]
  refine ⟨hf, ?_⟩
  calc
    (∑' K : ℕ, w K * (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k))) =
        ∑' K : ℕ, ∑' n, f n K := by
      apply tsum_congr
      intro K
      rw [← (hS K).tsum_eq, ← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp only [f]
      ring
    _ = ∑' n, ∑' K, f n K := hf.tsum_comm
    _ = _ := tsum_congr (fun n => ((poissonNewton_scalar x (u n)).mul_left (a n)).tsum_eq)

theorem poissonNewton_moebius {x : ℝ} (hx : 0 ≤ x) :
    let u := fun n : ℕ => ((n : ℝ)^2)⁻¹
    let a := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
    (∑' K : ℕ, (Real.exp (-x) * x^K / (K.factorial : ℝ)) *
      (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k))) =
      ∑' n, a n * (1 - Real.exp (-x * u n)) := by
  let u := fun n : ℕ => ((n : ℝ)^2)⁻¹
  let a := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
  have hu (n : ℕ) : 0 ≤ u n ∧ u n ≤ 1 := by
    refine ⟨inv_nonneg.mpr (sq_nonneg _), ?_⟩
    cases n with
    | zero => norm_num [u]
    | succ k =>
      have h : (1 : ℝ) ≤ (k.succ : ℝ) := by exact_mod_cast Nat.succ_pos k
      change ((k.succ : ℝ)^2)⁻¹ ≤ 1
      rw [← one_div, div_le_iff₀ (by positivity : 0 < (k.succ : ℝ)^2), one_mul]
      nlinarith
  have huSum : Summable u := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  have ha : Summable (fun n => |a n| * u n) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (hu n).1) _ huSum
    intro n
    have h : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (hu n).1
  exact (poissonNewton_infinite a u hu ha hx).2

-- from e08/library/l03
noncomputable def pickZetaB (s : ℂ) : ℂ :=
  if s = 1 then 1 / 4 else (s - 1) * riemannZeta s / (4 * s ^ 2)

theorem pickZetaB_one : pickZetaB 1 = 1 / 4 := by
  simp [pickZetaB]

set_option maxRecDepth 8192 in
theorem pickZetaB_even_seeds :
    pickZetaB 2 = (Real.pi : ℂ)^2 / 96 ∧
    pickZetaB 4 = (Real.pi : ℂ)^4 / 1920 := by
  have hb2 : bernoulli 2 = 1 / 6 := by decide +kernel
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have hz2 := riemannZeta_two_mul_nat (k := 1) (by decide)
  have hz4 := riemannZeta_two_mul_nat (k := 2) (by decide)
  norm_num [hb2, hb4, Nat.factorial] at hz2 hz4
  constructor <;> norm_num [pickZetaB, hz2, hz4] <;> ring

theorem pickZetaB_zero_free_iff :
    P ↔ ∀ s : ℂ, 1 / 2 < s.re → pickZetaB s ≠ 0 := by
  constructor
  · intro hp s hs
    by_cases h1 : s = 1
    · subst s
      norm_num [pickZetaB]
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hz : riemannZeta s ≠ 0 := by
      by_cases ht : s.re < 1
      · exact P_iff_right_half_strip.mp hp s hs ht
      · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt ht)
    rw [pickZetaB, if_neg h1]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) hz)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hs0))
  · intro h
    apply P_iff_right_half_strip.mpr
    intro s hs ht hz
    have h1 : s ≠ 1 := by rintro rfl; norm_num at ht
    exact h s hs (by simp [pickZetaB, h1, hz])

theorem pickZetaB_bound_of_floor_integral {s J : ℂ} (hs : 1 / 2 < s.re)
    (hrep : s ≠ 1 → riemannZeta s = s / (s - 1) - s * J)
    (hJ : ‖J‖ ≤ 1 / s.re) : ‖pickZetaB s‖ < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hform : pickZetaB s = (1 - (s - 1) * J) / (4 * s) := by
    by_cases h1 : s = 1
    · subst s
      norm_num [pickZetaB]
    · rw [pickZetaB, if_neg h1, hrep h1]
      field_simp [hs0, sub_ne_zero.mpr h1] <;> ring
  have hd : ‖s - 1‖ ≤ ‖s‖ := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (norm_nonneg s) h.le 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at hsq
    nlinarith
  have hj : ‖J‖ < 2 :=
    hJ.trans_lt ((div_lt_iff₀ (show 0 < s.re by linarith)).2 (by linarith))
  have hn := norm_pos_iff.mpr hs0
  have hnum := norm_sub_le (1 : ℂ) ((s - 1) * J)
  rw [norm_one, norm_mul] at hnum
  rw [hform, norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num,
    div_lt_iff₀ (by positivity)]
  linarith only [hnum, mul_le_mul_of_nonneg_right hd (norm_nonneg J),
    mul_lt_mul_of_pos_left hj hn, Complex.re_le_norm s, hs]

-- from e08/library/l04
noncomputable def pickEvenFactor (s : ℂ) (j : ℕ) : ℂ :=
  (s - (↑(2 * (j : ℝ)) : ℂ)) / (s - 1 + (↑(2 * (j : ℝ)) : ℂ))

theorem pick_even_factor_decay {s : ℂ} (hs : 1 / 2 < s.re) {j : ℕ}
    (hj : 1 ≤ j) (hsize : ‖s - 1‖ ≤ (j : ℝ)) :
    ‖pickEvenFactor s j‖ ≤
      Real.exp (((2 * s.re - 1) / 6) *
        (Real.log (j : ℝ) - Real.log ((j : ℝ) + 1))) := by
  let x : ℝ := 2 * (j : ℝ)
  let d : ℂ := s - 1 + (x : ℂ)
  let r : ℝ := ‖pickEvenFactor s j‖
  let a : ℝ := (2 * s.re - 1) / 6
  have hJ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have hdre : 0 < d.re := by
    simp only [d, x, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hd := hdre.trans_le (Complex.re_le_norm d)
  have hid : (1 - r ^ 2) * ‖d‖ ^ 2 = (2 * s.re - 1) * (2 * x - 1) := by
    change (1 - ‖(s - (x : ℂ)) / d‖ ^ 2) * ‖d‖ ^ 2 = _
    rw [norm_div, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]
    simp only [d, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hgap : 0 ≤ 1 - r ^ 2 := by
    have hp : 0 < (2 * s.re - 1) * (2 * x - 1) :=
      mul_pos (by linarith) (by dsimp [x]; linarith)
    by_contra! hn
    linarith only [hid, hp, mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg ‖d‖)]
  have hden : ‖d‖ ≤ 3 * (j : ℝ) := calc
    ‖d‖ ≤ ‖s - 1‖ + ‖(x : ℂ)‖ := norm_add_le _ _
    _ ≤ 3 * (j : ℝ) := by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      dsimp only [x]
      linarith
  have hhi := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg d) hden 2) hgap
  have hlo : (2 * s.re - 1) * (3 * (j : ℝ)) ≤ (2 * s.re - 1) * (2 * x - 1) :=
    mul_le_mul_of_nonneg_left (by dsimp [x]; linarith) (by linarith)
  have hq : 2 * s.re - 1 ≤ (1 - r ^ 2) * (3 * (j : ℝ)) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 3 * (j : ℝ) by positivity)).mp
    nlinarith only [hid, hhi, hlo]
  have hr : r ≤ 1 - a / (j : ℝ) := by
    have h := (div_le_iff₀ hj0).2
      (show a ≤ (1 - r ^ 2) / 2 * (j : ℝ) by dsimp only [a]; linarith only [hq])
    nlinarith only [h, sq_nonneg (1 - r)]
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hj1 hj0)
  rw [Real.log_div hj1.ne' hj0.ne',
    show ((j : ℝ) + 1) / (j : ℝ) - 1 = 1 / (j : ℝ) by field_simp [hj0.ne'] <;> ring] at hl
  change r ≤ Real.exp (a * _)
  calc
    r ≤ 1 - a / (j : ℝ) := hr
    _ ≤ Real.exp (-(a / (j : ℝ))) := by
      linarith only [Real.add_one_le_exp (-(a / (j : ℝ)))]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        -(a / (j : ℝ)) = -(a * (1 / (j : ℝ))) := by simp only [div_eq_mul_inv, one_mul]
        _ ≤ -(a * (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ))) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hl ha.le)
        _ = _ := by ring

theorem pick_even_product_decay {s : ℂ} (hs : 1 / 2 < s.re) {J : ℕ}
    (hJ : 1 ≤ J) (hsize : ‖s - 1‖ ≤ (J : ℝ)) (n : ℕ) :
    (∏ k ∈ Finset.range n, ‖pickEvenFactor s (J + k)‖) ≤
      Real.exp (((2 * s.re - 1) / 6) *
        (Real.log (J : ℝ) - Real.log ((J : ℝ) + (n : ℝ)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hn : (J : ℝ) ≤ ((J + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right J n
    have hf := pick_even_factor_decay hs (j := J + n) (by omega) (hsize.trans hn)
    refine (mul_le_mul ih hf (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    push_cast
    congr 1 <;> ring_nf

theorem pick_even_product_eventually_small {s : ℂ} (hs : 1 / 2 < s.re) {J : ℕ}
    (hJ : 1 ≤ J) (hsize : ‖s - 1‖ ≤ (J : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (∏ k ∈ Finset.range n, ‖pickEvenFactor s (J + k)‖) < ε := by
  let a : ℝ := (2 * s.re - 1) / 6
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (Real.log (J : ℝ) - Real.log ε / a))
  refine ⟨N, fun n hn => (pick_even_product_decay hs hJ hsize n).trans_lt ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbig : Real.exp (Real.log (J : ℝ) - Real.log ε / a) < (J : ℝ) + (n : ℝ) := by
    linarith only [hN, hNn, Nat.cast_nonneg (α := ℝ) J]
  have hlog := Real.log_lt_log (Real.exp_pos _) hbig
  rw [Real.log_exp] at hlog
  change Real.exp (a * _) < ε
  calc
    _ < Real.exp (Real.log ε) := by
      apply Real.exp_lt_exp.mpr
      calc
        _ < a * (Real.log ε / a) := mul_lt_mul_of_pos_left (by linarith only [hlog]) ha
        _ = _ := by field_simp [ha.ne']
    _ = ε := Real.exp_log hε

-- from e08/library/l05
open Filter
open scoped Topology BigOperators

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

-- from e08/library/l06
open scoped ComplexConjugate BigOperators

noncomputable def heightSamplePoint (T : ℝ) (N j : ℕ) : ℂ :=
  ⟨2, T + (j : ℝ) / (N : ℝ)⟩

theorem height_sample_factor_bound {s p : ℂ} (hp : p.re = 2)
    (hl : 3 / 4 ≤ s.re) (hu : s.re ≤ 7 / 8) (hd : |s.im - p.im| ≤ 1) :
    ‖(s - p) / (s + conj p - 1)‖ ^ 2 ≤ 41 / 65 := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  have hn := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 13 / 4 - s.re by linarith)
  have hb := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ s.re + 11 / 4 by linarith)
  have hv := mul_nonneg (show 0 ≤ 1 + (s.im - p.im) by linarith)
    (sub_nonneg.mpr hd₂)
  rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, hp, sub_zero, ← sub_eq_add_neg]
  apply (div_le_iff₀ (by nlinarith only [hb, sq_nonneg (s.im - p.im)])).2
  nlinarith only [hn, hb, hv]

theorem height_sample_product_bound (T : ℝ) (N : ℕ) {s : ℂ}
    (hl : 3 / 4 ≤ s.re) (hu : s.re ≤ 7 / 8)
    (hb : T ≤ s.im) (ht : s.im ≤ T + 1) :
    (∏ j ∈ Finset.range N, ‖(s - heightSamplePoint T N j) /
      (s + conj (heightSamplePoint T N j) - 1)‖ ^ 2) ≤ (41 / 65 : ℝ) ^ N := by
  have h (j : ℕ) (hj : j < N) :
      ‖(s - heightSamplePoint T N j) /
        (s + conj (heightSamplePoint T N j) - 1)‖ ^ 2 ≤ 41 / 65 := by
    have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
    have hq : (j : ℝ) / (N : ℝ) < 1 :=
      (div_lt_one hN).2 (by exact_mod_cast hj)
    have hq₀ : 0 ≤ (j : ℝ) / (N : ℝ) := by positivity
    apply height_sample_factor_bound rfl hl hu
    change |s.im - (T + (j : ℝ) / (N : ℝ))| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have aux (k : ℕ) (hk : k ≤ N) :
      (∏ j ∈ Finset.range k, ‖(s - heightSamplePoint T N j) /
        (s + conj (heightSamplePoint T N j) - 1)‖ ^ 2) ≤ (41 / 65 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul (ih (by omega)) (h k (by omega))
        (sq_nonneg _) (pow_nonneg (by norm_num) _)
  exact aux N le_rfl

-- from e08/library/l07
open MeasureTheory Set Filter
open scoped Topology

noncomputable def heightFloorIntegral (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), Complex.ofReal (Int.fract x) * (x : ℂ) ^ (-s - 1)

theorem height_floor_majorant {s : ℂ} {x : ℝ} (hx : 1 < x) :
    ‖Complex.ofReal (Int.fract x) * (x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-s.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (Int.fract_lt_one x).le

theorem height_floor_integral_le {s : ℂ} (hs : 0 < s.re) :
    ‖heightFloorIntegral s‖ ≤ 1 / s.re := by
  have he : -s.re - 1 < -1 := by linarith
  calc
    ‖heightFloorIntegral s‖ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-s.re - 1) := by
      unfold heightFloorIntegral
      apply norm_integral_le_of_norm_le
        (integrableOn_Ioi_rpow_of_lt he (by norm_num : (0 : ℝ) < 1))
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with x hx
      exact height_floor_majorant (s := s) hx
    _ = _ := by rw [integral_Ioi_rpow_of_lt he zero_lt_one] <;> simp

theorem height_norm_sub_one_lt {s : ℂ} (hs : 1 / 2 < s.re) : ‖s - 1‖ < ‖s‖ := by
  by_contra! h
  have H := pow_le_pow_left₀ (norm_nonneg s) h 2
  rw [Complex.sq_norm, Complex.sq_norm] at H
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero] at H
  nlinarith

theorem height_integral_model_lt_four {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖1 / s - (s - 1) / s * heightFloorIntegral s‖ < 4 := by
  have hr : 0 < s.re := by linarith
  have hn : 0 < ‖s‖ := hr.trans_le (Complex.re_le_norm s)
  have hi : 1 / ‖s‖ ≤ 1 / s.re := by
    simpa only [one_div] using (inv_le_inv₀ hn hr).mpr (Complex.re_le_norm s)
  have hratio := ((div_lt_one hn).2 (height_norm_sub_one_lt hs)).le
  calc
    _ ≤ ‖1 / s‖ + ‖(s - 1) / s * heightFloorIntegral s‖ := norm_sub_le _ _
    _ = 1 / ‖s‖ + (‖s - 1‖ / ‖s‖) * ‖heightFloorIntegral s‖ := by
      rw [norm_mul, norm_div, norm_div, norm_one]
    _ ≤ 1 / s.re + 1 / s.re := add_le_add hi
      ((mul_le_of_le_one_left (norm_nonneg _) hratio).trans (height_floor_integral_le hr))
    _ < 4 := by
      have hh := (div_lt_iff₀ hr).2 (show (1 : ℝ) < 2 * s.re by linarith)
      linarith

theorem height_zeta_lower_of_reconstruction {s A : ℂ} {T ε L : ℝ}
    (hT : 0 < T) (ht : T ≤ s.im) (hs : 1 / 2 < s.re)
    (herr : ‖(s - 1) * riemannZeta s / s ^ 2 - A‖ ≤ ε)
    (hA : ε + L / T < ‖A‖) : L < ‖riemannZeta s‖ := by
  let F := (s - 1) * riemannZeta s / s ^ 2
  change ‖F - A‖ ≤ ε at herr
  have htri := norm_sub_le F (F - A)
  rw [show F - (F - A) = A by ring] at htri
  have hF : L / T < ‖F‖ := by linarith
  have hTn : T ≤ ‖s‖ := ht.trans ((le_abs_self _).trans (Complex.abs_im_le_norm s))
  have hn := hT.trans_le hTn
  have hscale : T * ‖F‖ ≤ ‖riemannZeta s‖ := by
    dsimp only [F]
    rw [norm_div, norm_mul, norm_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hn 2)]
    calc
      _ ≤ ‖s‖ * (‖s‖ * ‖riemannZeta s‖) :=
        mul_le_mul hTn (mul_le_mul_of_nonneg_right (height_norm_sub_one_lt hs).le (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  exact ((div_lt_iff₀ hT).mp hF).trans_le ((mul_comm ‖F‖ T).le.trans hscale)

-- from e08/library/l08
open scoped ComplexConjugate

noncomputable def hurwitzPacketNode (s : ℂ) : ℂ := -Complex.I * (s - 1 / 2)

noncomputable def hurwitzPacketDisc (s t : ℂ) : ℂ :=
  2 * (hurwitzPacketNode s ^ 2 + hurwitzPacketNode t ^ 2) -
    (hurwitzPacketNode s + hurwitzPacketNode t) ^ 2

theorem hurwitzPacketDisc_re (s t : ℂ) :
    (hurwitzPacketDisc s t).re = (s.im - t.im)^2 - (s.re - t.re)^2 := by
  have h : hurwitzPacketDisc s t = -(s - t)^2 := calc
    _ = Complex.I ^ 2 * (s - t)^2 := by unfold hurwitzPacketDisc hurwitzPacketNode; ring
    _ = _ := by rw [Complex.I_sq]; ring
  rw [h]
  simp only [pow_two, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im] <;> ring

theorem hurwitzPacketDisc_pos_iff {s t : ℂ}
    (hs : 1 - conj s = s ∨ 1 - conj s = t)
    (ht : 1 - conj t = t ∨ 1 - conj t = s) :
    0 < (hurwitzPacketDisc s t).re ↔ s.re = 1 / 2 ∧ t.re = 1 / 2 ∧ s ≠ t := by
  rw [hurwitzPacketDisc_re]
  have fixed (v : ℂ) (h : 1 - conj v = v) : v.re = 1 / 2 := by
    have e := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at e
    linarith
  have height (v w : ℂ) (h : 1 - conj v = w) : v.im = w.im := by
    simpa only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
      using congrArg Complex.im h
  constructor
  · intro h
    have hi : s.im ≠ t.im := by
      intro e
      rw [e, sub_self] at h
      nlinarith only [h, sq_nonneg (s.re - t.re)]
    exact ⟨fixed s (hs.resolve_right (fun e => hi (height s t e))),
      fixed t (ht.resolve_right (fun e => hi (height t s e).symm)),
      fun e => hi (congrArg Complex.im e)⟩
  · rintro ⟨h₁, h₂, hne⟩
    have hi : s.im ≠ t.im := fun e => hne (Complex.ext (h₁.trans h₂.symm) e)
    have hdiff : s.im - t.im ≠ 0 := sub_ne_zero.mpr hi
    simpa [h₁, h₂] using (sq_pos_of_ne_zero hdiff)

theorem notP_iff_hurwitz_negative_packet :
    ¬ P ↔ ∃ s t : ℂ, 0 < s.re ∧ s.re < 1 ∧ 0 < t.re ∧ t.re < 1 ∧
      riemannZeta s = 0 ∧ riemannZeta t = 0 ∧ t = 1 - conj s ∧
      (hurwitzPacketDisc s t).re < 0 := by
  have nontriv {v : ℂ} (h : 0 < v.re) : ¬ ∃ n : ℕ, v = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at h <;>
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have not_one {v : ℂ} (h : v.re < 1) : v ≠ 1 := by
    rintro rfl
    simpa using h
  constructor
  · intro hn
    obtain ⟨s, hl, hu, hz⟩ := counterexample_in_right_strip.mp hn
    have hsl : 0 < s.re := by linarith
    let t := 1 - conj s
    have hr : t.re = 1 - s.re := by simp [t, Complex.sub_re]
    have hi : t.im = s.im := by simp [t, Complex.sub_im]
    have href := reflect_nontrivial_zero hz (nontriv hsl) (not_one hu)
    have hconj : riemannZeta (conj (1 - s)) = 0 := by
      rw [riemannZeta_conj, href, map_zero]
    have ht : riemannZeta t = 0 := by simpa only [t, map_sub, map_one] using hconj
    refine ⟨s, t, hsl, hu, by linarith only [hr, hu], by linarith only [hr, hsl],
      hz, ht, rfl, ?_⟩
    rw [hurwitzPacketDisc_re, hi, hr, sub_self]
    have hp : 0 < s.re - (1 - s.re) := by linarith
    nlinarith only [sq_pos_of_pos hp]
  · rintro ⟨s, t, hsl, hsu, htl, htu, hz, hw, _, hd⟩ hP
    rw [hurwitzPacketDisc_re, hP s hz (nontriv hsl) (not_one hsu),
      hP t hw (nontriv htl) (not_one htu)] at hd
    nlinarith only [hd, sq_nonneg (s.im - t.im)]

open Filter Set
open scoped Topology BigOperators

noncomputable def dyadicSamplingStep : ℂ :=
  ((2 * Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I

noncomputable def dyadicSamplePhase (v : ℝ) : ℂ :=
  Complex.exp (((-(2 * (Real.pi * v)) : ℝ) : ℂ) * Complex.I)

noncomputable def dyadicSampleQ (s : ℂ) : ℂ :=
  Complex.exp ((Real.log 2 : ℂ) * (-s))

noncomputable def dyadicSampleG (s : ℂ) (K n : ℕ) : ℂ :=
  (-1 : ℂ)^(n-1) * (n : ℂ)^(-s) *
    ∑ k ∈ Finset.range K, dyadicSamplePhase (Real.log (n : ℝ) / Real.log 2)^k

theorem dyadic_sample_phase_norm (v : ℝ) : ‖dyadicSamplePhase v‖ = 1 := by
  simp [dyadicSamplePhase, Complex.norm_exp, Complex.mul_re]

theorem dyadic_sample_phase_period (j : ℕ) (v : ℝ) :
    dyadicSamplePhase ((j : ℝ) + v) = dyadicSamplePhase v := by
  have hp : dyadicSamplePhase (j : ℝ) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-(j : ℤ), ?_⟩
    push_cast
    ring
  have ha : dyadicSamplePhase ((j : ℝ) + v) =
      dyadicSamplePhase (j : ℝ) * dyadicSamplePhase v := by
    unfold dyadicSamplePhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ha, hp, one_mul]

theorem dyadic_sample_geom_bound (q : ℂ) (hq : ‖q‖ = 1) (K : ℕ) :
    ‖1 - q‖ * ‖∑ k ∈ Finset.range K, q ^ k‖ ≤ 2 := by
  calc
    _ = ‖(∑ k ∈ Finset.range K, q ^ k) * (q - 1)‖ := by
      rw [norm_mul, norm_sub_rev (1 : ℂ) q, mul_comm]
    _ = ‖q ^ K - 1‖ := by rw [geom_sum_mul]
    _ ≤ ‖q ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow, hq] <;> norm_num

theorem dyadic_sample_chord_sq (t : ℝ) :
    ‖1 - Complex.exp (((-(2 * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin t) ^ 2 := by
  calc
    _ = (1 - Real.cos (2*t))^2 + (Real.sin (2*t))^2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im] <;> ring
    _ = 2 - 2 * Real.cos (2*t) := by
      nlinarith only [Real.sin_sq_add_cos_sq (2*t)]
    _ = _ := by
      rw [Real.cos_two_mul]
      nlinarith only [Real.sin_sq_add_cos_sq t]

theorem dyadic_sample_chord_lower (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    4 * min u (1-u) ≤ ‖1 - dyadicSamplePhase u‖ := by
  have low (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
      2*v ≤ Real.sin (Real.pi*v) := by
    have h₀ : 0 ≤ Real.pi*v := mul_nonneg Real.pi_pos.le hv
    have h₁ : Real.pi*v ≤ Real.pi/2 := by
      linarith only [mul_le_mul_of_nonneg_left hv' Real.pi_pos.le]
    have h : 2 / Real.pi * (Real.pi*v) ≤ Real.sin (Real.pi*v) := Real.mul_le_sin h₀ h₁
    rwa [show 2 / Real.pi * (Real.pi*v) = 2*v by field_simp [Real.pi_ne_zero]] at h
  have hs : 4 * min u (1-u) ≤ 2 * Real.sin (Real.pi*u) := by
    rcases le_total u (1-u) with hl | hr
    · rw [min_eq_left hl]
      linarith only [low u hu (by linarith only [hl])]
    · rw [min_eq_right hr]
      have h := low (1-u) (by linarith only [hu']) (by linarith only [hr])
      rw [show Real.pi * (1-u) = Real.pi - Real.pi*u by ring, Real.sin_pi_sub] at h
      linarith only [h]
  apply hs.trans
  by_contra! h
  have hsq := mul_self_lt_mul_self (norm_nonneg _) h
  change ‖1 - Complex.exp (((-(2 * (Real.pi*u)) : ℝ) : ℂ) * Complex.I)‖ *
    ‖1 - Complex.exp (((-(2 * (Real.pi*u)) : ℝ) : ℂ) * Complex.I)‖ < _ at hsq
  nlinarith only [hsq, dyadic_sample_chord_sq (Real.pi*u)]

theorem dyadic_sample_log_separation {A x : ℝ}
    (hA : 0 < A) (hx : A ≤ x) (hx' : x ≤ 2*A) :
    min (x-A) (2*A-x) / (2*A) ≤
      min (Real.log x - Real.log A) (Real.log (2*A) - Real.log x) := by
  have hx₀ := hA.trans_le hx
  have h₂ : 0 < 2*A := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hA hx₀)
  have hr := Real.log_le_sub_one_of_pos (div_pos hx₀ h₂)
  rw [Real.log_div hA.ne' hx₀.ne'] at hl
  rw [Real.log_div hx₀.ne' h₂.ne'] at hr
  apply le_min
  · calc
      _ ≤ (x-A)/(2*A) := div_le_div_of_nonneg_right (min_le_left _ _) h₂.le
      _ ≤ (x-A)/x := div_le_div_of_nonneg_left (sub_nonneg.mpr hx) hx₀ hx'
      _ ≤ _ := by rw [sub_div, div_self hx₀.ne']; linarith only [hl]
  · calc
      _ ≤ (2*A-x)/(2*A) := div_le_div_of_nonneg_right (min_le_right _ _) h₂.le
      _ ≤ _ := by rw [sub_div, div_self h₂.ne']; linarith only [hr]

theorem dyadic_sample_endpoint_bound (j K : ℕ) {x : ℝ}
    (hl : (2 : ℝ)^j ≤ x) (hr : x ≤ 2 * (2 : ℝ)^j) :
    min (x - 2^j) (2 * 2^j - x) *
      ‖∑ k ∈ Finset.range K, dyadicSamplePhase (Real.log x / Real.log 2) ^ k‖ ≤
      (2 : ℝ)^j * Real.log 2 := by
  let A : ℝ := 2^j
  let L : ℝ := Real.log 2
  let D := min (x-A) (2*A-x)
  let u := (Real.log x - Real.log A) / L
  let q := dyadicSamplePhase (Real.log x / L)
  change D * ‖∑ k ∈ Finset.range K, q^k‖ ≤ A*L
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hx : 0 < x := hA.trans_le hl
  have hlog : Real.log (2*A) = L + Real.log A := Real.log_mul (by norm_num) hA.ne'
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Real.log_le_log hA hl)) hL.le
  have hright : 1 - u = (Real.log (2*A) - Real.log x) / L := by
    rw [hlog]
    dsimp only [u]
    field_simp [hL.ne'] <;> ring
  have hu' : u ≤ 1 := by
    have h := div_nonneg (sub_nonneg.mpr (Real.log_le_log hx hr)) hL.le
    rw [← hright] at h
    linarith only [h]
  have hsep := dyadic_sample_log_separation hA hl hr
  have hscaled : D / (2*A) / L ≤ min u (1-u) := by
    apply le_min
    · exact div_le_div_of_nonneg_right (hsep.trans (min_le_left _ _)) hL.le
    · rw [hright]
      exact div_le_div_of_nonneg_right (hsep.trans (min_le_right _ _)) hL.le
  have hpow : Real.log A = (j : ℝ) * L := by simp [A, L, Real.log_pow]
  have heq : q = dyadicSamplePhase u := by
    have hv : Real.log x / L = (j : ℝ) + u := by
      dsimp only [u]
      rw [hpow]
      field_simp [hL.ne'] <;> ring
    exact (congrArg dyadicSamplePhase hv).trans (dyadic_sample_phase_period j u)
  have hch : 4 * (D / (2*A) / L) ≤ ‖1-q‖ := by
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hscaled (by norm_num)).trans
      (dyadic_sample_chord_lower u hu hu')
  have hcross : 2*D ≤ A*L*‖1-q‖ := calc
    _ = A*L * (4 * (D / (2*A) / L)) := by field_simp [hA.ne', hL.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hch (mul_nonneg hA.le hL.le)
  have hg := dyadic_sample_geom_bound q (dyadic_sample_phase_norm _) K
  nlinarith only [mul_le_mul_of_nonneg_right hcross (norm_nonneg (∑ k ∈ Finset.range K, q^k)),
    mul_le_mul_of_nonneg_left hg (mul_nonneg hA.le hL.le)]

theorem dyadic_two_endpoint_sum (m : ℕ) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i < m, min ((i : ℝ)+1) (((m-1-i : ℕ) : ℝ)+1) * ‖f i‖ ≤ B) :
    ‖∑ i ∈ Finset.range m, f i‖ ≤
      (2 * B) * ∑ i ∈ Finset.range m, 1 / ((i : ℝ)+1) := by
  let u (i : ℕ) := 1 / ((i : ℝ)+1)
  have point (i : ℕ) (hi : i < m) : ‖f i‖ ≤ B * (u i + u (m-1-i)) := by
    let a := (i : ℝ)+1
    let b := ((m-1-i : ℕ) : ℝ)+1
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have h : min a b * ‖f i‖ ≤ B := hf i hi
    change ‖f i‖ ≤ B * (1/a + 1/b)
    rw [mul_add]
    simp only [one_div, ← div_eq_mul_inv]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, mul_comm] at h
      linarith only [(le_div_iff₀ ha).2 h, div_nonneg hB hb.le]
    · rw [min_eq_right hba, mul_comm] at h
      linarith only [(le_div_iff₀ hb).2 h, div_nonneg hB ha.le]
  have rev : (∑ i ∈ Finset.range m, u (m-1-i)) = ∑ i ∈ Finset.range m, u i :=
    Finset.sum_range_reflect u m
  calc
    _ ≤ ∑ i ∈ Finset.range m, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range m, B * (u i + u (m-1-i)) :=
      Finset.sum_le_sum (fun i hi => point i (Finset.mem_range.mp hi))
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, rev]; dsimp [u]; ring

theorem dyadic_shell_harmonic (n : ℕ) :
    ∑ d ∈ Finset.range (n+1), 1 / ((d : ℝ)+1) ≤ 1 + Real.log ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h₁ : 0 < (n : ℝ)+1 := by positivity
    have h₂ : 0 < (n : ℝ)+1+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [Real.log_div h₁.ne' h₂.ne',
      show ((n : ℝ)+1)/((n : ℝ)+1+1)-1 = -(1/((n : ℝ)+1+1)) by
        field_simp [h₂.ne'] <;> ring] at h
    linarith only [ih, h]

theorem dyadic_sample_shell_sum (g : ℕ → ℂ) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ n : ℕ, 2^j < n → n < 2*2^j →
      min ((n : ℝ) - (2 : ℝ)^j) (2*(2 : ℝ)^j - (n : ℝ)) * ‖g n‖ ≤ B) :
    ‖∑ i ∈ Finset.range (2^j-1), g (2^j+i+1)‖ ≤
      2 * B * (1 + (j : ℝ) * Real.log 2) := by
  let A : ℕ := 2^j
  let m := A-1
  have hA : 0 < A := pow_pos (by decide : 0 < (2 : ℕ)) j
  have hm : m+1 = A := by dsimp [m]; omega
  have hc : (A : ℝ) = (2 : ℝ)^j := by simp [A]
  have hmc : (m : ℝ)+1 = (2 : ℝ)^j := by rw [← hc]; exact_mod_cast hm
  have hpt (i : ℕ) (hi : i < m) :
      min ((i : ℝ)+1) (((m-1-i : ℕ) : ℝ)+1) * ‖g (A+i+1)‖ ≤ B := by
    have h₁ : A < A+i+1 := by omega
    have h₂ : A+i+1 < 2*A := by omega
    have h := hg (A+i+1) h₁ h₂
    have he : (m-1-i+1) + (A+i+1) = 2*A := by omega
    have he' := congrArg (fun t : ℕ => (t : ℝ)) he
    push_cast at he' h
    rw [← hc] at h
    have hl : (A : ℝ)+i+1-A = (i : ℝ)+1 := by ring
    have hr : 2*(A : ℝ)-((A : ℝ)+i+1) = ((m-1-i : ℕ) : ℝ)+1 := by
      linarith only [he']
    simpa only [hl, hr] using h
  have H := dyadic_two_endpoint_sum m (fun i => g (A+i+1)) hB hpt
  have hh := dyadic_shell_harmonic m
  rw [Finset.sum_range_succ, hmc, Real.log_pow] at hh
  exact H.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hh, show 0 ≤ 1 / ((2 : ℝ)^j) by positivity]) (by positivity))

theorem dyadic_sample_block_split (g : ℕ → ℂ) (j : ℕ) :
    (∑ n ∈ Finset.range (2^(j+1)), g (n+1)) =
      (∑ n ∈ Finset.range (2^j), g (n+1)) +
        (∑ i ∈ Finset.range (2^j-1), g (2^j+i+1)) + g (2^(j+1)) := by
  let A : ℕ := 2^j
  have hp : 0 < A := pow_pos (by decide : 0 < (2 : ℕ)) j
  have he : (2 : ℕ)^(j+1) = A+(A-1)+1 := by
    rw [pow_succ]
    change A*2 = _
    omega
  rw [he, Finset.sum_range_succ, Finset.sum_range_add]

theorem dyadic_sample_remove_resonances (g : ℕ → ℂ) {C r : ℝ} (hC : 0 ≤ C)
    (hr : 1 < r)
    (hg : ∀ j n : ℕ, 2^j < n → n < 2*2^j →
      min ((n : ℝ) - (2 : ℝ)^j) (2*(2 : ℝ)^j - (n : ℝ)) * ‖g n‖ ≤ C*r^j)
    (J : ℕ) :
    ‖(∑ n ∈ Finset.range (2^J), g (n+1)) -
      ∑ j ∈ Finset.range (J+1), g (2^j)‖ ≤
      2*C*(1+(J : ℝ)*Real.log 2) * r^J / (r-1) := by
  let T (j : ℕ) := ∑ n ∈ Finset.range (2^j), g (n+1)
  let R (j : ℕ) := ∑ i ∈ Finset.range (j+1), g (2^i)
  let Q (j : ℕ) := ∑ i ∈ Finset.range (2^j-1), g (2^j+i+1)
  let b (j : ℕ) := 2 * (C*r^j) * (1+(j : ℝ)*Real.log 2)
  have hr₀ : 0 ≤ r := by linarith
  have hq (j : ℕ) : ‖Q j‖ ≤ b j :=
    dyadic_sample_shell_sum g j (mul_nonneg hC (pow_nonneg hr₀ j)) (hg j)
  have hsum (j : ℕ) : ‖T j - R j‖ ≤ ∑ i ∈ Finset.range j, b i := by
    induction j with
    | zero => simp [T, R]
    | succ j ih =>
      have ht : T (j+1) = T j + Q j + g (2^(j+1)) := dyadic_sample_block_split g j
      have hR : R (j+1) = R j + g (2^(j+1)) := Finset.sum_range_succ _ _
      rw [ht, hR, Finset.sum_range_succ,
        show T j + Q j + g (2^(j+1)) - (R j + g (2^(j+1))) =
          (T j - R j) + Q j by abel]
      exact (norm_add_le _ _).trans (add_le_add ih (hq j))
  let D := 2*C*(1+(J : ℝ)*Real.log 2)
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ ∑ j ∈ Finset.range J, b j := hsum J
    _ ≤ ∑ j ∈ Finset.range J, D*r^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
      calc
        b j ≤ 2*(C*r^j)*(1+(J : ℝ)*Real.log 2) :=
          mul_le_mul_of_nonneg_left
            (by linarith only [mul_le_mul_of_nonneg_right hj' hL]) (by positivity)
        _ = _ := by dsimp [D]; ring
    _ = D * ∑ j ∈ Finset.range J, r^j := (Finset.mul_sum ..).symm
    _ ≤ D * r^J / (r-1) := by
      apply (le_div_iff₀ (sub_pos.mpr hr)).2
      rw [mul_assoc, geom_sum_mul]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hD

noncomputable def dyadicEtaPair (n : ℕ) (z : ℂ) : ℂ :=
  ((2*n+1 : ℕ) : ℂ)^(-z) - (((2*n+1 : ℕ) : ℂ)+1)^(-z)

noncomputable def dyadicEta (z : ℂ) : ℂ := ∑' n, dyadicEtaPair n z

noncomputable def dyadicEtaFactor (z : ℂ) : ℂ :=
  1 - 2 * Complex.exp ((Real.log 2 : ℂ) * (-z))

theorem dyadic_eta_pair_entire (n : ℕ) : Differentiable ℂ (dyadicEtaPair n) := by
  have h₁ : ((2*n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
  have h₂ : ((2*n+1 : ℕ) : ℂ)+1 ≠ 0 := by
    exact_mod_cast (show (2*n+1)+1 ≠ 0 by omega)
  unfold dyadicEtaPair
  simp only [Complex.cpow_def_of_ne_zero h₁, Complex.cpow_def_of_ne_zero h₂]
  fun_prop

theorem dyadic_eta_pair_bound (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖dyadicEtaPair n z‖ ≤ ‖z‖ * ((n : ℝ)+1)^(-z.re-1) := by
  have hx : (n : ℝ)+1 ≤ ((2*n+1 : ℕ) : ℝ) := by push_cast; linarith
  simpa only [dyadicEtaPair, Complex.ofReal_natCast] using
    dyadic_cpow_step z (by linarith) (show 0 < (n : ℝ)+1 by positivity) hx

theorem dyadic_eta_weights {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^p) := by
  have h : Summable (fun n : ℕ => (n : ℝ)^p) := Real.summable_nat_rpow.mpr hp
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem dyadic_eta_summable {z : ℂ} (hz : 0 < z.re) : Summable (fun n => dyadicEtaPair n z) :=
  ((dyadic_eta_weights (show -z.re-1 < -1 by linarith)).mul_left ‖z‖).of_norm_bounded
    (fun n => dyadic_eta_pair_bound n hz)

theorem dyadic_eta_diff : DifferentiableOn ℂ dyadicEta {z : ℂ | 0 < z.re} := by
  intro s hs
  change 0 < s.re at hs
  let a := s.re / 2
  let R := ‖s‖ + 1
  let U := {z : ℂ | a < z.re} ∩ Metric.ball 0 R
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsu : s ∈ U := by
    refine ⟨show a < s.re by dsimp [a]; linarith, ?_⟩
    simp [Metric.mem_ball, R]
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖dyadicEtaPair n z‖ ≤ R * ((n : ℝ)+1)^(-a-1) := by
    have hz₁ : a < z.re := hz.1
    have hz₂ : ‖z‖ ≤ R := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hz.2).le
    refine (dyadic_eta_pair_bound n (ha.trans hz₁)).trans (mul_le_mul hz₂ ?_ ?_ hR)
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith)
    · positivity
  have hd : DifferentiableOn ℂ dyadicEta U :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((dyadic_eta_weights (show -a-1 < -1 by linarith)).mul_left R)
      (fun n => (dyadic_eta_pair_entire n).differentiableOn) ho hb
  exact ((hd s hsu).differentiableAt (ho.mem_nhds hsu)).differentiableWithinAt

theorem dyadic_eta_even_term (n : ℕ) (z : ℂ) :
    (((2*n+1 : ℕ) : ℂ)+1)^(-z) =
      Complex.exp ((Real.log 2 : ℂ) * (-z)) * ((n : ℂ)+1)^(-z) := by
  let x : ℝ := (n : ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have h₂ : 0 < 2*x := by positivity
  have hn : ((2*n+1 : ℕ) : ℂ)+1 = ((2*x : ℝ) : ℂ) := by dsimp [x]; push_cast; ring
  have he : (n : ℂ)+1 = (x : ℂ) := by simp [x]
  rw [hn, he, Complex.cpow_def_of_ne_zero (by exact_mod_cast h₂.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log h₂.le, ← Complex.ofReal_log hx.le,
    Real.log_mul (by norm_num) hx.ne', Complex.ofReal_add, add_mul, Complex.exp_add]

theorem dyadic_eta_factor_absolute {z : ℂ} (hz : 1 < z.re) :
    dyadicEta z = dyadicEtaFactor z * riemannZeta z := by
  let f (n : ℕ) := ((n : ℂ)+1)^(-z)
  let q := Complex.exp ((Real.log 2 : ℂ) * (-z))
  have hf : Summable f := by
    apply (dyadic_eta_weights (show -z.re < -1 by linarith)).of_norm_bounded
    intro n
    have h := Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < (n : ℝ)+1 by positivity) (-z)
    exact le_of_eq (by simpa [f] using h)
  have ht : (∑' n, f n) = riemannZeta z := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    apply tsum_congr
    intro n
    have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    simp [f, Complex.cpow_def_of_ne_zero hn, Complex.exp_neg, one_div]
  have hid (N : ℕ) : ∑ n ∈ Finset.range N, dyadicEtaPair n z =
      (∑ n ∈ Finset.range (2*N), f n) - (2*q) * ∑ n ∈ Finset.range N, f n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have ho : dyadicEtaPair N z = f (2*N) - q * f N := by
        rw [dyadicEtaPair, dyadic_eta_even_term]
        simp only [f, q, Nat.cast_add, Nat.cast_one]
      have he : f (2*N+1) = q * f N := dyadic_eta_even_term N z
      rw [show 2*N.succ = 2*N+1+1 by omega]
      simp only [Finset.sum_range_succ, ih, ho, he]
      ring
  have hl : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (riemannZeta z)) := by
    rw [← ht]
    exact hf.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hp : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, dyadicEtaPair n z) atTop
      (𝓝 (riemannZeta z - (2*q) * riemannZeta z)) := by
    simp only [hid]
    exact (hl.comp h2).sub ((tendsto_const_nhds (x := 2*q)).mul hl)
  have H := tendsto_nhds_unique
    (dyadic_eta_summable (show 0 < z.re by linarith)).hasSum.tendsto_sum_nat hp
  change dyadicEta z = riemannZeta z - (2*q) * riemannZeta z at H
  rw [H]
  dsimp only [dyadicEtaFactor, q]
  ring

theorem dyadic_eta_factor_strip {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) :
    dyadicEta s = dyadicEtaFactor s * riemannZeta s := by
  let F (z : ℂ) := dyadicEtaFactor z * riemannZeta z
  have extend {U : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
      (hr : U ⊆ {z : ℂ | 0 < z.re}) (h1 : (1 : ℂ) ∉ U)
      {c : ℂ} (hcu : c ∈ U) (hg : dyadicEta =ᶠ[𝓝 c] F) : EqOn dyadicEta F U := by
    have hF : DifferentiableOn ℂ F U := by
      intro z hz
      have hne : z ≠ 1 := fun e => h1 (e ▸ hz)
      have hd : DifferentiableAt ℂ dyadicEtaFactor z := by unfold dyadicEtaFactor; fun_prop
      exact (hd.mul (differentiableAt_riemannZeta hne)).differentiableWithinAt
    exact ((dyadic_eta_diff.mono hr).analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      (hF.analyticOnNhd ho) hc.isPreconnected hcu hg
  have hR : Convex ℝ {z : ℂ | 0 < z.re} := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have hI : Convex ℝ {z : ℂ | 0 < z.im} := by
    apply convex_halfSpace_gt (f := Complex.im)
    constructor <;> intros <;> simp
  have hL : Convex ℝ {z : ℂ | z.re < 1} := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have HU : EqOn dyadicEta F U := by
    refine extend ho (hR.inter hI) inter_subset_left (by simp [U])
      (c := (⟨2,1⟩ : ℂ)) ?_ ?_
    · exact ⟨by norm_num, by norm_num⟩
    · have h : {w : ℂ | 1 < w.re} ∈ 𝓝 (⟨2,1⟩ : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [h] with w hw
      exact dyadic_eta_factor_absolute hw
  let V := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}
  have hv : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have HV : EqOn dyadicEta F V := by
    refine extend hv (hR.inter hL) inter_subset_left (by simp [V])
      (c := (⟨1/2,1⟩ : ℂ)) ?_ ?_
    · exact ⟨by norm_num, by norm_num⟩
    · have h : (⟨1/2,1⟩ : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
      filter_upwards [ho.mem_nhds h] with w hw
      exact HU hw
  exact HV (show s ∈ V from ⟨hs, ht⟩)

theorem dyadic_eta_real_step {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    σ * (x+1)^(-σ-1) ≤ x^(-σ) - (x+1)^(-σ) := by
  let y := x+1
  have hy : 0 < y := by dsimp [y]; positivity
  have hlog : 1/y ≤ Real.log y - Real.log x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne',
      show x/y-1 = -(1/y) by field_simp [hy.ne']; dsimp [y]; ring] at h
    linarith only [h]
  have he : σ * (1/y) + 1 ≤ Real.exp (σ * (Real.log y - Real.log x)) := by
    linarith only [mul_le_mul_of_nonneg_left hlog hσ.le,
      Real.add_one_le_exp (σ * (Real.log y - Real.log x))]
  have hp : y^(-σ) * Real.exp (σ * (Real.log y - Real.log x)) = x^(-σ) := by
    rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hy.le (-σ))
  rw [hp] at h
  change σ * y^(-σ-1) ≤ x^(-σ) - y^(-σ)
  rw [show -σ-1 = -σ+(-1) by ring, Real.rpow_add hy, Real.rpow_neg_one]
  simp only [one_div] at h
  linarith only [h]

theorem dyadic_zeta_paired_truncation {z : ℂ} (hz : 0 < z.re) (ht : z.re < 1)
    {N : ℕ} (hN : 0 < N) :
    ‖dyadicEtaFactor z * riemannZeta z - ∑ n ∈ Finset.range N, dyadicEtaPair n z‖ ≤
      (‖z‖ / z.re) * (N : ℝ)^(-z.re) := by
  let C := ‖z‖ / z.re
  let W (k : ℕ) := ((k+N : ℕ) : ℝ)^(-z.re)
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hz.le
  have hc : C * z.re = ‖z‖ := div_mul_cancel₀ _ hz.ne'
  have hb (k : ℕ) : ‖dyadicEtaPair (k+N) z‖ ≤ C * (W k - W (k+1)) := by
    have hx : 0 < ((k+N : ℕ) : ℝ) := by exact_mod_cast (show 0 < k+N by omega)
    have he : ((k+1+N : ℕ) : ℝ) = ((k+N : ℕ) : ℝ)+1 := by push_cast; ring
    calc
      _ ≤ ‖z‖ * (((k+N : ℕ) : ℝ)+1)^(-z.re-1) := dyadic_eta_pair_bound _ hz
      _ = C * (z.re * (((k+N : ℕ) : ℝ)+1)^(-z.re-1)) := by rw [← mul_assoc, hc]
      _ ≤ _ := by
        dsimp only [W]
        rw [he]
        exact mul_le_mul_of_nonneg_left (dyadic_eta_real_step hz hx) hC
  have hfin (j : ℕ) : ‖∑ k ∈ Finset.range j, dyadicEtaPair (k+N) z‖ ≤
      C * (W 0 - W j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact (norm_add_le _ _).trans ((add_le_add ih (hb j)).trans_eq (by ring))
  have htop (j : ℕ) : ‖∑ k ∈ Finset.range j, dyadicEtaPair (k+N) z‖ ≤ C * W 0 :=
    (hfin j).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hC)
  have hs := dyadic_eta_summable hz
  have hshift : Summable (fun k : ℕ => dyadicEtaPair (k+N) z) :=
    (summable_nat_add_iff N).mpr hs
  have hl := le_of_tendsto_of_tendsto' hshift.hasSum.tendsto_sum_nat.norm
    (tendsto_const_nhds (x := C * W 0)) htop
  have he := hs.sum_add_tsum_nat_add N
  change (∑ n ∈ Finset.range N, dyadicEtaPair n z) +
    (∑' k : ℕ, dyadicEtaPair (k+N) z) = dyadicEta z at he
  rw [← dyadic_eta_factor_strip hz ht, ← he, add_sub_cancel_left]
  simpa only [W, Nat.zero_add] using hl

theorem dyadic_zeta_signed_truncation {z : ℂ} (hz : 0 < z.re) (ht : z.re < 1)
    {N : ℕ} (hN : 0 < N) :
    ‖(1-2*dyadicSampleQ z) * riemannZeta z -
      ∑ i ∈ Finset.range (2*N), (-1 : ℂ)^i * ((i : ℂ)+1)^(-z)‖ ≤
      (‖z‖ / z.re) * (N : ℝ)^(-z.re) := by
  have he (m : ℕ) : ∑ i ∈ Finset.range (2*m), (-1 : ℂ)^i * ((i : ℂ)+1)^(-z) =
      ∑ n ∈ Finset.range m, dyadicEtaPair n z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*m.succ = 2*m+1+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ (n := 2*m), ih, Finset.sum_range_succ (n := m)]
      simp [dyadicEtaPair, pow_succ, pow_mul, sub_eq_add_neg, add_assoc]
  rw [he]
  exact dyadic_zeta_paired_truncation hz ht hN

theorem dyadic_sample_exp_nat_mul (k : ℕ) (z : ℂ) :
    Complex.exp ((k : ℂ)*z) = Complex.exp z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, Complex.exp_add, ih, pow_succ]

theorem dyadic_sample_shift_power {x : ℝ} (hx : 0 < x) (s : ℂ) (k : ℕ) :
    (x : ℂ)^(-(s + (k : ℂ)*dyadicSamplingStep)) =
      (x : ℂ)^(-s) * dyadicSamplePhase (Real.log x / Real.log 2)^k := by
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hL : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simp only [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hx.le]
  rw [dyadicSamplePhase, ← dyadic_sample_exp_nat_mul, ← Complex.exp_add]
  congr 1
  unfold dyadicSamplingStep
  push_cast
  field_simp [hL] <;> ring

theorem dyadic_sample_switch_sums (s : ℂ) (K X : ℕ) :
    (∑ k ∈ Finset.range K, ∑ i ∈ Finset.range X,
      (-1 : ℂ)^i * ((i : ℂ)+1)^(-(s + (k : ℂ)*dyadicSamplingStep))) =
      ∑ i ∈ Finset.range X, dyadicSampleG s K (i+1) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dyadicSampleG, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h := dyadic_sample_shift_power (show 0 < (i : ℝ)+1 by positivity) s k
  simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] at h
  rw [h, mul_assoc]

theorem dyadic_sample_resonant_phase (j : ℕ) :
    dyadicSamplePhase (Real.log ((2 : ℝ)^j) / Real.log 2) = 1 := by
  rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨-(j : ℤ), ?_⟩
  push_cast
  ring

theorem dyadic_sample_qpow (j : ℕ) (s : ℂ) :
    (((2 : ℕ)^j : ℕ) : ℂ)^(-s) = dyadicSampleQ s ^ j := by
  have hp : 0 < (2 : ℝ)^j := by positivity
  have h : (((2 : ℕ)^j : ℕ) : ℂ) = (((2 : ℝ)^j : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    ← Complex.ofReal_log hp.le, Real.log_pow, dyadicSampleQ, ← dyadic_sample_exp_nat_mul]
  push_cast
  ring_nf

theorem dyadic_sample_resonant_sum (s : ℂ) (K J : ℕ) :
    (∑ j ∈ Finset.range (J+1), dyadicSampleG s K (2^j)) =
      (K : ℂ) * (1 - ∑ j ∈ Finset.range J, dyadicSampleQ s ^ (j+1)) := by
  have term (j : ℕ) : dyadicSampleG s K (2^j) =
      (-1 : ℂ)^(2^j-1 : ℕ) * dyadicSampleQ s ^ j * (K : ℂ) := by
    unfold dyadicSampleG
    rw [dyadic_sample_qpow]
    simp only [Nat.cast_pow, Nat.cast_ofNat, dyadic_sample_resonant_phase,
      one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have sign (j : ℕ) : (-1 : ℂ)^((2 : ℕ)^(j+1)-1) = -1 := by
    have h : (2 : ℕ)^(j+1)-1 = 2*(2^j-1)+1 := by
      rw [pow_succ]
      have := pow_pos (by decide : 0 < (2 : ℕ)) j
      omega
    rw [h, pow_succ, pow_mul]
    norm_num
  rw [Finset.sum_range_succ']
  simp_rw [term, sign]
  simp only [pow_zero, Nat.sub_self, mul_one, one_mul]
  rw [← Finset.sum_mul]
  simp only [neg_one_mul, Finset.sum_neg_distrib]
  ring

theorem dyadic_sample_shift_q (s : ℂ) (k : ℕ) :
    dyadicSampleQ (s + (k : ℂ)*dyadicSamplingStep) = dyadicSampleQ s := by
  have h := dyadic_sample_shift_power (by norm_num : 0 < (2 : ℝ)) s k
  have hp : dyadicSamplePhase (Real.log 2 / Real.log 2) = 1 := by
    simpa using dyadic_sample_resonant_phase 1
  simp only [hp, one_pow, mul_one, Complex.cpow_def_of_ne_zero
    (show ((2 : ℝ) : ℂ) ≠ 0 by norm_num), ← Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)] at h
  exact h

theorem dyadic_sample_q_norm (s : ℂ) : ‖dyadicSampleQ s‖ = (2 : ℝ)^(-s.re) := by
  simp only [dyadicSampleQ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, zero_mul, sub_zero,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem dyadic_sample_denominators {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) :
    ‖dyadicSampleQ s‖ < 1 ∧ 1 - 2*dyadicSampleQ s ≠ 0 := by
  constructor
  · rw [dyadic_sample_q_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  · intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one, norm_mul, dyadic_sample_q_norm] at hn
    norm_num at hn
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show (-1 : ℝ) < -s.re by linarith)
    rw [Real.rpow_neg_one] at h
    linarith

theorem dyadic_sample_weighted_endpoint {s : ℂ} (hs : 0 < s.re) (j K n : ℕ)
    (hl : 2^j < n) (hu : n < 2*2^j) :
    min ((n : ℝ)-(2 : ℝ)^j) (2*(2 : ℝ)^j-(n : ℝ)) * ‖dyadicSampleG s K n‖ ≤
      Real.log 2 * ((2 : ℝ)^(1-s.re))^j := by
  let A : ℝ := 2^j
  let D := min ((n : ℝ)-A) (2*A-(n : ℝ))
  let G := ‖∑ k ∈ Finset.range K, dyadicSamplePhase (Real.log (n : ℝ) / Real.log 2)^k‖
  have ha : 0 < A := by dsimp [A]; positivity
  have hx : A ≤ (n : ℝ) := by dsimp [A]; exact_mod_cast hl.le
  have hx' : (n : ℝ) ≤ 2*A := by dsimp [A]; exact_mod_cast hu.le
  have hn := ha.trans_le hx
  have hD : 0 ≤ D := le_min (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')
  have hG : 0 ≤ G := norm_nonneg _
  have hg : D * G ≤ A * Real.log 2 := dyadic_sample_endpoint_bound j K hx hx'
  have hw : (n : ℝ)^(-s.re) ≤ A^(-s.re) :=
    Real.rpow_le_rpow_of_nonpos ha hx (by linarith)
  have hc : ‖(n : ℂ)^(-s)‖ = (n : ℝ)^(-s.re) := by
    simpa only [Complex.ofReal_natCast, Complex.neg_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos hn (-s)
  have hnorm : ‖dyadicSampleG s K n‖ = (n : ℝ)^(-s.re) * G := by
    simp only [dyadicSampleG, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hc, G]
  rw [hnorm]
  change D * (_ * G) ≤ _
  calc
    _ = (n : ℝ)^(-s.re) * (D*G) := by ring
    _ ≤ A^(-s.re) * (A * Real.log 2) :=
      mul_le_mul hw hg (mul_nonneg hD hG) (Real.rpow_nonneg ha.le _)
    _ = _ := by
      rw [← dyadic_rpow_two, show 1-s.re = -s.re+1 by ring, Real.rpow_add ha, Real.rpow_one]
      dsimp only [A]
      ring

theorem dyadic_sample_total_truncation {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1)
    (K : ℕ) {N : ℕ} (hN : 0 < N) :
    ‖(1-2*dyadicSampleQ s) * (∑ k ∈ Finset.range K,
        riemannZeta (s + (k : ℂ)*dyadicSamplingStep)) -
      ∑ i ∈ Finset.range (2*N), dyadicSampleG s K (i+1)‖ ≤
      (K : ℝ) * (((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * (N : ℝ)^(-s.re)) := by
  let z (k : ℕ) := s + (k : ℂ)*dyadicSamplingStep
  have hsre : dyadicSamplingStep.re = 0 := by
    simp only [dyadicSamplingStep, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_self]
  have hre (k : ℕ) : (z k).re = s.re := by simp [z, Complex.add_re, Complex.mul_re, hsre]
  have hb (k : ℕ) (hk : k ∈ Finset.range K) : ‖z k‖ ≤ ‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖ := by
    refine (norm_add_le s ((k : ℂ)*dyadicSamplingStep)).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    have hk' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
    linarith only [mul_le_mul_of_nonneg_right hk' (norm_nonneg dyadicSamplingStep)]
  have hterm (k : ℕ) (hk : k ∈ Finset.range K) :
      ‖(1-2*dyadicSampleQ s) * riemannZeta (z k) -
        ∑ i ∈ Finset.range (2*N), (-1 : ℂ)^i * ((i : ℂ)+1)^(-(z k))‖ ≤
        ((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * (N : ℝ)^(-s.re) := by
    have H := dyadic_zeta_signed_truncation (z := z k) (by rwa [hre]) (by rwa [hre]) hN
    rw [show dyadicSampleQ (z k) = dyadicSampleQ s from dyadic_sample_shift_q s k, hre] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hb k hk) hl.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [← dyadic_sample_switch_sums, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by simp))

theorem dyadic_sample_finite_error {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1)
    {K : ℕ} (hK : 0 < K) (a : ℕ) :
    let q := dyadicSampleQ s
    let r := (2 : ℝ)^(1-s.re)
    let L := Real.log 2
    let J := a+1
    ‖(1-2*q) * ((∑ k ∈ Finset.range K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep)) /
      (K : ℂ) - (1-q)⁻¹)‖ ≤
      ((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * ((2 : ℝ)^a)^(-s.re) +
      (2*L*(1+(J : ℝ)*L)*r^J/(r-1))/(K : ℝ) + ‖q‖^(J+1)/‖1-q‖ := by
  dsimp only
  let q := dyadicSampleQ s
  let r := (2 : ℝ)^(1-s.re)
  let J := a+1
  let Z := ∑ k ∈ Finset.range K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep)
  let T := ∑ i ∈ Finset.range (2^J), dyadicSampleG s K (i+1)
  let R := ∑ j ∈ Finset.range (J+1), dyadicSampleG s K (2^j)
  let e := ((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * ((2 : ℝ)^a)^(-s.re)
  let b := 2*Real.log 2*(1+(J : ℝ)*Real.log 2)*r^J/(r-1)
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hk' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hn : 1-q ≠ 0 := by
    intro h
    have hh : ‖q‖ < 1 := (dyadic_sample_denominators hl hu).1
    simp [(sub_eq_zero.mp h).symm] at hh
  have hr : 1 < r := by
    simpa only [r, Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr hu)
  have hnat : 2*(2 : ℕ)^a = 2^J := by simp [J, pow_succ, Nat.mul_comm]
  have hZT : ‖(1-2*q)*Z-T‖ ≤ (K : ℝ)*e := by
    simpa only [hnat, Nat.cast_pow, Nat.cast_ofNat, q, Z, T, e] using
      dyadic_sample_total_truncation hl hu K (N := (2 : ℕ)^a) (by positivity)
  have hTR : ‖T-R‖ ≤ b :=
    dyadic_sample_remove_resonances (dyadicSampleG s K)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hr
      (fun j n => dyadic_sample_weighted_endpoint hl j K n) J
  have hgeom : (1 - ∑ j ∈ Finset.range J, q^(j+1)) - (1-2*q)/(1-q) =
      q^(J+1)/(1-q) := by
    have h : (∑ j ∈ Finset.range J, q^(j+1)) = (∑ j ∈ Finset.range J, q^j)*q := by
      simp only [pow_succ, Finset.sum_mul]
    apply (eq_div_iff hn).2
    rw [sub_mul, div_mul_cancel₀ _ hn, h, pow_succ]
    linear_combination q * (geom_sum_mul q J)
  have hR : R = (K : ℂ)*((1-2*q)/(1-q) + q^(J+1)/(1-q)) :=
    (dyadic_sample_resonant_sum s K J).trans
      (congrArg ((K : ℂ) * ·) (sub_eq_iff_eq_add'.mp hgeom))
  have heq : (1-2*q)*(Z/(K : ℂ) - (1-q)⁻¹) =
      ((1-2*q)*Z-T)/(K : ℂ) + (T-R)/(K : ℂ) + q^(J+1)/(1-q) := by
    rw [hR]
    field_simp [hk', hn] <;> ring
  change ‖(1-2*q)*(Z/(K : ℂ) - (1-q)⁻¹)‖ ≤ e + b/(K : ℝ) + ‖q‖^(J+1)/‖1-q‖
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_div, norm_pow]))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Complex.norm_natCast]
    exact (div_le_iff₀ hk).2 (by simpa only [mul_comm e] using hZT)
  · rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hTR hk.le

theorem dyadic_sample_bracket (n : ℕ) :
    ∃ m : ℕ, 2^m ≤ n+1 ∧ n+1 < 2^(m+1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨m, hl, hu⟩ := ih
    by_cases h : n+2 < 2^(m+1)
    · exact ⟨m, by omega, h⟩
    · have he : n+2 = 2^(m+1) := by omega
      refine ⟨m+1, he.ge, ?_⟩
      change n+2 < 2^((m+1)+1)
      rw [pow_succ (2 : ℕ) (m+1), ← he]
      omega

theorem dyadic_sample_scalar_shell {S H L σ D w K : ℝ}
    (hS : 0 ≤ S) (hH : 0 ≤ H) (hL : 0 ≤ L) (hσ : 0 < σ) (hD : 0 < D)
    (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hr : 1 < 2*w)
    (m : ℕ) (hlo : (2 : ℝ)^m ≤ K) (hhi : K ≤ 2*(2 : ℝ)^m) :
    let r := 2*w
    let θ := 2*w^2
    let B := 2*L*r/(r-1)
    ((S+K*H)/σ)*w^(2*m) +
        (2*L*(1+(2*(m : ℝ)+1)*L)*r^(2*m+1)/(r-1))/K + w^(2*m+2)/D ≤
      ((S+2*H)/σ + B*(1+(2*(m : ℝ)+1)*L) + 1/D)*θ^m := by
  let r := 2*w
  let θ := 2*w^2
  let B := 2*L*r/(r-1)
  let F := 1+(2*(m : ℝ)+1)*L
  change ((S+K*H)/σ)*w^(2*m) + (2*L*F*r^(2*m+1)/(r-1))/K + w^(2*m+2)/D ≤
    ((S+2*H)/σ + B*F + 1/D)*θ^m
  have hk : 0 < K := lt_of_lt_of_le (by positivity : 0 < (2 : ℝ)^m) hlo
  have hr₀ : 0 < r-1 := sub_pos.mpr hr
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ B := div_nonneg (by dsimp only [r]; positivity) hr₀.le
  have ht : 0 ≤ θ := by dsimp [θ]; positivity
  have hst : S+K*H ≤ (S+2*H)*(2 : ℝ)^m := by
    have hp : (1 : ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hhi hH, mul_nonneg hS (sub_nonneg.mpr hp)]
  have he₁ : ((S+K*H)/σ)*w^(2*m) ≤ ((S+2*H)/σ)*θ^m := calc
    _ ≤ (((S+2*H)*2^m)/σ)*w^(2*m) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hst hσ.le) (pow_nonneg hw _)
    _ = _ := by dsimp only [θ]; rw [mul_pow, pow_mul]; ring
  have hid : r^2/2 = θ := by dsimp [r, θ]; ring
  have hpow : r^(2*m+1) = (θ^m * (2 : ℝ)^m)*r := by
    rw [← hid, div_pow, div_mul_cancel₀ _ (by positivity : (2 : ℝ)^m ≠ 0),
      pow_succ, pow_mul]
  have he₂ : (2*L*F*r^(2*m+1)/(r-1))/K ≤ (B*F)*θ^m := by
    apply (div_le_iff₀ hk).2
    calc
      _ = ((B*F)*θ^m)*(2 : ℝ)^m := by rw [hpow]; dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have he₃ : w^(2*m+2)/D ≤ (1/D)*θ^m := by
    rw [show (1/D)*θ^m = θ^m/D by ring]
    apply div_le_div_of_nonneg_right _ hD.le
    rw [pow_add, pow_mul]
    refine (mul_le_of_le_one_right (pow_nonneg (sq_nonneg w) m) (pow_le_one₀ hw hw₁)).trans ?_
    exact pow_le_pow_left₀ (sq_nonneg _) (by dsimp [θ]; linarith only [sq_nonneg w]) m
  linarith only [he₁, he₂, he₃]

theorem dyadic_sample_limit_of_finite_errors (Z : ℕ → ℂ) {c b : ℂ} (hc : c ≠ 0)
    {S H L σ D w : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hD : 0 < D) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (hr : 1 < 2*w) (ht : 2*w^2 < 1)
    (herr : ∀ K : ℕ, 0 < K → ∀ m : ℕ,
      ‖c*(Z K-b)‖ ≤ ((S+(K : ℝ)*H)/σ)*w^(2*m) +
        (2*L*(1+(2*(m : ℝ)+1)*L)*(2*w)^(2*m+1)/(2*w-1))/(K : ℝ) +
        w^(2*m+2)/D) :
    Tendsto Z atTop (𝓝 b) := by
  let θ := 2*w^2
  let B := 2*L*(2*w)/(2*w-1)
  let U (m : ℕ) := ((S+2*H)/σ + B*(1+(2*(m : ℝ)+1)*L) + 1/D)*θ^m
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hg : Tendsto (fun m : ℕ => θ^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ ht
  have hlin : Summable (fun m : ℕ => (m : ℝ)*θ^m) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := θ) (by rwa [Real.norm_eq_abs, abs_of_nonneg hθ])
  have hU : Tendsto U atTop (𝓝 0) := by
    let a := (S+2*H)/σ + B*(1+L) + 1/D
    let d := 2*B*L
    have he : U = fun m : ℕ => a*θ^m + d*((m : ℝ)*θ^m) := by
      funext m
      dsimp only [U, a, d]
      ring
    rw [he]
    simpa using ((tendsto_const_nhds (x := a)).mul hg).add
      ((tendsto_const_nhds (x := d)).mul hlin.tendsto_atTop_zero)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hU (‖c‖*ε) (mul_pos (norm_pos_iff.mpr hc) hε)
  refine ⟨2^M, fun K hK => ?_⟩
  have hk : 0 < K := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) M) hK
  obtain ⟨m, hm₁, hm₂⟩ := dyadic_sample_bracket (K-1)
  rw [Nat.sub_add_cancel hk] at hm₁ hm₂
  have hm : M ≤ m := by
    by_contra! h
    have hpow : (2 : ℕ)^(m+1) ≤ 2^M := by gcongr <;> omega
    omega
  have hl' : (2 : ℝ)^m ≤ K := by exact_mod_cast hm₁
  have hu' : (K : ℝ) ≤ 2*(2 : ℝ)^m := by
    rw [pow_succ, Nat.mul_comm] at hm₂
    exact_mod_cast hm₂.le
  have H := (herr K hk m).trans
    (dyadic_sample_scalar_shell hS hH hL hσ hD hw hw₁ hr m hl' hu')
  change ‖c*(Z K-b)‖ ≤ U m at H
  have H' : |U m| < ‖c‖*ε := by simpa only [Real.dist_eq, sub_zero] using hM m hm
  rw [dist_eq_norm]
  rw [norm_mul] at H
  by_contra! h
  linarith only [H, (le_abs_self _).trans_lt H', mul_le_mul_of_nonneg_left h (norm_nonneg c)]

theorem dyadic_zeta_sampling_mean {s : ℂ} (hl : 1/2 < s.re) (hu : s.re < 1) :
    (1-dyadicSampleQ s)⁻¹ ≠ 0 ∧ Tendsto
      (fun K : ℕ => (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep))
      atTop (𝓝 (1-dyadicSampleQ s)⁻¹) := by
  let w := (2 : ℝ)^(-s.re)
  let Z (K : ℕ) := (∑ k ∈ Finset.range K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep))/(K : ℂ)
  have hσ : 0 < s.re := by linarith
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have h₂' : (1 : ℝ) < 2 := by norm_num
  have hw : 0 < w := Real.rpow_pos_of_pos h₂ _
  have hw₁ : w < 1 := Real.rpow_lt_one_of_one_lt_of_neg h₂' (neg_lt_zero.mpr hσ)
  have hqn := dyadic_sample_q_norm s
  obtain ⟨hq, hc⟩ := dyadic_sample_denominators hσ hu
  have hn : 1-dyadicSampleQ s ≠ 0 := by
    intro he
    simp [(sub_eq_zero.mp he).symm] at hq
  have hrw : (2 : ℝ)^(1-s.re) = 2*w := by
    rw [sub_eq_add_neg, Real.rpow_add h₂, Real.rpow_one]
  have hr : 1 < 2*w := by
    rw [← hrw]
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt h₂' (sub_pos.mpr hu)
  have ht : 2*w^2 < 1 := by
    have he : 2*w^2 = (2 : ℝ)^(1-2*s.re) := by
      dsimp only [w]
      rw [show 1-2*s.re = 1+((-s.re)+(-s.re)) by ring, Real.rpow_add h₂,
        Real.rpow_one, Real.rpow_add h₂, pow_two]
    rw [he]
    exact Real.rpow_lt_one_of_one_lt_of_neg h₂' (by linarith)
  have H : Tendsto Z atTop (𝓝 (1-dyadicSampleQ s)⁻¹) := by
    apply dyadic_sample_limit_of_finite_errors Z hc (S := ‖s‖) (H := ‖dyadicSamplingStep‖)
      (L := Real.log 2) (σ := s.re) (D := ‖1-dyadicSampleQ s‖) (w := w)
      (norm_nonneg _) (norm_nonneg _) (Real.log_nonneg h₂'.le) hσ
      (norm_pos_iff.mpr hn) hw.le hw₁.le hr ht
    intro K hK m
    have he := dyadic_sample_finite_error hσ hu hK (2*m)
    dsimp only at he
    rw [dyadic_rpow_two (2*m) (-s.re), hrw, hqn] at he
    simpa only [Z, w, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using he
  refine ⟨inv_ne_zero hn, H.congr' ?_⟩
  apply Filter.Eventually.of_forall
  intro K
  simp only [Z, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]

theorem dyadic_zeta_sampling_hits {s : ℂ} (hl : 1/2 < s.re) (hu : s.re < 1) (K : ℕ) :
    ∃ k ≥ K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep) ≠ 0 := by
  let f (k : ℕ) := riemannZeta (s+(k : ℂ)*dyadicSamplingStep)
  obtain ⟨hb, hm⟩ := dyadic_zeta_sampling_mean hl hu
  change ∃ k ≥ K, f k ≠ 0
  by_contra! h
  let C := ∑ k ∈ Finset.range K, f k
  have hsum (d : ℕ) : ∑ k ∈ Finset.range (K+d), f k = C := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show K + d.succ = (K+d)+1 by omega, Finset.sum_range_succ, ih,
        h (K+d) (by omega), add_zero]
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • C) atTop (𝓝 0) := by
    simpa using hi.smul (tendsto_const_nhds (x := C))
  have heq : (fun N : ℕ => (N : ℝ)⁻¹ • C) =ᶠ[atTop]
      (fun N : ℕ => (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, f k) := by
    filter_upwards [eventually_ge_atTop K] with N hN
    rw [show ∑ k ∈ Finset.range N, f k = C from by
      simpa only [Nat.add_sub_of_le hN] using hsum (N-K)]
  exact hb (tendsto_nhds_unique hm (hzero.congr' heq))



end Problem
