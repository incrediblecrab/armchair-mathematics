```lean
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

theorem P_of_dyadic_reciprocal {m : ℕ → ℝ} (h : DyadicMeanSquare m)
    (hid : ∀ z : ℂ, 3 < z.re → dyadicAbel m z * riemannZeta z = 1) : P := by
  apply P_iff_right_half_strip.mpr
  intro s hs ht hz
  let k : ℝ := if 0 ≤ s.im then 1 else -1
  have hk : k * k = 1 := by dsimp [k]; split <;> norm_num
  have hk' : 0 ≤ k * s.im := by dsimp [k]; split <;> rename_i hh <;> simp <;> linarith
  let V := {z : ℂ | 1 / 2 < z.re}
  let W := {z : ℂ | z.re - k * z.im < 1}
  let U := V ∩ W
  have hoV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hoW : IsOpen W := isOpen_lt (Complex.continuous_re.sub
    (continuous_const.mul Complex.continuous_im)) continuous_const
  have ho : IsOpen U := hoV.inter hoW
  have hcV : Convex ℝ V := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have hcW : Convex ℝ W := by
    apply convex_halfSpace_lt (f := fun z : ℂ => z.re - k * z.im)
    constructor <;> intros <;> simp <;> ring
  have hc : Convex ℝ U := hcV.inter hcW
  have hsU : s ∈ U := ⟨hs, show s.re - k * s.im < 1 by linarith⟩
  let p : ℂ := ⟨4, 4 * k⟩
  have hp : p ∈ U := by
    change (1 : ℝ) / 2 < 4 ∧ 4 - k * (4 * k) < 1
    constructor
    · norm_num
    · nlinarith only [hk]
  have hzD : DifferentiableOn ℂ riemannZeta U := by
    intro z hzu
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    have hw : (1 : ℂ).re - k * (1 : ℂ).im < 1 := hzu.2
    norm_num at hw
  have hprod : DifferentiableOn ℂ (fun z => dyadicAbel m z * riemannZeta z) U :=
    ((dyadicAbel_diff h).mono (fun z hz => hz.1)).mul hzD
  have hloc : (fun z => dyadicAbel m z * riemannZeta z) =ᶠ[𝓝 p] (fun _ => 1) := by
    have he : {z : ℂ | 3 < z.re} ∈ 𝓝 p :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change (3 : ℝ) < 4; norm_num)
    filter_upwards [he] with z hzr
    exact hid z hzr
  have H := (hprod.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc.isPreconnected hp hloc hsU
  change dyadicAbel m s * riemannZeta s = 1 at H
  rw [hz, mul_zero] at H
  exact zero_ne_one H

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

noncomputable def dyadicMertens (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℝ)

theorem P_of_dyadic_moebius_mean_square (hm : DyadicMeanSquare dyadicMertens) : P := by
  apply P_of_dyadic_reciprocal hm
  intro s hs
  let μ (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)
  let K (n : ℕ) := (n : ℂ)^(-s)
  let a (n : ℕ) := (dyadicMertens n : ℂ) * (K n - K (n+1))
  have hr (n : ℕ) : (dyadicMertens (n+1) : ℂ) = (dyadicMertens n : ℂ) + μ (n+1) := by
    have H : dyadicMertens (n+1) = dyadicMertens n + (ArithmeticFunction.moebius (n+1) : ℝ) :=
      Finset.sum_range_succ _ _
    simpa [μ] using congrArg (fun x : ℝ => (x : ℂ)) H
  have he (n : ℕ) : (∑ k ∈ Finset.range n, a k) + (dyadicMertens n : ℂ) * K n =
      ∑ k ∈ Finset.range (n+1), μ k * K k := by
    induction n with
    | zero => simp [dyadicMertens, μ]
    | succ n ih =>
      rw [Finset.sum_range_succ a n,
        Finset.sum_range_succ (fun k => μ k * K k) (n+1), ← ih, hr]
      dsimp only [a]
      ring
  have hblock (j : ℕ) : dyadicAbelBlock dyadicMertens j s =
      ∑ n ∈ Finset.Ico (2^j) (2*2^j), a n := by simp [dyadicAbelBlock, a, K]
  have hprefix (j : ℕ) : (∑ i ∈ Finset.range j, dyadicAbelBlock dyadicMertens i s) =
      ∑ n ∈ Finset.range (2^j), a n := by
    induction j with
    | zero => simp [a, dyadicMertens]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, hblock, pow_succ, Nat.mul_comm (2^j) 2]
      have hle : (2 : ℕ)^j ≤ 2*2^j := by omega
      first
      | exact Finset.sum_range_add_sum_Ico a hle
      | exact Finset.sum_range_add_sum_Ico _ _ hle
      | exact?
  have hs1 : 1 < s.re := by linarith
  have hmul := LSeries_one_mul_Lseries_moebius hs1
  change LSeries 1 s * LSeries μ s = 1 at hmul
  have hsum : Summable (LSeries.term μ s) := by
    by_contra hn
    have H : LSeries μ s = 0 := tsum_eq_zero_of_not_summable hn
    rw [H, mul_zero] at hmul
    exact zero_ne_one hmul
  have hterm (n : ℕ) : LSeries.term μ s n = μ n * K n := by
    by_cases hn : n = 0
    · simp [hn, LSeries.term, μ]
    · have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp [LSeries.term, hn, hnc, K, Complex.cpow_neg, div_eq_mul_inv]
  have hj : Tendsto (fun j : ℕ => 2^j + 1) atTop atTop := by
    have aux (j : ℕ) : j+1 ≤ (2 : ℕ)^j := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ]; omega
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    exact le_trans hj (by linarith [aux j])
  have ht : Tendsto (fun j : ℕ => ∑ k ∈ Finset.range (2^j+1), μ k * K k)
      atTop (𝓝 (LSeries μ s)) := by
    have H := hsum.hasSum.tendsto_sum_nat.comp hj
    change Tendsto (fun j : ℕ => ∑ k ∈ Finset.range (2^j+1), LSeries.term μ s k)
      atTop (𝓝 (LSeries μ s)) at H
    simpa only [hterm] using H
  obtain ⟨U, _, hsu, u, hu, hbu⟩ := dyadic_local_majorant hm (s := s) (by linarith)
  have hb : Summable (fun j => dyadicAbelBlock dyadicMertens j s) :=
    hu.of_norm_bounded (fun j => hbu j s hsu)
  have hlim : Tendsto (fun j : ℕ =>
      (∑ i ∈ Finset.range j, dyadicAbelBlock dyadicMertens i s) +
        (dyadicMertens (2^j) : ℂ) * K (2^j)) atTop (𝓝 (dyadicAbel dyadicMertens s)) := by
    simpa only [add_zero] using hb.hasSum.tendsto_sum_nat.add (dyadic_boundary_decay hm hs)
  simp_rw [hprefix, he] at hlim
  have hζ : LSeries 1 s = riemannZeta s := by
    first
    | exact LSeries_one_eq_riemannZeta hs1
    | exact (riemannZeta_eq_LSeries_one hs1).symm
    | exact?
  rw [tendsto_nhds_unique hlim ht, ← hζ, mul_comm]
  exact hmul
```
