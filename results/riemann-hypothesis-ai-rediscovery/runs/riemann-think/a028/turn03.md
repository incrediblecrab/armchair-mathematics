```lean
open Set Filter ArithmeticFunction
open scoped Topology BigOperators

private theorem dyadic_moebius_seed_hasSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s)
      (riemannZeta s)⁻¹ := by
  have hnz := riemannZeta_ne_zero_of_one_le_re hs.le
  have hsm : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s := by
    first
    | exact LSeriesSummable_moebius hs
    | exact LSeriesSummable_moebius_of_one_lt_re hs
    | exact LSeriesSummable_moebius_iff.mpr hs
    | exact?
  have hp : riemannZeta s * LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
    first
    | simpa only [LSeries_one_eq_riemannZeta hs] using LSeries_one_mul_Lseries_moebius hs
    | simpa only [LSeries_zeta_eq_riemannZeta hs] using LSeries_zeta_mul_Lseries_moebius hs
    | have h : LSeries (1 : ℕ → ℂ) s = riemannZeta s := by
        first
        | exact LSeries_one_eq_riemannZeta s hs
        | exact (riemannZeta_eq_LSeries_one hs).symm
        | exact (riemannZeta_eq_LSeries hs).symm
        | exact?
        | symm; exact?
      rw [← h]
      exact LSeries_one_mul_Lseries_moebius hs
  have hid : LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s =
      (riemannZeta s)⁻¹ := by
    rw [← one_div, eq_div_iff hnz, mul_comm]
    exact hp
  rw [← hid]
  exact (show Summable (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s)
    from hsm).hasSum

set_option maxHeartbeats 800000 in
theorem P_of_dyadic_mertens_mean_square
    (hm : DyadicMeanSquare (fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℝ))) : P := by
  let m (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℝ)
  let a (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)
  change DyadicMeanSquare m at hm
  have hmstep (n : ℕ) : (m (n + 1) : ℂ) = (m n : ℂ) + a (n + 1) := by
    dsimp only [m, a]
    rw [Finset.sum_range_succ] <;> push_cast <;> rfl
  have seed (s : ℂ) (hs : 3 < s.re) :
      dyadicAbel m s = (riemannZeta s)⁻¹ := by
    let v (n : ℕ) : ℂ := (n : ℂ) ^ (-s)
    let b (n : ℕ) : ℂ := (m n : ℂ) * (v n - v (n + 1))
    have hterm : (fun n => a n * v n) = LSeries.term a s := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [LSeries.term, a, v]
      · simp [LSeries.term, hn, v, Complex.cpow_neg, div_eq_mul_inv]
    have hseries : HasSum (fun n => a n * v n) ((riemannZeta s)⁻¹) := by
      rw [hterm]
      exact dyadic_moebius_seed_hasSum s (by linarith)
    have abel (N : ℕ) :
        (∑ n ∈ Finset.range N, b n) =
          (∑ n ∈ Finset.range (N + 1), a n * v n) - (m N : ℂ) * v N := by
      induction N with
      | zero => simp [m, a]
      | succ N ih =>
        calc
          _ = (∑ n ∈ Finset.range N, b n) + b N := Finset.sum_range_succ _ _
          _ = _ := by
            rw [ih, Finset.sum_range_succ (n := N + 1), hmstep N]
            dsimp only [b]
            ring
    have block (j : ℕ) : dyadicAbelBlock m j s =
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n := by
      rw [pow_succ (2 : ℕ) j, Nat.mul_comm (2 ^ j) 2] <;>
        simp only [dyadicAbelBlock, b, v, Nat.cast_add, Nat.cast_one]
    have blocks (J : ℕ) : (∑ j ∈ Finset.range J, dyadicAbelBlock m j s) =
        ∑ n ∈ Finset.range (2 ^ J), b n := by
      induction J with
      | zero => simp [b, m]
      | succ J ih =>
        rw [Finset.sum_range_succ, ih, block]
        have hle : (2 : ℕ) ^ J ≤ 2 ^ (J + 1) := by rw [pow_succ]; omega
        exact Finset.sum_range_add_sum_Ico _ hle
    have hidx : Tendsto (fun j : ℕ => (2 : ℕ) ^ j + 1) atTop atTop := by
      have hp (j : ℕ) : j < 2 ^ j := by
        induction j with
        | zero => decide
        | succ j ih => rw [pow_succ]; omega
      refine tendsto_atTop_atTop.mpr (fun k => ⟨k, ?_⟩)
      intro j hj
      change k ≤ 2 ^ j + 1
      have := hp j
      omega
    obtain ⟨U, _, hU, u, hu, hb⟩ :=
      dyadic_local_majorant hm (s := s) (by linarith)
    have hsum : Summable (fun j => dyadicAbelBlock m j s) :=
      hu.of_norm_bounded (fun j => hb j s hU)
    apply tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat
    simp only [blocks, abel]
    simpa only [Function.comp_def, v, sub_zero] using
      ((hseries.tendsto_sum_nat.comp hidx).sub (dyadic_boundary_decay hm hs))
  let H : Set ℂ := {z | 1 / 2 < z.re}
  let U : Set ℂ := H ∩ {z | 0 < z.im}
  let V : Set ℂ := H ∩ {z | z.re < 1}
  let f (z : ℂ) := dyadicAbel m z * riemannZeta z
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hU : IsOpen U := ho.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hV : IsOpen V := ho.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hconv : Convex ℝ H := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have cu : Convex ℝ U := by
    apply hconv.inter
    apply convex_halfSpace_gt (f := Complex.im)
    constructor <;> intros <;> simp
  have cv : Convex ℝ V := by
    apply hconv.inter
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  have extend (W : Set ℂ) (hw : IsOpen W) (hc : Convex ℝ W) (hsub : W ⊆ H)
      (hp : (1 : ℂ) ∉ W) (p : ℂ) (hpW : p ∈ W)
      (he : f =ᶠ[𝓝 p] (fun _ => (1 : ℂ))) :
      EqOn f (fun _ => (1 : ℂ)) W := by
    have hd : DifferentiableOn ℂ riemannZeta W := by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply differentiableAt_riemannZeta
      rintro rfl
      exact hp hz
    have hf : DifferentiableOn ℂ f W := ((dyadicAbel_diff hm).mono hsub).mul hd
    exact (hf.analyticOnNhd hw).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hc.isPreconnected hpW he
  have upper : EqOn f (fun _ => (1 : ℂ)) U := by
    have hp : (⟨4, 1⟩ : ℂ) ∈ U := by
      change 1 / 2 < (4 : ℝ) ∧ 0 < (1 : ℝ)
      norm_num
    refine extend U hU cu (fun _ hz => hz.1) (by
      intro h
      have hh : (0 : ℝ) < (1 : ℂ).im := h.2
      simpa using hh) _ hp ?_
    have h3 : IsOpen {z : ℂ | 3 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [h3.mem_nhds (show (⟨4, 1⟩ : ℂ) ∈ {z : ℂ | 3 < z.re}
      from (by change (3 : ℝ) < 4; norm_num))] with z hz
    change 3 < z.re at hz
    change dyadicAbel m z * riemannZeta z = 1
    have hn : riemannZeta z ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (show 1 ≤ z.re by linarith)
    rw [seed z hz, inv_mul_cancel₀ hn]
  have strip : EqOn f (fun _ => (1 : ℂ)) V := by
    have hp : (⟨3 / 4, 1⟩ : ℂ) ∈ V := by
      change 1 / 2 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1
      norm_num
    refine extend V hV cv (fun _ hz => hz.1) (by
      intro h
      have hh : (1 : ℂ).re < 1 := h.2
      simpa using hh) _ hp ?_
    have hp' : (⟨3 / 4, 1⟩ : ℂ) ∈ U := by
      change 1 / 2 < (3 / 4 : ℝ) ∧ 0 < (1 : ℝ)
      norm_num
    filter_upwards [hU.mem_nhds hp'] with z hz
    exact upper hz
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have he := strip (show s ∈ V from ⟨hl, hu⟩)
  simpa [f, hz] using he
```
