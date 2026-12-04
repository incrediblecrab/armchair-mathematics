```lean
open Set Filter
open scoped Topology BigOperators

set_option maxHeartbeats 2400000 in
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
    have hs₁ : 1 < s.re := by linarith
    have hnz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs₁.le
    let v (n : ℕ) : ℂ := (n : ℂ) ^ (-s)
    let b (n : ℕ) : ℂ := (m n : ℂ) * (v n - v (n + 1))
    have hL : HasSum (LSeries.term a s) ((riemannZeta s)⁻¹) := by
      dsimp only [a]
      first
      | exact?
      | have hsm : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) s := by
          exact?
        have hid : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s =
            (riemannZeta s)⁻¹ := by
          first
          | exact?
          | rw [← one_div]
            exact?
          | rw [← one_div]
            apply (eq_div_iff hnz).mpr
            first | exact? | rw [mul_comm]; exact?
        rw [← hid]
        exact (show Summable (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s)
          from hsm).hasSum
    have hseries : HasSum (fun n => a n * v n) ((riemannZeta s)⁻¹) := by
      convert hL using 1
      funext n
      by_cases hn : n = 0
      · subst n
        simp [LSeries.term, a, v]
      · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        simp [LSeries.term, hn, hn', v, Complex.cpow_neg, div_eq_mul_inv]
    have abel (N : ℕ) :
        (∑ n ∈ Finset.range N, b n) =
          (∑ n ∈ Finset.range (N + 1), a n * v n) - (m N : ℂ) * v N := by
      induction N with
      | zero => simp [m, a]
      | succ N ih =>
        rw [Finset.sum_range_succ (n := N), ih, Finset.sum_range_succ (n := N + 1),
          hmstep N]
        dsimp only [b]
        ring
    have block (j : ℕ) : dyadicAbelBlock m j s =
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n := by
      rw [pow_succ (2 : ℕ) j, Nat.mul_comm (2 ^ j) 2]
      simp only [dyadicAbelBlock, b, v, Nat.cast_add, Nat.cast_one]
    have blocks (J : ℕ) : (∑ j ∈ Finset.range J, dyadicAbelBlock m j s) =
        ∑ n ∈ Finset.range (2 ^ J), b n := by
      induction J with
      | zero => simp [b, m]
      | succ J ih =>
        rw [Finset.sum_range_succ, ih, block]
        have hle : (2 : ℕ) ^ J ≤ 2 ^ (J + 1) := by rw [pow_succ]; omega
        exact Finset.sum_range_add_sum_Ico _ hle
    have hidx : Tendsto (fun j : ℕ => 2 ^ j + 1) atTop atTop := by
      have hp (j : ℕ) : j < 2 ^ j := by
        induction j with
        | zero => decide
        | succ j ih => rw [pow_succ]; omega
      exact tendsto_atTop_atTop.mpr (fun k => ⟨k, fun j hj => by
        dsimp
        have := hp j
        omega⟩)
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
    apply extend U hU cu (fun _ hz => hz.1) (fun h => by
      have : (0 : ℝ) < (1 : ℂ).im := h.2
      simpa using this) (⟨4, 1⟩ : ℂ)
    · change 1 / 2 < (4 : ℝ) ∧ 0 < (1 : ℝ)
      norm_num
    · have h3 : IsOpen {z : ℂ | 3 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [h3.mem_nhds (show (⟨4, 1⟩ : ℂ) ∈ {z : ℂ | 3 < z.re}
        from (by change (3 : ℝ) < 4; norm_num))] with z hz
      change 3 < z.re at hz
      change dyadicAbel m z * riemannZeta z = 1
      rw [seed z hz, inv_mul_cancel₀ (riemannZeta_ne_zero_of_one_le_re (by linarith))]
  have strip : EqOn f (fun _ => (1 : ℂ)) V := by
    apply extend V hV cv (fun _ hz => hz.1) (fun h => by
      have : (1 : ℂ).re < 1 := h.2
      simpa using this) (⟨3 / 4, 1⟩ : ℂ)
    · change 1 / 2 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1
      norm_num
    · have hp : (⟨3 / 4, 1⟩ : ℂ) ∈ U := by
        change 1 / 2 < (3 / 4 : ℝ) ∧ 0 < (1 : ℝ)
        norm_num
      filter_upwards [hU.mem_nhds hp] with z hz
      exact upper hz
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have he := strip (show s ∈ V from ⟨hl, hu⟩)
  simpa [f, hz] using he
```
