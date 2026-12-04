```lean
open Set Filter
open scoped Topology BigOperators

theorem P_of_dyadic_inverse_coeff_mean_square (a : ℕ → ℝ)
    (hm : DyadicMeanSquare (fun n => ∑ k ∈ Finset.range n, a (k + 1)))
    (hinv : ∀ s : ℂ, 3 < s.re →
      HasSum (fun k : ℕ => (a (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s))
        ((riemannZeta s)⁻¹)) : P := by
  let m (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a (k + 1)
  have hM : DyadicMeanSquare m := hm
  let G (z : ℂ) := dyadicAbel m z * riemannZeta z
  have hfar (s : ℂ) (hs : 3 < s.re) : G s = 1 := by
    let f (n : ℕ) : ℂ := (n : ℂ) ^ (-s)
    let A (n : ℕ) : ℂ := ∑ k ∈ Finset.range n, (a (k + 1) : ℂ) * f (k + 1)
    let W (n : ℕ) := A n - (m n : ℂ) * f n
    have hd (n : ℕ) :
        W (n + 1) - W n = (m n : ℂ) * (f n - f (n + 1)) := by
      simp only [W, A, m, Finset.sum_range_succ, Complex.ofReal_add]
      ring
    have tel (l d : ℕ) :
        (∑ k ∈ Finset.range d, (W (l + k + 1) - W (l + k))) =
          W (l + d) - W l := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih]
        change W (l + d) - W l + (W (l + d + 1) - W (l + d)) =
          W (l + d + 1) - W l
        ring
    have hblock (j : ℕ) :
        dyadicAbelBlock m j s = W (2 ^ (j + 1)) - W (2 ^ j) := by
      unfold dyadicAbelBlock
      calc
        _ = ∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), (W (n + 1) - W n) := by
          apply Finset.sum_congr rfl
          intro n _
          simpa only [f, Nat.cast_add, Nat.cast_one] using (hd n).symm
        _ = W (2 * 2 ^ j) - W (2 ^ j) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have h := tel (2 ^ j) (2 * 2 ^ j - 2 ^ j)
          have he : (2 : ℕ) ^ j + (2 * 2 ^ j - 2 ^ j) = 2 * 2 ^ j := by omega
          rw [he] at h
          simpa only [Nat.add_comm] using h
        _ = W (2 ^ (j + 1)) - W (2 ^ j) := by
          rw [pow_succ, Nat.mul_comm (2 ^ j) 2]
    have hpart (J : ℕ) :
        (∑ j ∈ Finset.range J, dyadicAbelBlock m j s) = W (2 ^ J) := by
      induction J with
      | zero => simp [W, A, m]
      | succ J ih =>
        rw [Finset.sum_range_succ, ih, hblock]
        ring
    have hp (j : ℕ) : j < (2 : ℕ) ^ j := by
      induction j with
      | zero => norm_num
      | succ j ih => rw [pow_succ]; omega
    have ht : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      exact eventually_atTop.2 ⟨b, fun j hj => hj.trans (hp j).le⟩
    have hA : Tendsto (fun j : ℕ => A (2 ^ j)) atTop (𝓝 ((riemannZeta s)⁻¹)) :=
      (hinv s hs).tendsto_sum_nat.comp ht
    have hW : Tendsto (fun j : ℕ => W (2 ^ j)) atTop (𝓝 ((riemannZeta s)⁻¹)) := by
      simpa only [W, f, sub_zero] using hA.sub (dyadic_boundary_decay hM hs)
    obtain ⟨V, _, hsV, u, hu, hb⟩ := dyadic_local_majorant (s := s) hM (by linarith)
    have hsum : Summable (fun j : ℕ => dyadicAbelBlock m j s) :=
      hu.of_norm_bounded (fun j => hb j s hsV)
    have hlim : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, dyadicAbelBlock m j s)
        atTop (𝓝 (dyadicAbel m s)) := hsum.hasSum.tendsto_sum_nat
    simp only [hpart] at hlim
    have heq := tendsto_nhds_unique hlim hW
    change dyadicAbel m s * riemannZeta s = 1
    rw [heq, inv_mul_cancel₀ (riemannZeta_ne_zero_of_one_le_re (by linarith : 1 ≤ s.re))]

  -- Two overlapping convex domains continue the product past, but never through, the pole.
  let D : Set ℂ := {z | 1 / 2 < z.re}
  let U : Set ℂ := D ∩ {z | 0 < z.im}
  let V : Set ℂ := D ∩ {z | z.re < 1}
  have oD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have oU : IsOpen U := oD.inter (isOpen_lt continuous_const Complex.continuous_im)
  have oV : IsOpen V := oD.inter (isOpen_lt Complex.continuous_re continuous_const)
  have cD : Convex ℝ D := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have cU : Convex ℝ U := cD.inter (by
    apply convex_halfSpace_gt (f := Complex.im)
    constructor <;> intros <;> simp)
  have cV : Convex ℝ V := cD.inter (by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp)
  have propagate (S : Set ℂ) (ho : IsOpen S) (hc : Convex ℝ S) (hD : S ⊆ D)
      (hne : ∀ z ∈ S, z ≠ 1) {p : ℂ} (hp : p ∈ S)
      (hg : G =ᶠ[𝓝 p] (fun _ : ℂ => (1 : ℂ))) :
      EqOn G (fun _ : ℂ => (1 : ℂ)) S := by
    have hd : DifferentiableOn ℂ G S := by
      intro z hz
      exact (((dyadicAbel_diff hM).mono hD) z hz).mul
        (differentiableAt_riemannZeta (hne z hz)).differentiableWithinAt
    exact (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hc.isPreconnected hp hg
  let p : ℂ := ⟨4, 1⟩
  let q : ℂ := ⟨3 / 4, 1⟩
  have hpU : p ∈ U := by change (1 / 2 : ℝ) < 4 ∧ (0 : ℝ) < 1; norm_num
  have hqU : q ∈ U := by change (1 / 2 : ℝ) < 3 / 4 ∧ (0 : ℝ) < 1; norm_num
  have hqV : q ∈ V := by change (1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1; norm_num
  have oF : IsOpen {z : ℂ | 3 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpF : p ∈ {z : ℂ | 3 < z.re} := by change (3 : ℝ) < 4; norm_num
  have hU := propagate U oU cU (fun _ hz => hz.1) (by
    rintro z hz rfl
    have h : 0 < (1 : ℂ).im := hz.2
    simpa using h) hpU (by
      filter_upwards [oF.mem_nhds hpF] with z hz
      exact hfar z hz)
  have hV := propagate V oV cV (fun _ hz => hz.1) (by
    rintro z hz rfl
    have h : (1 : ℂ).re < 1 := hz.2
    simpa using h) hqV (by
      filter_upwards [oU.mem_nhds hqU] with z hz
      exact hU hz)
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have h := hV (show s ∈ V from ⟨hl, hu⟩)
  simpa [G, hz] using h
```
