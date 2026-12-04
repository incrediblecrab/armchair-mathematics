```lean
namespace EtaCrossings

open Complex Filter
open scoped Topology

private theorem accelerated_sum_of_scaling {a : ℕ → ℂ} {c : ℂ}
    (ha : Summable a) (he : ∀ n : ℕ, a (2*n+1) = c * a n) :
    a 0 + (∑' n : ℕ, a (2*n) - 2 * a (2*n+1) + a (2*n+2)) =
      2 * (1 - 2*c) * (∑' n, a n) := by
  let d := fun n : ℕ => a (2*n) - 2 * a (2*n+1) + a (2*n+2)
  have hsub (k : ℕ) : Summable (fun n : ℕ => a (2*n+k)) :=
    ha.comp_injective (show Function.Injective (fun n : ℕ => 2*n+k) from by
      intro i j h
      change 2*i+k = 2*j+k at h
      omega)
  have hd : Summable d := by
    first
    | exact ((hsub 0).sub ((hsub 1).mul_left (2 : ℂ))).add (hsub 2)
    | simpa [d, smul_eq_mul] using
        (((hsub 0).sub ((hsub 1).const_smul (2 : ℂ))).add (hsub 2))
  let P := fun n : ℕ => ∑ i ∈ Finset.range n, a i
  let Q := fun n : ℕ => ∑ i ∈ Finset.range n, d i
  have hP (n : ℕ) : P (n+1) = P n + a n := Finset.sum_range_succ _ _
  have hQ (n : ℕ) : Q (n+1) = Q n + d n := Finset.sum_range_succ _ _
  have hid (n : ℕ) :
      a 0 + Q n = 2 * P (2*n) - 4*c * P n + a (2*n) := by
    induction n with
    | zero => simp [P, Q]
    | succ n ih =>
      calc
        a 0 + Q (n+1) = (a 0 + Q n) + d n := by rw [hQ, add_assoc]
        _ = _ := by
          rw [ih, Nat.mul_succ, hP (2*n+1), hP (2*n), hP n]
          dsimp only [d]
          rw [he n]
          ring
  let L := ∑' n, a n
  have hp : Tendsto P atTop (𝓝 L) := ha.hasSum.tendsto_sum_nat
  have hq : Tendsto Q atTop (𝓝 (∑' n, d n)) := hd.hasSum.tendsto_sum_nat
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b, fun n hn => by
      change b ≤ 2*n
      omega⟩
  have hz : Tendsto a atTop (𝓝 0) := ha.tendsto_atTop_zero
  have hl : Tendsto (fun n => a 0 + Q n) atTop (𝓝 (a 0 + ∑' n, d n)) :=
    tendsto_const_nhds.add hq
  have hr : Tendsto (fun n => 2 * P (2*n) - 4*c * P n + a (2*n)) atTop
      (𝓝 (2*L - 4*c*L + 0)) :=
    (((hp.comp ht).const_mul 2).sub (hp.const_mul (4*c))).add (hz.comp ht)
  calc
    a 0 + (∑' n, d n) = 2*L - 4*c*L + 0 :=
      tendsto_nhds_unique (hl.congr' (Eventually.of_forall hid)) hr
    _ = 2 * (1 - 2*c) * L := by ring

/-- On the half-plane of absolute convergence, the second-difference series
with its endpoint correction is the eta factor times Mathlib's zeta function. -/
theorem accelerated_eta_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    (1 + ∑' j : ℕ,
      (↑(2*j+1) : ℂ) ^ (-s) - 2 * (↑(2*j+2) : ℂ) ^ (-s) +
        (↑(2*j+3) : ℂ) ^ (-s)) / 2 =
      (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  let b := fun n : ℕ => ((n : ℝ) : ℂ) ^ (-s)
  let a := fun n : ℕ => b (n+1)
  have hne : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hb₀ : b 0 = 0 := by simp [b, Complex.zero_cpow (neg_ne_zero.mpr hne)]
  have ha₀ : a 0 = 1 := by simp [a, b]
  have hR : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hR' : Summable (fun n : ℕ => (↑(n+1) : ℝ) ^ (-s.re)) :=
    (summable_nat_add_iff 1).2 hR
  have ha : Summable a := by
    apply Summable.of_norm_bounded hR'
    intro n
    change ‖((↑(n+1) : ℝ) : ℂ) ^ (-s)‖ ≤ (↑(n+1) : ℝ) ^ (-s.re)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < (↑(n+1) : ℝ) by positivity)]
    <;> exact le_rfl
  have hb : Summable b := (summable_nat_add_iff 1).1 ha
  have hshift : (∑' n, a n) = ∑' n, b n := by
    first
    | simpa [a, hb₀] using hb.sum_add_tsum_nat_add 1
    | simpa [a, hb₀] using hb.tsum_eq_zero_add.symm
  have hζ : (∑' n, a n) = riemannZeta s := by
    first
    | rw [hshift]
      have E : riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s := by
        first | exact zeta_eq_tsum_one_div_nat_cpow hs | exact?
      simpa only [b, Complex.ofReal_natCast, Complex.cpow_neg, one_div] using E.symm
    | have E : riemannZeta s = ∑' n : ℕ, 1 / (↑(n+1) : ℂ) ^ s := by
        first | exact zeta_eq_tsum_one_div_nat_cpow hs | exact?
      simpa only [a, b, Complex.ofReal_natCast, Complex.cpow_neg, one_div] using E.symm
  have expform (x : ℝ) (hx : 0 < x) :
      (x : ℂ) ^ (-s) = Complex.exp ((Real.log x : ℂ) * (-s)) := by
    have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    first
    | rw [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hx.le]
    | simp only [Complex.cpow_def, if_neg hn, ← Complex.ofReal_log hx.le]
  have he (n : ℕ) : a (2*n+1) = (2 : ℂ) ^ (-s) * a n := by
    let x : ℝ := ↑(n+1)
    have hx : 0 < x := by dsimp [x]; positivity
    have E : ((2*x : ℝ) : ℂ) ^ (-s) =
        ((2 : ℝ) : ℂ) ^ (-s) * (x : ℂ) ^ (-s) := by
      rw [expform (2*x) (mul_pos (by norm_num) hx), expform 2 (by norm_num),
        expform x hx, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne',
        Complex.ofReal_add, add_mul, Complex.exp_add]
    change ((↑(2*n+1+1) : ℝ) : ℂ) ^ (-s) =
      (2 : ℂ) ^ (-s) * ((↑(n+1) : ℝ) : ℂ) ^ (-s)
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    simpa [x] using E
  have H := accelerated_sum_of_scaling ha he
  rw [ha₀, hζ] at H
  simp only [a, b, Complex.ofReal_natCast] at H
  rw [H]
  ring

end EtaCrossings
```
