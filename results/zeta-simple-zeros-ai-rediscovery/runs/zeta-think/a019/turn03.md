```lean
namespace ShiftCauchy

open Filter Topology

private theorem short_mass_margin {C : ℝ}
    (hC : C = (3667 * Real.exp 4 - 37915) / 26136) :
    0 < C ∧ (1/12 : ℝ) < 1 - Real.log C / 2 := by
  have hl : (2718/1000 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have hu : Real.exp 1 < 27183/10000 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul] <;> norm_num
  have hl4 : (2718/1000 : ℝ)^4 ≤ Real.exp 4 := by
    rw [h4]; gcongr <;> linarith
  have hu4 : Real.exp 4 ≤ (27183/10000 : ℝ)^4 := by
    rw [h4]; gcongr <;> linarith
  have hp : 0 < C := by linarith only [hC, hl4]
  have hc : C < 25/4 := by linarith only [hC, hu4]
  have he : (25/4 : ℝ) < Real.exp (11/6) := by
    by_contra! hb
    have h₆ : Real.exp (11/6)^6 ≤ (25/4 : ℝ)^6 := by gcongr
    have h₁₁ : (2718/1000 : ℝ)^11 ≤ Real.exp 1 ^ 11 := by gcongr <;> linarith
    have hid : Real.exp (11/6)^6 = Real.exp 1 ^ 11 := by
      simp only [← Real.exp_nat_mul] <;> norm_num
    linarith only [h₆, h₁₁, hid, show (25/4 : ℝ)^6 < (2718/1000 : ℝ)^11 by norm_num]
  exact ⟨hp, by linarith only [(Real.log_lt_iff_lt_exp hp).mpr (hc.trans he)]⟩

set_option maxHeartbeats 1600000 in
theorem short_mollifier_main_term_certificate :
    let F : ℂ × ℂ → ℂ := fun p =>
      1 + (9/2 - (p.1 + p.2)/2 + (2/27)*p.1*p.2) *
        ((1 - Complex.exp (-(p.1 + p.2))) / (p.1 + p.2))
    let M := mixed (12/11) F (-2) (-2)
    M = (((3667 * Real.exp 4 - 37915) / 26136 : ℝ) : ℂ) ∧
      (1/12 : ℝ) < 1 - Real.log ‖M‖ / 2 := by
  let a : ℂ := 12/11
  let x : ℂ := -2
  let P (z w : ℂ) : ℂ := 9/2 - (z+w)/2 + (2/27)*z*w
  let U (z : ℂ) : ℂ := -(1/2) + (2/27)*z
  let H (t : ℂ) := (1 - Complex.exp (-t))/t
  let D (t : ℂ) := ((t+1)*Complex.exp (-t) - 1)/t^2
  let D₂ (t : ℂ) := (2 - (t^2 + 2*t + 2)*Complex.exp (-t))/t^3
  let F (p : ℂ × ℂ) := 1 + P p.1 p.2 * H (p.1+p.2)
  let G (z : ℂ) := affine a (fun w => F (z,w)) x
  let V (z : ℂ) := 1 + P z x * H (x+z) +
    a * (U z * H (x+z) + P z x * D (x+z))
  let C : ℝ := (3667 * Real.exp 4 - 37915)/26136
  change G x + a * deriv G x = (C : ℂ) ∧
    (1/12 : ℝ) < 1 - Real.log ‖G x + a * deriv G x‖ / 2
  have de (t : ℂ) :
      HasDerivAt (fun y : ℂ => Complex.exp (-y)) (-Complex.exp (-t)) t := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have dh (t : ℂ) (ht : t ≠ 0) : HasDerivAt H (D t) t := by
    convert (((hasDerivAt_const t (1 : ℂ)).sub (de t)).div (hasDerivAt_id t) ht)
      using 1 <;> first | rfl | (dsimp [H, D] <;> field_simp [ht] <;> ring)
  have dd (t : ℂ) (ht : t ≠ 0) : HasDerivAt D (D₂ t) t := by
    have hn := (((hasDerivAt_id t).add_const 1).mul (de t)).sub_const 1
    convert hn.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht) using 1 <;>
      first | rfl | (dsimp [D, D₂] <;> field_simp [ht] <;> ring)
  have ds (z w : ℂ) : HasDerivAt (fun y : ℂ => z+y) 1 w := by
    simpa only [Pi.add_def, id_eq, zero_add] using
      (hasDerivAt_const w z).add (hasDerivAt_id w)
  have dp (z w : ℂ) : HasDerivAt (P z) (U z) w := by
    convert (((hasDerivAt_const w (9/2 : ℂ)).sub ((ds z w).div_const 2)).add
      ((hasDerivAt_id w).const_mul ((2/27 : ℂ)*z))) using 1 <;>
      first | rfl | (dsimp [P, U] <;> ring)
  have dp' (z w : ℂ) : HasDerivAt (fun t => P t w) (U w) z := by
    have he : (fun t => P t w) = P w := by funext t; dsimp [P]; ring
    rw [he]
    exact dp w z
  have du (z : ℂ) : HasDerivAt U (2/27) z := by
    simpa only [U, Pi.add_def, id_eq, mul_one, zero_add] using
      (hasDerivAt_const z (-(1/2 : ℂ))).add ((hasDerivAt_id z).const_mul (2/27 : ℂ))
  have hev : G =ᶠ[𝓝 x] V := by
    have hn : ∀ᶠ z in 𝓝 x, z ∈ ({2} : Set ℂ)ᶜ :=
      isClosed_singleton.isOpen_compl.mem_nhds (by norm_num [x])
    filter_upwards [hn] with z hz
    change z ≠ 2 at hz
    have ht : z+x ≠ 0 := by simpa only [x, ← sub_eq_add_neg] using sub_ne_zero.mpr hz
    have hH : HasDerivAt (fun w => H (z+w)) (D (z+x)) x := by
      simpa only [Function.comp_def, mul_one] using (dh (z+x) ht).comp x (ds z x)
    have hF : HasDerivAt (fun w => F (z,w))
        (U z * H (z+x) + P z x * D (z+x)) x := by
      have raw := (hasDerivAt_const x (1 : ℂ)).add ((dp z x).mul hH)
      simp only [Pi.add_def, Pi.mul_def, zero_add] at raw
      convert raw using 1 <;> first | rfl | ring
    change F (z,x) + a * deriv (fun w => F (z,w)) x = V z
    rw [hF.deriv]
    exact congrArg (fun t : ℂ => 1 + P z x * H t +
      a * (U z * H t + P z x * D t)) (add_comm z x)
  have hx : x+x ≠ 0 := by norm_num [x]
  have hH : HasDerivAt (fun t => H (x+t)) (D (x+x)) x := by
    simpa only [Function.comp_def, mul_one] using (dh (x+x) hx).comp x (ds x x)
  have hD : HasDerivAt (fun t => D (x+t)) (D₂ (x+x)) x := by
    simpa only [Function.comp_def, mul_one] using (dd (x+x) hx).comp x (ds x x)
  have hV : HasDerivAt V
      (U x * H (x+x) + P x x * D (x+x) +
        a * (((2/27) * H (x+x) + U x * D (x+x)) +
          (U x * D (x+x) + P x x * D₂ (x+x)))) x := by
    have raw := ((hasDerivAt_const x (1 : ℂ)).add ((dp' x x).mul hH)).add
      ((((du x).mul hH).add ((dp' x x).mul hD)).const_mul a)
    simp only [Pi.add_def, Pi.mul_def, zero_add] at raw
    convert raw using 1 <;> first | rfl | ring
  have hm : G x + a * deriv G x = (C : ℂ) := by
    calc
      _ = (3667 * Complex.exp 4 - 37915)/26136 := by
        rw [hev.eq_of_nhds, hev.deriv.eq_of_nhds, hV.deriv]
        dsimp [V, P, U, H, D, D₂, x, a]
        norm_num <;> ring
      _ = (C : ℂ) := by simp [C, Complex.ofReal_exp]
  obtain ⟨hp, hmarg⟩ := short_mass_margin (C := C) rfl
  have hn : ‖(C : ℂ)‖ = C := by simp [Real.norm_eq_abs, abs_of_pos hp]
  exact ⟨hm, by rwa [hm, hn]⟩

end ShiftCauchy
```
