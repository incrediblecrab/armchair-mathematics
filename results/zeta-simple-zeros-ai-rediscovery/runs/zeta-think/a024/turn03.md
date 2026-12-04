```lean
namespace MollifierOffDiagonal

open Set MeasureTheory Complex

noncomputable section

private theorem log_mean_lower {u : ℝ} (hu : 1 ≤ u) :
    2 * (u - 1) ≤ (u + 1) * Real.log u := by
  rcases hu.eq_or_lt with he | hu
  · rw [← he]
    simp
  let f := fun x : ℝ => (x + 1) * Real.log x - 2 * (x - 1)
  let d := fun x : ℝ => Real.log x + (x + 1) * x⁻¹ - 2
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (d x) x := by
    convert ((((hasDerivAt_id x).add_const 1).mul (Real.hasDerivAt_log hx.ne')).sub
      (((hasDerivAt_id x).sub_const 1).const_mul 2)) using 1 <;>
      first | rfl | (dsimp [f, d]; ring)
  obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope f d hu
    (fun x hx => (hd x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (zero_lt_one.trans hx.1))
  have hx₀ : 0 < x := zero_lt_one.trans hx.1
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx₀)
  rw [Real.log_inv] at hl
  have hdx : 0 ≤ d x := by
    dsimp [d]
    rw [add_mul, mul_inv_cancel₀ hx₀.ne', one_mul]
    linarith
  have hm := mul_nonneg hdx (sub_nonneg.mpr hu.le)
  rw [(eq_div_iff (sub_ne_zero.mpr hu.ne')).mp hs,
    show f 1 = 0 by simp [f], sub_zero] at hm
  exact sub_nonneg.mp hm

private theorem log_gap {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    1 / (Real.log x - Real.log y)^2 ≤ 1/4 + x*y/(x-y)^2 := by
  have hx := hy.trans hyx
  have h := log_mean_lower (u := x/y) ((le_div_iff₀ hy).mpr (by linarith))
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hg : 2*(x-y) ≤ (x+y)*(Real.log x - Real.log y) := by
    calc
      _ = (2*(x/y-1))*y := by field_simp [hy.ne'] <;> ring
      _ ≤ ((x/y+1)*(Real.log x - Real.log y))*y :=
        mul_le_mul_of_nonneg_right h hy.le
      _ = _ := by field_simp [hy.ne'] <;> ring
  have hs := mul_self_le_mul_self (by linarith : 0 ≤ 2*(x-y)) hg
  have hl := sub_pos.mpr (Real.log_lt_log hy hyx)
  rw [show 1/4 + x*y/(x-y)^2 = (x+y)^2/(4*(x-y)^2) by
    field_simp [sub_ne_zero.mpr hyx.ne'] <;> ring]
  apply (div_le_div_iff₀ (sq_pos_of_pos hl)
    (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hyx)))).mpr
  nlinarith only [hs]

private theorem reciprocal_step {d : ℝ} (hd : 1 ≤ d) :
    1/d^2 ≤ 2/d - 2/(d+1) := by
  have hp : 0 < d := by linarith
  have hp' : 0 < d+1 := by linarith
  calc
    _ ≤ 2/(d*(d+1)) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos hp hp')).mpr
      nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hd)]
    _ = _ := by field_simp [hp.ne', hp'.ne'] <;> ring

private theorem distance_row (q N : ℕ) :
    (∑ r ∈ Finset.range N, 1/((q : ℝ)-(r : ℝ))^2) ≤ 4 := by
  let B (n : ℕ) : ℝ :=
    if n ≤ q then 2/((q : ℝ)-(n : ℝ)+1) else 4-2/((n : ℝ)-(q : ℝ))
  have h (n : ℕ) : (∑ r ∈ Finset.range n, 1/((q : ℝ)-(r : ℝ))^2) ≤ B n := by
    induction n with
    | zero => simp [B] <;> positivity
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add ih (le_refl _)).trans ?_
      rcases lt_trichotomy n q with hn | he | hn
      · have hh : (n : ℝ)+1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
        have hs := reciprocal_step (show 1 ≤ (q : ℝ)-(n : ℝ) by linarith)
        simp only [B, if_pos hn.le, if_pos (Nat.succ_le_of_lt hn), Nat.cast_succ]
        rw [show (q : ℝ)-((n : ℝ)+1)+1 = (q : ℝ)-(n : ℝ) by ring]
        linarith only [hs]
      · subst n
        norm_num [B, show ¬ q+1 ≤ q by omega, show (q : ℝ)+1-(q : ℝ) = 1 by ring]
      · have hh : (q : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
        have hs := reciprocal_step (show 1 ≤ (n : ℝ)-(q : ℝ) by linarith)
        simp only [B, if_neg (not_le.mpr hn), if_neg (show ¬ n.succ ≤ q by omega),
          Nat.cast_succ]
        rw [show ((q : ℝ)-(n : ℝ))^2 = ((n : ℝ)-(q : ℝ))^2 by ring,
          show (n : ℝ)+1-(q : ℝ) = ((n : ℝ)-(q : ℝ))+1 by ring]
        linarith only [hs]
  apply (h N).trans
  by_cases hn : N ≤ q
  · simp only [B, if_pos hn]
    have hh : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ (by linarith : 0 < (q : ℝ)-(N : ℝ)+1)).mpr
    linarith
  · simp only [B, if_neg hn]
    have hh : (q : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_not_ge hn
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hh.le)]

private def K (P q r : ℕ) : ℝ :=
  if q ≠ r ∧ q*r ≤ P then 1/(Real.log q - Real.log r)^2 else 0

private theorem K_symm (P q r : ℕ) : K P q r = K P r q := by
  have he : (q ≠ r ∧ q*r ≤ P) ↔ (r ≠ q ∧ r*q ≤ P) := by
    rw [Nat.mul_comm q r, ne_comm]
  by_cases h : q ≠ r ∧ q*r ≤ P
  · simp only [K, if_pos h, if_pos (he.mp h)]
    rw [show (Real.log q - Real.log r)^2 = (Real.log r - Real.log q)^2 by ring]
  · simp only [K, if_neg h, if_neg (fun h' => h (he.mpr h'))]

private theorem K_row (P q : ℕ) (hq : 0 < q) :
    (∑ r ∈ Finset.Icc 1 P, K P q r) ≤ (17/4 : ℝ)*P := by
  have hd : (∑ r ∈ Finset.Icc 1 P, 1/((q : ℝ)-(r : ℝ))^2) ≤ 4 := by
    apply le_trans _ (distance_row q (P+1))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
    · intro r _ _
      positivity
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 P, (1/4 + (P : ℝ)*(1/((q : ℝ)-(r : ℝ))^2)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr₀ : 0 < r := (Finset.mem_Icc.mp hr).1
      unfold K
      split_ifs with h
      · have hp : (q : ℝ)*(r : ℝ) ≤ (P : ℝ) := by exact_mod_cast h.2
        have hg : 1/(Real.log q - Real.log r)^2 ≤
            1/4 + (q : ℝ)*(r : ℝ)/((q : ℝ)-(r : ℝ))^2 := by
          rcases lt_or_gt_of_ne h.1 with hlt | hgt
          · rw [show (Real.log q - Real.log r)^2 = (Real.log r - Real.log q)^2 by ring,
              show ((q : ℝ)-(r : ℝ))^2 = ((r : ℝ)-(q : ℝ))^2 by ring,
              mul_comm (q : ℝ) (r : ℝ)]
            exact log_gap (by exact_mod_cast hq) (by exact_mod_cast hlt)
          · exact log_gap (by exact_mod_cast hr₀) (by exact_mod_cast hgt)
        refine hg.trans (add_le_add (le_refl (1/4 : ℝ)) ?_)
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (sq_nonneg ((q : ℝ)-(r : ℝ))))
      · positivity
    _ = (P : ℝ)/4 + (P : ℝ)*(∑ r ∈ Finset.Icc 1 P, 1/((q : ℝ)-(r : ℝ))^2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P)]

private theorem oscillatory_bound {U V freq : ℝ} (hUV : U ≤ V) (hfreq : freq ≠ 0)
    (w d e : ℝ → ℂ)
    (hw : ∀ t ∈ Icc U V, HasDerivAt w (d t) t)
    (hd : ∀ t ∈ Icc U V, HasDerivAt d (e t) t)
    (he : ContinuousOn e (Icc U V))
    (hwU : w U = 0) (hwV : w V = 0) (hdU : d U = 0) (hdV : d V = 0) :
    ‖∫ t in U..V, w t * Complex.exp ((t : ℂ)*((freq : ℂ)*I))‖ ≤
      (∫ t in U..V, ‖e t‖)/freq^2 := by
  let s : ℂ := (freq : ℂ)*I
  let E := fun t : ℝ => Complex.exp ((t : ℂ)*s)
  have hs : s*s = -((freq^2 : ℝ) : ℂ) := by
    calc
      _ = ((freq : ℂ)*(freq : ℂ))*(I*I) := by dsimp [s]; ring
      _ = _ := by simp [pow_two]
  have hE (t : ℝ) : HasDerivAt E (E t * s) t := by
    have hi : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      first
      | exact Complex.ofRealCLM.hasDerivAt
      | simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
      | simpa using (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ)*s) s t := by
      simpa using hi.mul_const s
    first
    | simpa [E] using hlin.cexp
    | simpa [E, Function.comp_def, mul_comm] using
        (Complex.hasDerivAt_exp ((t : ℂ)*s)).comp_ofReal t hlin
    | simpa [E, Function.comp_def, mul_comm] using
        (((Complex.hasDerivAt_exp ((t : ℂ)*s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
          t hlin)
  have hnorm (t : ℝ) : ‖E t‖ = 1 := by
    simp [E, s, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  let F := fun t => (d t - s*w t)*E t
  have hF (t : ℝ) (ht : t ∈ Icc U V) :
      HasDerivAt F (e t * E t + ((freq^2 : ℝ) : ℂ)*(w t * E t)) t := by
    have hh := ((hd t ht).sub ((hw t ht).const_mul s)).mul (hE t)
    change HasDerivAt F
      ((e t - s*d t)*E t + (d t - s*w t)*(E t*s)) t at hh
    have hc : (e t - s*d t)*E t + (d t - s*w t)*(E t*s) =
        e t * E t + ((freq^2 : ℝ) : ℂ)*(w t * E t) := by
      calc
        _ = e t * E t - (s*s)*(w t * E t) := by ring
        _ = _ := by rw [hs] <;> ring
    exact hc ▸ hh
  have hcE : ContinuousOn E (uIcc U V) :=
    fun t _ => (hE t).continuousAt.continuousWithinAt
  have hcw : ContinuousOn w (uIcc U V) := by
    rw [uIcc_of_le hUV]
    exact fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hce : ContinuousOn e (uIcc U V) := by rwa [uIcc_of_le hUV]
  have hi₁ : IntervalIntegrable (fun t => e t * E t) volume U V :=
    (hce.mul hcE).intervalIntegrable
  have hcc : ContinuousOn (fun _ : ℝ => ((freq^2 : ℝ) : ℂ)) (uIcc U V) :=
    continuousOn_const
  have hi₂ : IntervalIntegrable (fun t => ((freq^2 : ℝ) : ℂ)*(w t * E t)) volume U V :=
    (hcc.mul (hcw.mul hcE)).intervalIntegrable
  have hFTC : (∫ t in U..V, e t * E t + ((freq^2 : ℝ) : ℂ)*(w t * E t)) = F V - F U :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hF t (by simpa only [uIcc_of_le hUV] using ht)) (hi₁.add hi₂)
  rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul] at hFTC
  have hz : (∫ t in U..V, e t * E t) +
      ((freq^2 : ℝ) : ℂ)*(∫ t in U..V, w t * E t) = 0 := by
    simpa [F, hwU, hwV, hdU, hdV] using hFTC
  have heq : ((freq^2 : ℝ) : ℂ)*(∫ t in U..V, w t * E t) = -(∫ t in U..V, e t * E t) := by
    linear_combination hz
  have hn : freq^2 * ‖∫ t in U..V, w t * E t‖ = ‖∫ t in U..V, e t * E t‖ := by
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg freq)] using
      congrArg (fun z : ℂ => ‖z‖) heq
  change ‖∫ t in U..V, w t * E t‖ ≤ _
  apply (le_div_iff₀ (by first | exact sq_pos_of_ne_zero hfreq | positivity : 0 < freq^2)).mpr
  rw [mul_comm _ (freq^2), hn]
  calc
    _ ≤ ∫ t in U..V, ‖e t * E t‖ := intervalIntegral.norm_integral_le_integral_norm hUV
    _ = _ := by simp only [norm_mul, hnorm, mul_one]

/-- The weights may depend on both indices; only their individual curvature
integrals enter the product-cutoff estimate. -/
theorem smoothed_product_offDiagonal {U V H : ℝ} (hUV : U ≤ V) (hH : 0 ≤ H)
    (P : ℕ) (A B : ℕ → ℝ) (w d e : ℕ → ℕ → ℝ → ℂ)
    (hW : ∀ q ∈ Finset.Icc 1 P, ∀ r ∈ Finset.Icc 1 P, q ≠ r → q*r ≤ P →
      (∀ t ∈ Icc U V, HasDerivAt (w q r) (d q r t) t) ∧
      (∀ t ∈ Icc U V, HasDerivAt (d q r) (e q r t) t) ∧
      ContinuousOn (e q r) (Icc U V) ∧
      w q r U = 0 ∧ w q r V = 0 ∧ d q r U = 0 ∧ d q r V = 0 ∧
      (∫ t in U..V, ‖e q r t‖) ≤ H * |A q| * |B r|) :
    (∑ q ∈ Finset.Icc 1 P, ∑ r ∈ Finset.Icc 1 P,
      if q ≠ r ∧ q*r ≤ P then
        ‖∫ t in U..V, w q r t * Complex.exp
          ((t : ℂ)*(((Real.log q - Real.log r : ℝ) : ℂ)*I))‖ else 0) ≤
      (17/8 : ℝ)*H*P*((∑ q ∈ Finset.Icc 1 P, (A q)^2) +
        ∑ r ∈ Finset.Icc 1 P, (B r)^2) := by
  classical
  let S := Finset.Icc 1 P
  let C : ℝ := (17/4)*P
  let Z (q r : ℕ) := if q ≠ r ∧ q*r ≤ P then
    ‖∫ t in U..V, w q r t * Complex.exp
      ((t : ℂ)*(((Real.log q - Real.log r : ℝ) : ℂ)*I))‖ else 0
  change (∑ q ∈ S, ∑ r ∈ S, Z q r) ≤
    (17/8 : ℝ)*H*P*((∑ q ∈ S, (A q)^2) + ∑ r ∈ S, (B r)^2)
  have mass (f : ℕ → ℝ) :
      (∑ q ∈ S, ∑ r ∈ S, K P q r * (f q)^2) ≤ C * ∑ q ∈ S, (f q)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (K_row P q (Finset.mem_Icc.mp hq).1) (sq_nonneg _)
  have mass' : (∑ q ∈ S, ∑ r ∈ S, K P q r * (B r)^2) ≤ C * ∑ r ∈ S, (B r)^2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ r ∈ S, ∑ q ∈ S, K P r q * (B r)^2 := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro q _
        rw [K_symm P q r]
      _ ≤ _ := mass B
  have point (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ S) :
      2 * Z q r ≤ H * (K P q r * (A q)^2 + K P q r * (B r)^2) := by
    by_cases h : q ≠ r ∧ q*r ≤ P
    · obtain ⟨hw, hd, he, hwU, hwV, hdU, hdV, hL⟩ := hW q hq r hr h.1 h.2
      have hq₀ : 0 < q := (Finset.mem_Icc.mp hq).1
      have hr₀ : 0 < r := (Finset.mem_Icc.mp hr).1
      have hfreq : Real.log q - Real.log r ≠ 0 := by
        apply sub_ne_zero.mpr
        rcases lt_or_gt_of_ne h.1 with hh | hh
        · exact (Real.log_lt_log (by exact_mod_cast hq₀) (by exact_mod_cast hh)).ne
        · exact (Real.log_lt_log (by exact_mod_cast hr₀) (by exact_mod_cast hh)).ne'
      have hi := oscillatory_bound hUV hfreq _ _ _ hw hd he hwU hwV hdU hdV
      have hk : 0 ≤ K P q r := by rw [K, if_pos h]; positivity
      have hz : Z q r ≤ H * (K P q r * (|A q| * |B r|)) := by
        simp only [Z, if_pos h]
        calc
          _ ≤ (H * |A q| * |B r|) / (Real.log q - Real.log r)^2 :=
            hi.trans (div_le_div_of_nonneg_right hL (sq_nonneg _))
          _ = _ := by rw [K, if_pos h]; ring
      have hsq : 2 * (|A q| * |B r|) ≤ (A q)^2 + (B r)^2 := by
        nlinarith only [sq_nonneg (|A q| - |B r|), sq_abs (A q), sq_abs (B r)]
      calc
        2 * Z q r ≤ 2 * (H * (K P q r * (|A q| * |B r|))) :=
          mul_le_mul_of_nonneg_left hz (by norm_num)
        _ = (H * K P q r) * (2 * (|A q| * |B r|)) := by ring
        _ ≤ (H * K P q r) * ((A q)^2 + (B r)^2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hH hk)
        _ = _ := by ring
    · simp [Z, K, h]
  have htotal : 2 * (∑ q ∈ S, ∑ r ∈ S, Z q r) ≤
      H * (C * (∑ q ∈ S, (A q)^2) + C * (∑ r ∈ S, (B r)^2)) := by
    calc
      _ = ∑ q ∈ S, ∑ r ∈ S, 2 * Z q r := by simp only [Finset.mul_sum]
      _ ≤ ∑ q ∈ S, ∑ r ∈ S, H * (K P q r * (A q)^2 + K P q r * (B r)^2) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => point q hq r hr
      _ = H * ((∑ q ∈ S, ∑ r ∈ S, K P q r * (A q)^2) +
          ∑ q ∈ S, ∑ r ∈ S, K P q r * (B r)^2) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mass A) mass') hH
  dsimp only [C] at htotal
  linarith only [htotal]

end

end MollifierOffDiagonal
```
