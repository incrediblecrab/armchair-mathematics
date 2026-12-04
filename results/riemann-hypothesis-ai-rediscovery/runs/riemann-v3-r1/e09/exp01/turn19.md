```lean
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
```
