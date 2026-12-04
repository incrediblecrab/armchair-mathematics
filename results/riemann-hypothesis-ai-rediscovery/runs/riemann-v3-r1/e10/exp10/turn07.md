```lean
open Polynomial Filter
open scoped ComplexConjugate BigOperators Topology

noncomputable def foldedLocalQuad (z : ℂ) : ℝ[X] :=
  X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)

theorem foldedLocalQuad_eval (z w : ℂ) :
    aeval w (foldedLocalQuad z) = (w - z) * (w - conj z) := by
  simp only [foldedLocalQuad, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  change w^2 - (↑(2 : ℝ) : ℂ) * (↑z.re : ℂ) * w + (↑(Complex.normSq z) : ℂ) = _
  have h : (↑(2 : ℝ) : ℂ) * (↑z.re : ℂ) = z + conj z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [h, ← Complex.mul_conj]
  ring

theorem folded_local_annihilator (T : Finset ℂ) (u : ℂ)
    (huT : ∀ z ∈ T, u ≠ z ∧ u ≠ conj z) :
    ∃ B : ℝ[X], (∀ z ∈ T, aeval z B = 0) ∧ aeval u B ≠ 0 := by
  classical
  let B : ℝ[X] := ∏ z ∈ T, foldedLocalQuad z
  have he (w : ℂ) : aeval w B = ∏ z ∈ T, (w - z) * (w - conj z) := by
    simp [B, foldedLocalQuad_eval]
  refine ⟨B, ?_, ?_⟩
  · intro z hz
    rw [he]
    exact Finset.prod_eq_zero hz (by simp)
  · rw [he]
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    exact mul_ne_zero (sub_ne_zero.mpr (huT z hz).1) (sub_ne_zero.mpr (huT z hz).2)

theorem folded_local_prescribed_filter (T : Finset ℂ) (u b : ℂ)
    (hu : u.im ≠ 0) (huT : ∀ z ∈ T, u ≠ z ∧ u ≠ conj z) :
    ∃ p : ℝ[X], (∀ z ∈ T, aeval z p = 0) ∧ aeval u p = b := by
  obtain ⟨B, hB, hBu⟩ := folded_local_annihilator T u huT
  let c := b / aeval u B
  let β := c.im / u.im
  let α := c.re - β * u.re
  let L : ℝ[X] := C α + C β * X
  have hL : aeval u L = c := by
    simp only [L, map_add, map_mul, aeval_C, aeval_X]
    change (↑α : ℂ) + (↑β : ℂ) * u = c
    apply Complex.ext
    · simp [α, Complex.add_re, Complex.mul_re]
    · simp [β, Complex.add_im, Complex.mul_im, hu]
  refine ⟨L * B, fun z hz => by rw [map_mul, hB z hz, mul_zero], ?_⟩
  rw [map_mul, hL]
  exact div_mul_cancel₀ _ hBu

noncomputable def foldedLocalLin (p : ℝ[X]) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ p.support, (p.coeff i : ℂ) * a (k+i)

theorem folded_local_expansion (p : ℝ[X]) (T : Finset ℂ) (d : ℂ → ℂ)
    (m e : ℕ → ℂ) (hm : ∀ k, m k = (∑ z ∈ T, d z * z^(k+1)) + e k) (k : ℕ) :
    foldedLocalLin p m k =
      (∑ z ∈ T, (d z * z^(k+1)) * aeval z p) + foldedLocalLin p e k := by
  classical
  unfold foldedLocalLin
  simp_rw [hm, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  have he : aeval z p = ∑ i ∈ p.support, (p.coeff i : ℂ) * z^i := by
    rw [aeval_def, eval₂_eq_sum]
    rfl
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k+i+1 = (k+1)+i by omega, pow_add z (k+1) i]
  ring

theorem folded_local_filtered_bound (p : ℝ[X]) (e : ℕ → ℂ) {M q : ℝ}
    (hM : 0 ≤ M) (hq : 0 ≤ q) (he : ∀ k, ‖e k‖ ≤ M*q^k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖foldedLocalLin p e k‖ ≤ C*q^k := by
  let C := ∑ i ∈ p.support, ‖(p.coeff i : ℂ)‖ * (M*q^i)
  refine ⟨C, Finset.sum_nonneg (fun i _ => by positivity), fun k => ?_⟩
  unfold foldedLocalLin
  apply (norm_sum_le _ _).trans
  dsimp only [C]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  calc
    _ ≤ ‖(p.coeff i : ℂ)‖ * (M*q^(k+i)) :=
      mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)
    _ = _ := by rw [pow_add]; ring

theorem folded_local_error_small {u d : ℂ} {q : ℝ}
    (hd : d ≠ 0) (hq : 0 ≤ q) (hqu : q < ‖u‖) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * q^(2*n) < ‖d * u^(2*n+1)‖ / 4 := by
  have hu : 0 < ‖u‖ := hq.trans_lt hqu
  have hr := div_nonneg hq hu.le
  have hr' := (div_lt_one hu).2 hqu
  have hr2 : (q / ‖u‖)^2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1 + q / ‖u‖ by linarith)]
  have hlim : Tendsto (fun n : ℕ => C * ((q / ‖u‖)^2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hr2)
  have hδ : 0 < ‖d‖ * ‖u‖ / 4 :=
    div_pos (mul_pos (norm_pos_iff.mpr hd) hu) (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop, C * ((q / ‖u‖)^2)^n < ‖d‖ * ‖u‖ / 4 :=
    hlim.eventually (Iio_mem_nhds hδ)
  filter_upwards [hev] with n hn
  rw [← pow_mul, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hu _)] at hn
  rw [norm_mul, norm_pow, pow_succ]
  linarith only [hn]

theorem folded_local_four_tests_impossible (z : ℂ)
    (h₁ : -(‖z‖ / 4) < (z * (1 : ℂ)^2).re)
    (h₂ : -(‖z‖ / 4) < (z * Complex.I^2).re)
    (h₃ : -(‖z‖ / 4) < (z * (1 + Complex.I)^2).re)
    (h₄ : -(‖z‖ / 4) < (z * (1 - Complex.I)^2).re) : False := by
  simp only [one_pow, mul_one] at h₁
  rw [Complex.I_sq, mul_neg_one, Complex.neg_re] at h₂
  have hp : (z * (1 + Complex.I)^2).re = -2 * z.im := by
    norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring
  have hm : (z * (1 - Complex.I)^2).re = 2 * z.im := by
    norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring
  rw [hp] at h₃
  rw [hm] at h₄
  have hre : |z.re| < ‖z‖ / 4 := abs_lt.mpr ⟨h₁, by linarith only [h₂]⟩
  have him : |z.im| < ‖z‖ / 8 := abs_lt.mpr ⟨by linarith only [h₄], by linarith only [h₃]⟩
  linarith only [hre, him, Complex.norm_le_abs_re_add_abs_im z, norm_nonneg z]

theorem folded_local_pair_obstruction {d u : ℂ} {q : ℝ}
    (hd : d ≠ 0) (hq : 0 ≤ q) (hqu : q < ‖u‖)
    (h : ∀ b : ℂ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      0 ≤ (d * u^(2*n+1) * b^2).re + C * q^(2*n)) : False := by
  have ht (b : ℂ) : ∀ᶠ n : ℕ in atTop,
      -(‖d * u^(2*n+1)‖ / 4) < (d * u^(2*n+1) * b^2).re := by
    obtain ⟨C, hC⟩ := h b
    filter_upwards [hC, folded_local_error_small hd hq hqu C] with n hn hs
    linarith only [hn, hs]
  have bad : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [ht 1, ht Complex.I, ht (1+Complex.I), ht (1-Complex.I)]
      with n h₁ h₂ h₃ h₄
    exact folded_local_four_tests_impossible _ h₁ h₂ h₃ h₄
  exact bad.exists.elim (fun _ hfalse => hfalse)

theorem folded_local_negative_axis_obstruction {d x q C : ℝ}
    (hd : 0 < d) (hx : x < 0) (hq : 0 ≤ q) (hqx : q < |x|)
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ d * x^(2*n+1) + C * q^(2*n)) : False := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hqx' : q < ‖(x : ℂ)‖ := by simpa [Real.norm_eq_abs] using hqx
  have bad : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [h, folded_local_error_small hd' hq hqx' C] with n hn he
    have hneg : d * x^(2*n+1) ≤ 0 := by
      rw [pow_succ, pow_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hd.le
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg _) n) hx.le)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos hneg] at he
    linarith only [hn, he, hneg]
  exact bad.exists.elim (fun _ hfalse => hfalse)

def FoldedLocalPositive (m : ℕ → ℝ) : Prop :=
  ∀ p : ℝ[X], ∀ᶠ n : ℕ in atTop,
    0 ≤ ∑ i ∈ (p^2).support, (p^2).coeff i * m (2*n+i)

def FoldedLocalPole (m : ℕ → ℝ) (u : ℂ) : Prop :=
  ∃ (T : Finset ℂ) (d : ℂ → ℝ) (e : ℕ → ℂ) (M q : ℝ),
    (∀ z ∈ T, u ≠ z ∧ u ≠ conj z) ∧ 0 < d u ∧ 0 ≤ M ∧ 0 ≤ q ∧ q < ‖u‖ ∧
    (∀ k, ‖e k‖ ≤ M*q^k) ∧
    ∀ k, m k = ((∑ z ∈ insert u T, (d z : ℂ) * z^(k+1)) + e k).re

set_option maxHeartbeats 3000000 in
theorem folded_local_pole_location {m : ℕ → ℝ} {u : ℂ}
    (hpos : FoldedLocalPositive m) (hpole : FoldedLocalPole m u) :
    ∃ x : ℝ, 0 < x ∧ u = (x : ℂ) := by
  classical
  obtain ⟨T, d, e, M, q, hsep, hd, hM, hq, hqu, he, hm⟩ := hpole
  have huT : u ∉ T := fun hu => (hsep u hu).1 rfl
  let A (k : ℕ) := (∑ z ∈ insert u T, (d z : ℂ) * z^(k+1)) + e k
  have hA (k : ℕ) : (A k).re = m k := (hm k).symm
  have test (p : ℝ[X]) (hp : ∀ z ∈ T, aeval z p = 0) :
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        0 ≤ ((d u : ℂ) * u^(2*n+1) * (aeval u p)^2).re + C*q^(2*n) := by
    have hcollapse (k : ℕ) : foldedLocalLin (p^2) A k =
        (d u : ℂ) * u^(k+1) * (aeval u p)^2 + foldedLocalLin (p^2) e k := by
      rw [folded_local_expansion (p^2) (insert u T) (fun z => (d z : ℂ)) A e
        (fun _ => rfl), Finset.sum_insert huT]
      simp only [map_pow]
      have hzero : (∑ z ∈ T, (d z : ℂ) * z^(k+1) * (aeval z p)^2) = 0 :=
        Finset.sum_eq_zero fun z hz => by simp [hp z hz]
      rw [hzero, add_zero]
    have hreal (k : ℕ) : (foldedLocalLin (p^2) A k).re =
        ∑ i ∈ (p^2).support, (p^2).coeff i * m (k+i) := by
      simp only [foldedLocalLin, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hA]
    obtain ⟨C, _, hC⟩ := folded_local_filtered_bound (p^2) e hM hq he
    refine ⟨C, ?_⟩
    filter_upwards [hpos p] with n hn
    have hv : 0 ≤ (foldedLocalLin (p^2) A (2*n)).re := (hreal (2*n)).symm ▸ hn
    rw [hcollapse (2*n), Complex.add_re] at hv
    have herr : (foldedLocalLin (p^2) e (2*n)).re ≤ C*q^(2*n) :=
      (Complex.re_le_norm (foldedLocalLin (p^2) e (2*n))).trans (hC (2*n))
    exact hv.trans (add_le_add le_rfl herr)
  have him : u.im = 0 := by
    by_contra hn
    apply folded_local_pair_obstruction (u := u) (d := (d u : ℂ))
      (by exact_mod_cast hd.ne') hq hqu
    intro b
    obtain ⟨p, hp, hb⟩ := folded_local_prescribed_filter T u b hn hsep
    simpa only [hb] using test p hp
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, u = (x : ℂ) :=
    ⟨u.re, Complex.ext (by simp) (by simpa using him)⟩
  refine ⟨x, ?_, rfl⟩
  have hqx : q < |x| := by simpa [Real.norm_eq_abs] using hqu
  have hx0 : x ≠ 0 := abs_pos.mp (hq.trans_lt hqx)
  by_contra! hn
  obtain ⟨B, hB, hBu⟩ := folded_local_annihilator T (x : ℂ) hsep
  let t := ∑ i ∈ B.support, B.coeff i * x^i
  have hBe : aeval (x : ℂ) B = (t : ℂ) := by
    rw [aeval_def, eval₂_eq_sum]
    change (∑ i ∈ B.support, (B.coeff i : ℂ) * (x : ℂ)^i) = (t : ℂ)
    dsimp only [t]
    push_cast <;> rfl
  have ht : t ≠ 0 := fun h => hBu (by simp [hBe, h])
  obtain ⟨C, hC⟩ := test B hB
  apply folded_local_negative_axis_obstruction (d := d (x : ℂ) * t^2) (C := C)
    (mul_pos hd (sq_pos_of_ne_zero ht)) (lt_of_le_of_ne hn hx0) hq hqx
  filter_upwards [hC] with n hn'
  simp only [hBe, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hn'
  linarith only [hn']

theorem P_of_folded_local_positivity (m : ℕ → ℝ) (hpos : FoldedLocalPositive m)
    (hlocal : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s = 0 →
      FoldedLocalPole m ((-(s - 1 / 2)^2)⁻¹)) : P := by
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  obtain ⟨x, hx, he⟩ := folded_local_pole_location hpos (hlocal s hl hu hz)
  have h := congrArg (fun z : ℂ => z⁻¹) he
  simp only [inv_inv, ← Complex.ofReal_inv] at h
  let w : ℂ := s - 1 / 2
  change -w^2 = (↑(x⁻¹) : ℂ) at h
  have hw : 0 < w.re := by
    dsimp [w]
    norm_num [Complex.sub_re, Complex.div_re, Complex.normSq_apply] <;> linarith
  have hi := congrArg Complex.im h
  simp only [pow_two, Complex.neg_im, Complex.mul_im, Complex.ofReal_im] at hi
  have hprod : w.re * w.im = 0 := by linarith only [hi]
  have him := (mul_eq_zero.mp hprod).resolve_left hw.ne'
  have hr := congrArg Complex.re h
  simp only [pow_two, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, him,
    zero_mul, sub_zero] at hr
  nlinarith only [hr, sq_nonneg w.re, inv_pos.mpr hx]

theorem folded_local_pole_of_cauchy {m : ℕ → ℝ} {u : ℂ}
    (T : Finset ℂ) (d : ℂ → ℝ) (g : ℂ → ℂ) {R M : ℝ}
    (hsep : ∀ z ∈ T, u ≠ z ∧ u ≠ conj z) (hd : 0 < d u)
    (hR : 0 < R) (hRu : R⁻¹ < ‖u‖) (hM : 0 ≤ M)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 R))
    (hb : ∀ w ∈ Metric.sphere 0 R, ‖g w‖ ≤ M)
    (hm : ∀ k, m k = ((∑ z ∈ insert u T, (d z : ℂ) * z^(k+1)) +
      iteratedDeriv k g 0 / (k.factorial : ℂ)).re) : FoldedLocalPole m u := by
  refine ⟨T, d, fun k => iteratedDeriv k g 0 / (k.factorial : ℂ), M, R⁻¹,
    hsep, hd, hM, inv_nonneg.mpr hR.le, hRu, fun k => ?_, hm⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hg hb
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))]
  exact h.trans_eq (by rw [inv_pow]; ring)

theorem folded_local_principal_deriv (a d : ℂ) (k : ℕ) {w : ℂ} (hw : w ≠ a) :
    iteratedDeriv k (fun t : ℂ => d * (a-t)⁻¹) w =
      (k.factorial : ℂ) * d * ((a-w)⁻¹)^(k+1) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    let v := fun t : ℂ => (a-t)⁻¹
    have hv : HasDerivAt v ((v w)^2) w := by
      dsimp only [v]
      convert (((hasDerivAt_id w).const_sub a).inv (sub_ne_zero.mpr hw.symm)) using 1 <;>
        first | rfl | (simp [div_eq_mul_inv, inv_pow] <;> ring)
    have hh := ((hv.pow (k+1)).const_mul ((k.factorial : ℂ)*d))
    have heq : iteratedDeriv k (fun t : ℂ => d * (a-t)⁻¹) =ᶠ[𝓝 w]
        (fun t => (k.factorial : ℂ) * d * v t^(k+1)) := by
      filter_upwards [eventually_ne_nhds hw] with t ht
      exact ih ht
    rw [iteratedDeriv_succ, (hh.congr_of_eventuallyEq heq).deriv]
    simp [v, Nat.factorial_succ, pow_succ] <;> ring

theorem folded_local_principal_coeff (u d : ℂ) (hu : u ≠ 0) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => d * (u⁻¹-t)⁻¹) 0 / (k.factorial : ℂ) =
      d * u^(k+1) := by
  rw [folded_local_principal_deriv _ _ k (Ne.symm (inv_ne_zero hu)), sub_zero, inv_inv]
  apply (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero k :
    (k.factorial : ℂ) ≠ 0)).2
  ring
```
