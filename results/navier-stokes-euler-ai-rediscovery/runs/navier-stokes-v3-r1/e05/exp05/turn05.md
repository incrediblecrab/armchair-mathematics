```lean
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace PressureFree

abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def N (a : X → X) : ℝ := Real.sqrt (∫ x, ‖a x‖ ^ 2)

theorem product_bound {a b : X → X} (ha : MemLp a 2) (hb : MemLp b 2) :
    (∫ x, ‖a x‖ * ‖b x‖) ≤ N a * N b := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := a) (g := b) (by simpa using ha) (by simpa using hb)
  simpa [N, Real.sqrt_eq_rpow, Real.rpow_ofNat, one_div] using h

noncomputable def stress (a b : X → X) (A : X → X →L[ℝ] X) (x : X) : ℝ :=
  ⟪a x, A x (a x)⟫_ℝ - ⟪b x, A x (b x)⟫_ℝ

theorem stress_pointwise (a b : X) (A : X →L[ℝ] X) :
    |⟪a, A a⟫_ℝ - ⟪b, A b⟫_ℝ| ≤ ‖A‖ * ((‖a‖ + ‖b‖) * ‖a - b‖) := by
  have he : ⟪a, A a⟫_ℝ - ⟪b, A b⟫_ℝ =
      ⟪a, A (a - b)⟫_ℝ + ⟪a - b, A b⟫_ℝ := by
    rw [map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [he]
  calc
    _ ≤ |⟪a, A (a - b)⟫_ℝ| + |⟪a - b, A b⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖a‖ * ‖A (a - b)‖ + ‖a - b‖ * ‖A b‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖a‖ * (‖A‖ * ‖a - b‖) + ‖a - b‖ * (‖A‖ * ‖b‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
    _ = _ := by ring

theorem stress_test_bound {a b : X → X} (ha : MemLp a 2) (hb : MemLp b 2)
    (A : X → X →L[ℝ] X) {L : ℝ} (hL : 0 ≤ L) (hA : ∀ x, ‖A x‖ ≤ L) :
    (∫ x, |stress a b A x|) ≤ L * ((N a + N b) * N (a - b)) := by
  let z := a - b
  have hz : MemLp z 2 := ha.sub hb
  have haz : Integrable (fun x => ‖a x‖ * ‖z x‖) := ha.norm.integrable_mul hz.norm
  have hbz : Integrable (fun x => ‖b x‖ * ‖z x‖) := hb.norm.integrable_mul hz.norm
  have hi : Integrable (fun x => (‖a x‖ + ‖b x‖) * ‖z x‖) :=
    (ha.norm.add hb.norm).integrable_mul hz.norm
  have hmaj (x : X) : |stress a b A x| ≤ L * ((‖a x‖ + ‖b x‖) * ‖z x‖) :=
    (stress_pointwise _ _ _).trans (mul_le_mul_of_nonneg_right (hA x) (by positivity))
  calc
    _ ≤ ∫ x, L * ((‖a x‖ + ‖b x‖) * ‖z x‖) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hi.const_mul L) (Eventually.of_forall hmaj)
    _ = L * ((∫ x, ‖a x‖ * ‖z x‖) + ∫ x, ‖b x‖ * ‖z x‖) := by
      simp_rw [integral_const_mul, add_mul]
      rw [integral_add haz hbz]
    _ ≤ L * (N a * N z + N b * N z) := mul_le_mul_of_nonneg_left
      (add_le_add (product_bound ha hz) (product_bound hb hz)) hL
    _ = _ := by rw [← add_mul]

theorem integrated_stress_test {v w : ℝ → X → X} {t M L : ℝ}
    (ht : 0 ≤ t) (hL : 0 ≤ L) (A : ℝ → X → X →L[ℝ] X)
    (hs : ∀ r ∈ Ioc 0 t, MemLp (v r) 2 ∧ MemLp (w r) 2 ∧ N (v r) + N (w r) ≤ M)
    (hA : ∀ r ∈ Ioc 0 t, ∀ x, ‖A r x‖ ≤ L)
    (hi : IntervalIntegrable (fun r => N (v r - w r)) volume 0 t) :
    |∫ r in (0 : ℝ)..t, ∫ x, stress (v r) (w r) (A r) x| ≤
      L * M * ∫ r in (0 : ℝ)..t, N (v r - w r) := by
  simp only [intervalIntegral.integral_of_le ht]
  calc
    _ ≤ ∫ r in Ioc 0 t, |∫ x, stress (v r) (w r) (A r) x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 t))
          (fun r => ∫ x, stress (v r) (w r) (A r) x))
    _ ≤ ∫ r in Ioc 0 t, L * M * N (v r - w r) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hi.1.const_mul (L*M))
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
      obtain ⟨hv, hw, hM⟩ := hs r hr
      calc
        _ ≤ ∫ x, |stress (v r) (w r) (A r) x| := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (stress (v r) (w r) (A r)))
        _ ≤ _ := stress_test_bound hv hw (A r) hL (hA r hr)
        _ ≤ L * M * N (v r - w r) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _)) hL
    _ = _ := integral_const_mul _ _

theorem fixed_cutoff_volterra {T K M θ : ℝ} {g low : ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hg : ∀ t ∈ Icc 0 T, 0 ≤ g t ∧ g t ≤ M)
    (hi : ∀ t ∈ Icc 0 T, IntervalIntegrable g volume 0 t)
    (hcapture : ∀ t ∈ Icc 0 T, θ * g t ≤ low t)
    (hlow : ∀ t ∈ Icc 0 T, low t ≤ K * ∫ r in (0 : ℝ)..t, g r) :
    ∀ t ∈ Icc 0 T, g t = 0 := by
  let k := K / θ + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hkθ : K < θ * k := by dsimp [k]; field_simp <;> linarith
  let S := (fun t => g t / Real.exp (k*t)) '' Icc 0 T
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hs : S.Nonempty := ⟨_, mem_image_of_mem _ hzero⟩
  have hbd : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hex : 1 ≤ Real.exp (k*r) := Real.one_le_exp (mul_nonneg hk.le hr.1)
    exact (div_le_self (hg r hr).1 hex).trans (hg r hr).2
  let B := sSup S
  have hsup (r : ℝ) (hr : r ∈ Icc 0 T) : g r / Real.exp (k*r) ≤ B :=
    le_csSup hbd (mem_image_of_mem _ hr)
  have hB : 0 ≤ B := (div_nonneg (hg 0 hzero).1 (Real.exp_pos _).le).trans (hsup 0 hzero)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) :
      g t / Real.exp (k*t) ≤ K * B / (θ*k) := by
    have hcont : Continuous (fun r : ℝ => B * Real.exp (k*r)) := by fun_prop
    have hcomp := intervalIntegral.integral_mono_on ht.1 (hi t ht)
      (hcont.intervalIntegrable 0 t) (fun r hr =>
        (div_le_iff₀ (Real.exp_pos _)).1 (hsup r ⟨hr.1, hr.2.trans ht.2⟩))
    have hder (r : ℝ) : HasDerivAt (fun s : ℝ => B * Real.exp (k*s) / k)
        (B * Real.exp (k*r)) r := by
      have h := ((((hasDerivAt_id r).const_mul k).exp).const_mul B).div_const k
      convert h using 1 <;> first | rfl | (dsimp <;> field_simp [hk.ne'] <;> ring)
    have hprim := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t) (fun r _ => hder r) (hcont.intervalIntegrable 0 t)
    rw [hprim] at hcomp
    simp only [mul_zero, Real.exp_zero, mul_one] at hcomp
    have hmain := (hcapture t ht).trans ((hlow t ht).trans (mul_le_mul_of_nonneg_left hcomp hK))
    have hmain' : θ * g t ≤ K * (B * Real.exp (k*t) / k) :=
      hmain.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg hB hk.le)) hK)
    rw [div_le_iff₀ (Real.exp_pos _)]
    calc
      g t ≤ (K * (B * Real.exp (k*t) / k)) / θ := (le_div_iff₀ hθ).2 (by linarith)
      _ = K * B / (θ*k) * Real.exp (k*t) := by field_simp [hθ.ne', hk.ne'] <;> ring
  have hself : B ≤ K * B / (θ*k) := by
    apply csSup_le hs
    rintro _ ⟨r, hr, rfl⟩
    exact hbound r hr
  have hvan : B = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne hB (Ne.symm hn)
    have hlt := mul_lt_mul_of_pos_right hkθ hpos
    have hh := (le_div_iff₀ (mul_pos hθ hk)).1 hself
    nlinarith
  intro t ht
  have h := (div_le_iff₀ (Real.exp_pos _)).1 (hsup t ht)
  rw [hvan, zero_mul] at h
  exact le_antisymm h (hg t ht).1

end PressureFree
```
