```lean
open Set MeasureTheory InnerProductSpace Filter
open scoped RealInnerProductSpace Laplacian Interval Topology

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 2400000 in
theorem frozen_profile_all_loop_balances
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f)
    {U : V₃ → V₃} (hU : ContDiff ℝ 1 U) (ν : ℝ)
    (r k t : ℕ → ℝ) (b c : ℕ → V₃) (q : ℕ → V₃ → ℝ)
    (hr : ∀ n, 0 ≤ r n) (hlim : Tendsto r atTop (𝓝 0))
    (ht : ∀ n, 0 ≤ t n) (hq : ∀ n, ContDiff ℝ 1 (q n))
    (hbal : ∀ n y, k n • U y + fderiv ℝ U y (k n • y + U y + b n) =
      ν • Δ U y - gradient (q n) y + r n ^ 3 • f (c n + r n • y) (t n)) :
    ∃ (a : ℝ) (d : V₃), ∀ γ : ℝ → V₃, ContDiff ℝ 1 γ → γ 1 = γ 0 →
      (∫ s in (0 : ℝ)..1,
        ⟪ν • Δ U (γ s) - fderiv ℝ U (γ s) (U (γ s)), deriv γ s⟫_ℝ) =
      ∫ s in (0 : ℝ)..1,
        ⟪a • U (γ s) + fderiv ℝ U (γ s) (a • γ s + d), deriv γ s⟫_ℝ := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hbound (x : V₃) (s : ℝ) (hs : 0 ≤ s) : ‖f x s‖ ≤ C := by
    have h : ‖(↿f) (x, s)‖ ≤ C := by simpa using hC x s hs
    change ‖f x s‖ ≤ C at h
    exact h
  have hslice (s : ℝ) (hs : 0 ≤ s) : Continuous (fun x : V₃ => f x s) := by
    have hm : MapsTo (fun x : V₃ => (x, s)) univ (univ ×ˢ Ici 0) :=
      fun x _ => ⟨mem_univ x, hs⟩
    exact continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)
  let Loop := {γ : ℝ → V₃ // ContDiff ℝ 1 γ ∧ γ 1 = γ 0}
  let D := fun y : V₃ => fderiv ℝ U y
  let B (a : ℝ × V₃) (y : V₃) := a.1 • U y + D y (a.1 • y + a.2)
  have hD : Continuous D := hU.continuous_fderiv (by norm_num)
  have hB (a : ℝ × V₃) : Continuous (B a) := by
    dsimp only [B]
    first
    | exact (hU.continuous.const_smul a.1).add
        (hD.clm_apply ((continuous_id.const_smul a.1).add continuous_const))
    | fun_prop
  have hBa (a b' : ℝ × V₃) (y : V₃) : B (a + b') y = B a y + B b' y := by
    change (a.1 + b'.1) • U y + D y ((a.1 + b'.1) • y + (a.2 + b'.2)) =
      (a.1 • U y + D y (a.1 • y + a.2)) + (b'.1 • U y + D y (b'.1 • y + b'.2))
    simp only [add_smul, map_add]
    abel
  have hBs (z : ℝ) (a : ℝ × V₃) (y : V₃) : B (z • a) y = z • B a y := by
    change (z * a.1) • U y + D y ((z * a.1) • y + z • a.2) =
      z • (a.1 • U y + D y (a.1 • y + a.2))
    simp only [← smul_smul, map_add, map_smul, smul_add]
  let J (a : ℝ × V₃) (g : Loop) (s : ℝ) := ⟪B a (g.val s), deriv g.val s⟫_ℝ
  have hdg (g : Loop) : Continuous (deriv g.val) :=
    g.property.1.continuous_deriv (by norm_num)
  have hJ (a : ℝ × V₃) (g : Loop) : Continuous (J a g) :=
    ((hB a).comp g.property.1.continuous).inner (hdg g)
  let L : (ℝ × V₃) →ₗ[ℝ] (Loop → ℝ) :=
    { toFun := fun a g => ∫ s in (0 : ℝ)..1, J a g s
      map_add' := by
        intro a b'
        funext g
        change (∫ s in (0 : ℝ)..1, J (a + b') g s) =
          (∫ s in (0 : ℝ)..1, J a g s) + ∫ s in (0 : ℝ)..1, J b' g s
        rw [← intervalIntegral.integral_add ((hJ a g).intervalIntegrable 0 1)
          ((hJ b' g).intervalIntegrable 0 1)]
        apply intervalIntegral.integral_congr
        intro s _
        simp only [J, hBa, inner_add_left]
      map_smul' := by
        intro z a
        funext g
        change (∫ s in (0 : ℝ)..1, J (z • a) g s) =
          z * ∫ s in (0 : ℝ)..1, J a g s
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _
        simp only [J, hBs, real_inner_smul_left] }
  let T (g : Loop) := ∫ s in (0 : ℝ)..1,
    ⟪ν • Δ U (g.val s) - D (g.val s) (U (g.val s)), deriv g.val s⟫_ℝ
  have hLT : Tendsto (fun n => L (k n, b n)) atTop (𝓝 T) := by
    apply tendsto_pi_nhds.mpr
    intro g
    let G (n : ℕ) (s : ℝ) :=
      ⟪r n ^ 3 • f (c n + r n • g.val s) (t n), deriv g.val s⟫_ℝ
    have hG (n : ℕ) : Continuous (G n) := by
      have hpath : Continuous (fun s : ℝ => c n + r n • g.val s) :=
        continuous_const.add (g.property.1.continuous.const_smul (r n))
      have hc : Continuous (fun s : ℝ => f (c n + r n • g.val s) (t n)) :=
        (hslice (t n) (ht n)).comp hpath
      exact (hc.const_smul (r n ^ 3)).inner (hdg g)
    let Q (n : ℕ) := (q n) ∘ g.val
    have hQ (n : ℕ) : ContDiff ℝ 1 (Q n) := (hq n).comp g.property.1
    have hdQ (n : ℕ) : Continuous (deriv (Q n)) := (hQ n).continuous_deriv (by norm_num)
    have hgrad (n : ℕ) (s : ℝ) :
        deriv (Q n) s = ⟪gradient (q n) (g.val s), deriv g.val s⟫_ℝ := by
      have hp := ((hq n).differentiable (by norm_num) (g.val s)).hasFDerivAt.comp_hasDerivAt s
        ((g.property.1.differentiable (by norm_num) s).hasDerivAt)
      calc
        deriv (Q n) s = fderiv ℝ (q n) (g.val s) (deriv g.val s) := hp.deriv
        _ = _ := by
          change (fderiv ℝ (q n) (g.val s)) (deriv g.val s) =
            ((toDual ℝ V₃) ((toDual ℝ V₃).symm (fderiv ℝ (q n) (g.val s)))) (deriv g.val s)
          simp
    have hQzero (n : ℕ) : (∫ s in (0 : ℝ)..1, deriv (Q n) s) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => ((hQ n).differentiable (by norm_num) s).hasDerivAt)
        ((hdQ n).intervalIntegrable 0 1)]
      simp only [Q, Function.comp_apply, g.property.2, sub_self]
    have hrel (n : ℕ) : L (k n, b n) g = T g + ∫ s in (0 : ℝ)..1, G n s := by
      have hp : T g = ∫ s in (0 : ℝ)..1, J (k n, b n) g s + deriv (Q n) s - G n s := by
        unfold T
        apply intervalIntegral.integral_congr
        intro s _
        change ⟪ν • Δ U (g.val s) - D (g.val s) (U (g.val s)), deriv g.val s⟫_ℝ =
          J (k n, b n) g s + deriv (Q n) s - G n s
        rw [hgrad n s]
        have hb := congrArg (fun z : V₃ => ⟪z, deriv g.val s⟫_ℝ) (hbal n (g.val s))
        simp only [J, B, D, G, map_add, inner_add_left, inner_sub_left] at hb ⊢
        linarith only [hb]
      have hsum : Continuous (fun s : ℝ => J (k n, b n) g s + deriv (Q n) s) :=
        (hJ (k n, b n) g).add (hdQ n)
      have hsub :
          (∫ s in (0 : ℝ)..1, J (k n, b n) g s + deriv (Q n) s - G n s) =
          (∫ s in (0 : ℝ)..1, J (k n, b n) g s + deriv (Q n) s) -
          (∫ s in (0 : ℝ)..1, G n s) :=
        intervalIntegral.integral_sub (hsum.intervalIntegrable 0 1)
          ((hG n).intervalIntegrable 0 1)
      have hadd :
          (∫ s in (0 : ℝ)..1, J (k n, b n) g s + deriv (Q n) s) =
          (∫ s in (0 : ℝ)..1, J (k n, b n) g s) +
          (∫ s in (0 : ℝ)..1, deriv (Q n) s) :=
        intervalIntegral.integral_add ((hJ (k n, b n) g).intervalIntegrable 0 1)
          ((hdQ n).intervalIntegrable 0 1)
      rw [hsub, hadd, hQzero n, add_zero] at hp
      change (∫ s in (0 : ℝ)..1, J (k n, b n) g s) = _
      linarith only [hp]
    have hGb (n : ℕ) : ‖∫ s in (0 : ℝ)..1, G n s‖ ≤
        r n ^ 3 * C * ∫ s in (0 : ℝ)..1, ‖deriv g.val s‖ := by
      calc
        _ ≤ ∫ s in (0 : ℝ)..1, ‖G n s‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
        _ ≤ ∫ s in (0 : ℝ)..1, r n ^ 3 * C * ‖deriv g.val s‖ := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            ((hG n).norm.intervalIntegrable 0 1)
            ((continuous_const.mul (hdg g).norm).intervalIntegrable 0 1)
          intro s _
          calc
            ‖G n s‖ ≤ ‖r n ^ 3 • f (c n + r n • g.val s) (t n)‖ * ‖deriv g.val s‖ := by
              simpa only [G, Real.norm_eq_abs] using
                abs_real_inner_le_norm (r n ^ 3 • f (c n + r n • g.val s) (t n)) (deriv g.val s)
            _ ≤ _ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hr n) 3)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hbound _ _ (ht n)) (pow_nonneg (hr n) 3))
                (norm_nonneg _)
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    have hsmall : Tendsto (fun n => ∫ s in (0 : ℝ)..1, G n s) atTop (𝓝 0) := by
      apply squeeze_zero_norm hGb
      simpa using (((hlim.pow 3).mul_const C).mul_const
        (∫ s in (0 : ℝ)..1, ‖deriv g.val s‖))
    change Tendsto (fun n => L (k n, b n) g) atTop (𝓝 (T g))
    simp_rw [hrel]
    simpa only [add_zero] using
      (show Tendsto (fun _ : ℕ => T g) atTop (𝓝 (T g)) from tendsto_const_nhds).add hsmall
  letI : FiniteDimensional ℝ L.range := by
    first
    | infer_instance
    | exact FiniteDimensional.of_surjective L.rangeRestrict L.rangeRestrict_surjective
  have hmem : T ∈ L.range := L.range.isClosed_of_finiteDimensional.mem_of_tendsto hLT
    (Eventually.of_forall fun n => ⟨(k n, b n), rfl⟩)
  obtain ⟨⟨a, d⟩, had⟩ := hmem
  exact ⟨a, d, fun γ hγ hc => (congrFun had (⟨γ, hγ, hc⟩ : Loop)).symm⟩
```
