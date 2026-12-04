```lean
namespace PhaseParity

open Filter Topology

theorem odd_order_of_sign_flip {f : ℂ → ℂ} {ρ : ℂ}
    (hf : AnalyticAt ℂ f ρ) (A : ℝ → ℂ) (F : ℝ → ℝ)
    (hA : ContinuousAt A 0) (hA₀ : A 0 ≠ 0)
    (hF : ∀ᶠ u in 𝓝 (0 : ℝ), (F u : ℂ) = A u * f (ρ + (u : ℂ) * Complex.I))
    (hflip : ∀ᶠ u in 𝓝[>] (0 : ℝ), F u * F (-u) < 0) :
    ∃ m : ℕ, Odd m ∧ analyticOrderAt f ρ = (m : ℕ∞) := by
  let L : ℝ → ℂ := fun u => ρ + (u : ℂ) * Complex.I
  have hL₀ : L 0 = ρ := by simp [L]
  have hL : Tendsto L (𝓝 0) (𝓝 ρ) := by
    rw [← hL₀]
    exact (show ContinuousAt L 0 by dsimp [L]; fun_prop).tendsto
  change ∀ᶠ u in 𝓝 (0 : ℝ), (F u : ℂ) = A u * f (L u) at hF
  have hnt : analyticOrderAt f ρ ≠ ⊤ := by
    intro ht
    have hz : ∀ᶠ u in 𝓝 (0 : ℝ), f (L u) = 0 :=
      hL.eventually (analyticOrderAt_eq_top.mp ht)
    have hzF : ∀ᶠ u in 𝓝 (0 : ℝ), F u = 0 := by
      filter_upwards [hF, hz] with u hu hzu
      have h : (F u : ℂ) = 0 := by rw [hu, hzu, mul_zero]
      exact_mod_cast h
    obtain ⟨u, hu, hs⟩ := ((hzF.filter_mono nhdsWithin_le_nhds).and hflip).exists
    simp [hu] at hs
  obtain ⟨m, hm⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt f ρ :=
    WithTop.ne_top_iff_exists.mp hnt
  refine ⟨m, ?_, hm.symm⟩
  obtain ⟨g, hg, hg₀, hfac⟩ := hf.analyticOrderAt_eq_natCast.mp hm.symm
  simp only [smul_eq_mul] at hfac
  let B : ℝ → ℂ := fun u => Complex.I ^ m * (A u * g (L u))
  have hB₀ : B 0 ≠ 0 := by
    change Complex.I ^ m * (A 0 * g (L 0)) ≠ 0
    rw [hL₀]
    exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (mul_ne_zero hA₀ hg₀)
  have hgL : ContinuousAt (fun u => g (L u)) 0 := by
    change Tendsto _ _ (𝓝 (g (L 0)))
    rw [hL₀]
    exact hg.continuousAt.tendsto.comp hL
  have hB : ContinuousAt B 0 := continuousAt_const.mul (hA.mul hgL)
  have hloc : ∀ᶠ u in 𝓝 (0 : ℝ), (F u : ℂ) = (u : ℂ)^m * B u := by
    filter_upwards [hF, hL.eventually hfac] with u hu hgu
    change f (L u) = (L u - ρ)^m * g (L u) at hgu
    rw [hu, hgu, show L u - ρ = (u : ℂ) * Complex.I by simp [L], mul_pow]
    dsimp only [B]
    ring
  have hn : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hQ : Tendsto (fun u : ℝ => B u / B (-u)) (𝓝 0) (𝓝 (1 : ℂ)) := by
    have hd := hB.tendsto.div (hB.tendsto.comp hn) hB₀
    rw [div_self hB₀] at hd
    exact hd.congr' (Filter.Eventually.of_forall (fun _ => rfl))
  have hQR : Tendsto (fun u : ℝ => (B u / B (-u)).re) (𝓝 0) (𝓝 (1 : ℝ)) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto (1 : ℂ)).comp hQ
  have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < (B u / B (-u)).re :=
    hQR.eventually (lt_mem_nhds zero_lt_one)
  by_contra hno
  have heven : Even m := (Nat.even_or_odd m).resolve_right hno
  have hpow (u : ℝ) : ((-u : ℝ) : ℂ)^m = (u : ℂ)^m := by
    obtain ⟨k, hk⟩ := heven
    rw [hk, ← two_mul, pow_mul, pow_mul]
    simp
  have hbad : ∀ᶠ _u in 𝓝[>] (0 : ℝ), False := by
    have hu' : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
    filter_upwards [hu', hloc.filter_mono nhdsWithin_le_nhds,
      (hn.eventually hloc).filter_mono nhdsWithin_le_nhds,
      hpos.filter_mono nhdsWithin_le_nhds, hflip] with u hu hp hm' hq hs
    have hu₀ : (u : ℂ)^m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hu.ne')
    have heq : ((F u / F (-u) : ℝ) : ℂ) = B u / B (-u) := by
      rw [Complex.ofReal_div, hp, hm', hpow]
      exact mul_div_mul_left _ _ hu₀
    rw [← heq, Complex.ofReal_re] at hq
    rcases div_pos_iff.mp hq with h | h
    · exact hs.not_ge (mul_nonneg h.1.le h.2.le)
    · exact hs.not_ge (mul_nonneg_of_nonpos_of_nonpos h.1.le h.2.le)
  exact hbad.exists.elim fun _ h => h

theorem zeta_odd_order_of_sign_flip {ρ : ℂ} (hre : ρ.re = 1 / 2)
    (A : ℝ → ℂ) (F : ℝ → ℝ) (hA : ContinuousAt A 0) (hA₀ : A 0 ≠ 0)
    (hF : ∀ᶠ u in 𝓝 (0 : ℝ), (F u : ℂ) =
      A u * riemannZeta (ρ + (u : ℂ) * Complex.I))
    (hflip : ∀ᶠ u in 𝓝[>] (0 : ℝ), F u * F (-u) < 0) :
    ∃ m : ℕ, Odd m ∧ analyticOrderAt riemannZeta ρ = (m : ℕ∞) := by
  apply odd_order_of_sign_flip _ A F hA hA₀ hF hflip
  have hρ : ρ ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hre
    norm_num at hre
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hne : ∀ᶠ z in 𝓝 ρ, z ≠ 1 := isOpen_compl_singleton.mem_nhds hρ
  filter_upwards [hne] with z hz
  exact differentiableAt_riemannZeta hz

noncomputable def rot (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

theorem phase_correlation {z : ℂ} {Z θ P : ℝ} (hZ : (Z : ℂ) = rot θ * z) :
    (Z / |Z|) * Real.cos (θ + P) = (rot (-P) * z).re / ‖z‖ := by
  have hn (a : ℝ) : ‖rot a‖ = 1 := by
    simp [rot, Complex.norm_exp, Complex.mul_re]
  have hr (a : ℝ) : (rot a).re = Real.cos a := by
    simp [rot, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hnorm : |Z| = ‖z‖ := by
    calc
      |Z| = ‖(Z : ℂ)‖ := by simp [Real.norm_eq_abs]
      _ = ‖rot θ * z‖ := congrArg (fun w : ℂ => ‖w‖) hZ
      _ = ‖z‖ := by rw [norm_mul, hn, one_mul]
  have hc : rot (-(θ + P)) * rot θ = rot (-P) := by
    unfold rot
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hv : rot (-P) * z = (Z : ℂ) * rot (-(θ + P)) := by
    rw [← hc, hZ]
    ring
  rw [hv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hr, Real.cos_neg, hnorm]
  ring

theorem test_deriv {φ θ P : ℝ → ℝ} {a b c t : ℝ}
    (hφ : HasDerivAt φ a t) (hθ : HasDerivAt θ b t) (hP : HasDerivAt P c t) :
    HasDerivAt (fun x => φ x * Real.sin (θ x + P x))
      (a * Real.sin (θ t + P t) + φ t * Real.cos (θ t + P t) * b +
        φ t * Real.cos (θ t + P t) * c) t := by
  convert hφ.mul (hθ.add hP).sin using 1 <;> first | rfl | ring

theorem density_of_surplus (I : ℝ → ℝ) (δ : ℝ)
    (hcount : ∀ᶠ T in atTop, 0 < zeroCount T →
      3 * |I T| - 2 * (zeroCount T : ℝ) ≤ 4 * (simpleCriticalZeroCount T : ℝ))
    (hsurplus : ∀ η > 0, ∀ᶠ T in atTop,
      (2/3 + δ - η) * (zeroCount T : ℝ) ≤ |I T|) :
    SimpleCriticalLowerDensityAtLeast (3 * δ / 4) := by
  intro ε hε
  filter_upwards [hcount, hsurplus (4*ε/3) (by positivity)] with T hc hs
  by_cases hN : 0 < zeroCount T
  · linarith only [hc hN, hs]
  · have h0 : zeroCount T = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end PhaseParity
```
