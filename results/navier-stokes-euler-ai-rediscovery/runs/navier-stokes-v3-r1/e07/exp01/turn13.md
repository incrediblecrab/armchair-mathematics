```lean
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem uniform_exterior_mass {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (radius g : α → ℝ) (hr : Measurable radius) (hg : AEStronglyMeasurable g μ)
    (hn : ∀ x, 0 ≤ g x)
    (htrunc : ∀ δ > (0 : ℝ), ∃ h : α → ℝ, Integrable h μ ∧
      (∀ x, 0 ≤ h x) ∧ ∀ x, g x ≤ δ + h x)
    {W : ℝ} (hW : 0 ≤ W) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ s : Set α, MeasurableSet s →
      μ s < ⊤ → μ.real s ≤ W → (∀ x ∈ s, (N : ℝ) ≤ radius x) →
      IntegrableOn g s μ ∧ (∫ x in s, g x ∂μ) < ε := by
  classical
  intro ε hε
  let δ := ε / (2*(1+W))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨h, hi, hpos, hdom⟩ := htrunc δ hδ
  let exterior (k : ℕ) := {x : α | (k : ℝ) ≤ radius x}
  have hm (k : ℕ) : MeasurableSet (exterior k) := measurableSet_le measurable_const hr
  let H (k : ℕ) := (exterior k).indicator h
  have hzero (x : α) : Tendsto (fun k => H k x) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (radius x)
    have hz : (fun k => H k x) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_ge_atTop K] with k hk
      have hh : x ∉ exterior k :=
        not_le.mpr (hK.trans_le (by exact_mod_cast hk))
      exact indicator_of_notMem hh h
    exact (tendsto_congr' hz).2 tendsto_const_nhds
  have hlim : Tendsto (fun k => ∫ x, H k x ∂μ) atTop (𝓝 0) := by
    apply tendsto_nhds_unique_of_eventuallyEq _ _ |>.mpr <;> skip
    <;> first
      | simpa only [integral_zero] using
          (tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
            (fun x => ‖h x‖) (fun k => hi.aestronglyMeasurable.indicator (hm k)) hi.norm
            (fun k => Eventually.of_forall fun x => by
              by_cases hx : x ∈ exterior k <;> simp [H, hx])
            (Eventually.of_forall hzero))
      | assumption
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (half_pos hε)).exists
  refine ⟨N, ?_⟩
  intro s hs hsfin hsvol hsrad
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hsfin⟩
  have hc : IntegrableOn (fun _ : α => δ) s μ := integrable_const _
  have hHi : Integrable (H N) μ := hi.indicator (hm N)
  have hHpos (x : α) : 0 ≤ H N x := by
    by_cases hx : x ∈ exterior N <;> simp [H, hx, hpos x]
  have hmajor : ∀ᵐ x ∂μ.restrict s, ‖g x‖ ≤ δ + H N x := by
    filter_upwards [ae_restrict_mem (μ := μ) hs] with x hx
    have hx' : x ∈ exterior N := hsrad x hx
    simpa [H, hx', Real.norm_eq_abs, abs_of_nonneg (hn x)] using hdom x
  have hint : IntegrableOn g s μ :=
    (hc.add hHi.integrableOn).mono' hg.restrict hmajor
  refine ⟨hint, ?_⟩
  have hh : (∫ x in s, g x ∂μ) ≤ ∫ x in s, δ + H N x ∂μ := by
    apply integral_mono_ae hint (hc.add hHi.integrableOn)
    filter_upwards [hmajor] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn x)] using hx
  rw [integral_add hc hHi.integrableOn, setIntegral_const, smul_eq_mul] at hh
  have h₁ := setIntegral_le_integral (s := s) hHi (Eventually.of_forall hHpos)
  have h₂ : μ.real s * δ ≤ ε/2 := calc
    _ ≤ (1+W)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = ε/2 := by dsimp [δ]; field_simp [show 1+W ≠ 0 by positivity]
  linarith only [hh, h₁, h₂, hN]
```
