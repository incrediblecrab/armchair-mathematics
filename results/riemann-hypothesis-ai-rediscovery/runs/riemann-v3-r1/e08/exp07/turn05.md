```lean
open Metric Set Filter
open scoped ComplexConjugate Topology

theorem reciprocal_disk_divide {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (ha : ‖a‖ < 1)
    (hra : ‖a‖ < r) (hfa : f a = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z, (z-a) * g z = ((r : ℂ)^2 - conj a * z) * f z) ∧
      ∀ z, ‖z‖ = r → ‖g z‖ = r * ‖f z‖ := by
  have ham : a ∈ ball (0 : ℂ) 1 := by simpa [mem_ball] using ha
  have hd : DifferentiableOn ℂ (dslope f a) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ham)).2 hf
  have hs (z : ℂ) : (z-a) * dslope f a z = f z := calc
    _ = f z - f a := by
      change (z-a) • dslope f a z = f z - f a
      first | exact sub_smul_dslope f a z | exact?
    _ = _ := by rw [hfa, sub_zero]
  let g := fun z : ℂ => ((r : ℂ)^2 - conj a * z) * dslope f a z
  have he (z : ℂ) : (z-a) * g z = ((r : ℂ)^2 - conj a * z) * f z := by
    dsimp only [g]
    rw [← hs z]
    ring
  have hdpol : DifferentiableOn ℂ (fun z : ℂ => (r : ℂ)^2 - conj a * z) (ball 0 1) := by
    fun_prop
  refine ⟨g, hdpol.mul hd, he, ?_⟩
  intro z hz
  have hza : z ≠ a := by rintro rfl; linarith
  have hrr : (r : ℂ)^2 = z * conj z := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, Complex.ofReal_pow]
  have hfac : (r : ℂ)^2 - conj a * z = z * conj (z-a) := by
    rw [hrr, map_sub]
    ring
  have h := congrArg (fun v : ℂ => ‖v‖) (he z)
  simp only [hfac, norm_mul, Complex.norm_conj, hz] at h
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))
    (h.trans (by ring : r * ‖z-a‖ * ‖f z‖ = ‖z-a‖ * (r * ‖f z‖)))

theorem reciprocal_disk_product (T : Finset ℂ) {r M : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hT : ∀ a ∈ T, ‖a‖ < r ∧ f a = 0)
    (hM : ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ * (∏ a ∈ T, ‖(r : ℂ)^2 - conj a * z‖) ≤
      M * (∏ a ∈ T, r * ‖z-a‖) := by
  classical
  induction T using Finset.induction_on generalizing f M with
  | empty =>
    have hsub : closure (ball (0 : ℂ) r) ⊆ ball 0 1 := by
      intro w hw
      have hc := (closure_minimal ball_subset_closedBall isClosed_closedBall) hw
      exact mem_ball.mpr ((mem_closedBall.mp hc).trans_lt hr1)
    have hdc : DiffContOnCl ℂ f (ball 0 r) :=
      ⟨hf.mono (subset_closure.trans hsub), hf.continuousOn.mono hsub⟩
    have hfr (w : ℂ) (hw : w ∈ frontier (ball (0 : ℂ) r)) : ‖f w‖ ≤ M := by
      have hw' : w ∈ sphere (0 : ℂ) r := frontier_ball_subset_sphere hw
      exact hM w (by simpa using mem_sphere.mp hw')
    have hzc : z ∈ closure (ball (0 : ℂ) r) := by
      rw [closure_ball _ hr.ne']
      simpa [mem_closedBall] using hz
    simpa using Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfr hzc
  | @insert a T ha ih =>
    obtain ⟨har, hfa⟩ := hT a (Finset.mem_insert_self _ _)
    obtain ⟨g, hgd, he, hgR⟩ := reciprocal_disk_divide hf (har.trans hr1) har hfa
    have hgT (b : ℂ) (hb : b ∈ T) : ‖b‖ < r ∧ g b = 0 := by
      obtain ⟨hbr, hfb⟩ := hT b (Finset.mem_insert_of_mem hb)
      have hba : b ≠ a := by rintro rfl; exact ha hb
      have h := he b
      rw [hfb, mul_zero] at h
      exact ⟨hbr, (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hba)⟩
    have hh := ih (f := g) (M := r*M) hgd hgT
      (fun w hw => (hgR w hw).trans_le (mul_le_mul_of_nonneg_left (hM w hw) hr.le))
    have h := congrArg (fun v : ℂ => ‖v‖) (he z)
    simp only [norm_mul] at h
    simp only [Finset.prod_insert ha]
    calc
      _ = ‖z-a‖ * (‖g z‖ * ∏ b ∈ T, ‖(r : ℂ)^2 - conj b * z‖) := by
        rw [← mul_assoc, mul_comm ‖f z‖ _, ← h, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = _ := by ring

theorem reciprocal_unit_product (T : Finset ℂ) {M : ℝ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hT : ∀ a ∈ T, ‖a‖ < 1 ∧ f a = 0)
    (hM : ∀ w : ℂ, ‖w‖ < 1 → ‖f w‖ ≤ M) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z‖ * (∏ a ∈ T, ‖1 - conj a * z‖) ≤ M * (∏ a ∈ T, ‖z-a‖) := by
  classical
  let L (r : ℝ) := ‖f z‖ * (∏ a ∈ T, ‖(r : ℂ)^2 - conj a * z‖)
  let R (r : ℝ) := M * (∏ a ∈ T, r * ‖z-a‖)
  have hL : Continuous L := by dsimp only [L]; fun_prop
  have hR : Continuous R := by dsimp only [R]; fun_prop
  have hev (t : ℝ) (ht : t < 1) : ∀ᶠ r in 𝓝[<] (1 : ℝ), t < r :=
    (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds
  have hrad (S : Finset ℂ) (hS : ∀ a ∈ S, ‖a‖ < 1) :
      ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ a ∈ S, ‖a‖ < r := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      filter_upwards [hev ‖a‖ (hS a (Finset.mem_insert_self _ _)),
        ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))] with r har hSr
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact har
      · exact hSr b hb
  have hur : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  have hh : ∀ᶠ r in 𝓝[<] (1 : ℝ), L r ≤ R r := by
    filter_upwards [hur, hev ‖z‖ hz, hrad T (fun a ha => (hT a ha).1)] with r hr hzr har
    exact reciprocal_disk_product T ((norm_nonneg z).trans_lt hzr) hr hf
      (fun a ha => ⟨har a ha, (hT a ha).2⟩)
      (fun w hw => hM w (hw.trans_lt hr)) hzr.le
  have h : L 1 ≤ R 1 := le_of_tendsto_of_tendsto
    (hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hh
  simpa [L, R] using h

theorem reciprocal_interpolant_gap (T : Finset ℂ) {M : ℝ} {F Q : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hQ : DifferentiableOn ℂ Q (ball 0 1))
    (hT : ∀ a ∈ T, ‖a‖ < 1 ∧ Q a * F a = 1)
    (hFM : ∀ w : ℂ, ‖w‖ < 1 → ‖(1-w) * F w‖ ≤ 4)
    (hQM : ∀ w : ℂ, ‖w‖ < 1 → ‖Q w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ < 1) (hzF : F z = 0) :
    ‖1-z‖ * (∏ a ∈ T, ‖1 - conj a * z‖) ≤ (2+4*M) * (∏ a ∈ T, ‖z-a‖) := by
  let G (w : ℂ) := (1-w) * (1 - Q w * F w)
  have hd : DifferentiableOn ℂ G (ball 0 1) := by dsimp only [G]; fun_prop
  have hb (w : ℂ) (hw : ‖w‖ < 1) : ‖G w‖ ≤ 2+4*M := calc
    _ = ‖(1-w) - ((1-w)*F w)*Q w‖ := by dsimp only [G]; congr 1; ring
    _ ≤ ‖1-w‖ + ‖((1-w)*F w)*Q w‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      have h₁ := norm_sub_le (1 : ℂ) w
      rw [norm_one] at h₁
      have h₂ := mul_le_mul (hFM w hw) (hQM w hw) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
      linarith
  have h := reciprocal_unit_product T hd
    (fun a ha => ⟨(hT a ha).1, by simp [G, (hT a ha).2]⟩) hb hz
  simpa [G, hzF] using h
```
