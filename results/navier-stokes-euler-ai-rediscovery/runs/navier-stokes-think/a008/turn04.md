```lean
open ContDiff Set InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

section
local notation "V₃" => EuclideanSpace ℝ (Fin 3)

private theorem cutoff_dir_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V₃ → W} (hg : ContDiff ℝ ∞ g) (d : V₃) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ g x d) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  fun_prop

private theorem cutoff_dir_compact {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V₃ → W} (hg : HasCompactSupport g) (d : V₃) :
    HasCompactSupport (fun x => fderiv ℝ g x d) := by
  let ev : (V₃ →L[ℝ] W) → W := fun A => A d
  change HasCompactSupport (ev ∘ fderiv ℝ g)
  exact (hg.fderiv ℝ).comp_left (show ev 0 = 0 from rfl)

private theorem cutoff_sq_compact {g : V₃ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => g x ^ 2) := by
  change HasCompactSupport ((fun r : ℝ => r ^ 2) ∘ g)
  exact hg.comp_left (show (0 : ℝ) ^ 2 = 0 by norm_num)

private theorem cutoff_integral_directional_zero
    (F : V₃ → ℝ) (d : V₃) (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F) :
    (∫ x : V₃, fderiv ℝ F x d) = 0 := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have hi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hK
  have hid : Integrable (fun x => fderiv ℝ F x d) :=
    (cutoff_dir_smooth hF d).continuous.integrable_of_hasCompactSupport
      (cutoff_dir_compact hK d)
  have h1 : Differentiable ℝ (fun _ : V₃ => (1 : ℝ)) := differentiable_const _
  have i₀ : Integrable (fun x => (1 : ℝ) * F x) := by simpa using hi
  have i₁ : Integrable (fun x => (1 : ℝ) * fderiv ℝ F x d) := by simpa using hid
  have i₂ : Integrable (fun x => fderiv ℝ (fun _ : V₃ => (1 : ℝ)) x d * F x) := by simp
  suffices h : (∫ x : V₃, (1 : ℝ) * fderiv ℝ F x d) =
      -(∫ x : V₃, fderiv ℝ (fun _ : V₃ => (1 : ℝ)) x d * F x) by simpa using h
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable <;>
    first | assumption | solve_by_elim

set_option maxHeartbeats 1000000 in
theorem integral_cutoff_directional_dissipation
    (u : V₃ → V₃) (χ : V₃ → ℝ) (d : V₃)
    (hu : ContDiff ℝ ∞ u) (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    (∫ x : V₃,
      χ x ^ 2 * ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y d) x d⟫_ℝ
        + ‖fderiv ℝ (fun y => χ y • u y) x d‖ ^ 2
        - (fderiv ℝ χ x d) ^ 2 * ‖u x‖ ^ 2) = 0 := by
  let w : V₃ → V₃ := fun y => fderiv ℝ u y d
  have hw : ContDiff ℝ ∞ w := cutoff_dir_smooth hu d
  let F : V₃ → ℝ := fun y => χ y * (χ y * ⟪u y, w y⟫_ℝ)
  have hF : ContDiff ℝ ∞ F := hχ.mul (hχ.mul (hu.inner ℝ hw))
  have hK : HasCompactSupport F := hk.mul_right
  calc
    _ = ∫ x : V₃, fderiv ℝ F x d := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have hc : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const d
      have line {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
          {g : V₃ → W} (hg : DifferentiableAt ℝ g x) :
          HasDerivAt (fun s : ℝ => g (x + s • d)) (fderiv ℝ g x d) 0 := by
        have hg' : DifferentiableAt ℝ g (x + (0 : ℝ) • d) := by simpa using hg
        simpa [Function.comp_def] using hg'.hasFDerivAt.comp_hasDerivAt 0 hc
      have lu := line (hu.differentiable (by simp) x)
      have lw := line (hw.differentiable (by simp) x)
      have lχ := line (hχ.differentiable (by simp) x)
      have li : HasDerivAt
          (fun s : ℝ => ⟪u (x + s • d), w (x + s • d)⟫_ℝ)
          (⟪u x, fderiv ℝ w x d⟫_ℝ + ⟪w x, w x⟫_ℝ) 0 := by
        simpa [w, add_comm, real_inner_comm] using lu.inner ℝ lw
      have eF := (lχ.mul (lχ.mul li)).unique (line (hF.differentiable (by simp) x))
      have hχu : ContDiff ℝ ∞ (fun y => χ y • u y) := hχ.smul hu
      have eu := (lχ.smul lu).unique (line (hχu.differentiable (by simp) x))
      simp only [zero_smul, add_zero, Pi.mul_apply] at eF eu
      change χ x ^ 2 * ⟪u x, fderiv ℝ w x d⟫_ℝ
        + ‖fderiv ℝ (fun y => χ y • u y) x d‖ ^ 2
        - (fderiv ℝ χ x d) ^ 2 * ‖u x‖ ^ 2 = fderiv ℝ F x d
      rw [← eF, ← eu]
      simp only [w, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm] <;> ring
    _ = 0 := cutoff_integral_directional_zero F d hF hK

-- For the three coordinate directions the sum is the viscous work plus
-- the dissipation of χu. Only the undifferentiated velocity needs a global bound.
set_option maxHeartbeats 1500000 in
theorem cutoff_viscous_error_le_energy
    {ι : Type*} [Fintype ι] (d : ι → V₃) (u : V₃ → V₃) (χ : V₃ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (h₂ : MemLp (fun x => ‖u x‖) 2) (L : ℝ)
    (hL : ∀ x, ∑ i, (fderiv ℝ χ x (d i)) ^ 2 ≤ L ^ 2) :
    (∑ i, ((∫ x : V₃,
        χ x ^ 2 * ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (d i)) x (d i)⟫_ℝ)
      + ∫ x : V₃, ‖fderiv ℝ (fun y => χ y • u y) x (d i)‖ ^ 2))
      ∈ Icc 0 (L ^ 2 * ∫ x : V₃, ‖u x‖ ^ 2) := by
  classical
  let z : V₃ → V₃ := fun x => χ x • u x
  have hz : ContDiff ℝ ∞ z := hχ.smul hu
  have hkz : HasCompactSupport z := by
    first
    | exact hk.smul_right
    | exact hk.smul_right u
    | apply (show IsCompact (tsupport χ) from hk).of_isClosed_subset (isClosed_tsupport z)
      apply closure_mono
      intro x hx hx0
      exact hx (by change χ x • u x = 0; rw [hx0, zero_smul])
  let a (i : ι) (x : V₃) :=
    χ x ^ 2 * ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (d i)) x (d i)⟫_ℝ
  let b (i : ι) (x : V₃) := ‖fderiv ℝ z x (d i)‖ ^ 2
  let c (i : ι) (x : V₃) := (fderiv ℝ χ x (d i)) ^ 2 * ‖u x‖ ^ 2
  have ia (i : ι) : Integrable (a i) := by
    have hdd := cutoff_dir_smooth (cutoff_dir_smooth hu (d i)) (d i)
    have ha : Continuous (a i) := (hχ.continuous.pow 2).mul (hu.inner ℝ hdd).continuous
    have hka : HasCompactSupport (a i) := (cutoff_sq_compact hk).mul_right
    exact ha.integrable_of_hasCompactSupport hka
  have ib (i : ι) : Integrable (b i) := by
    have hb : Continuous (b i) := (cutoff_dir_smooth hz (d i)).continuous.norm.pow 2
    have hkb : HasCompactSupport (b i) := by
      change HasCompactSupport ((fun y : V₃ => ‖y‖ ^ 2) ∘ (fun x => fderiv ℝ z x (d i)))
      exact (cutoff_dir_compact hkz (d i)).comp_left (show ‖(0 : V₃)‖ ^ 2 = 0 by simp)
    exact hb.integrable_of_hasCompactSupport hkb
  have ic (i : ι) : Integrable (c i) := by
    have hc : Continuous (c i) :=
      ((cutoff_dir_smooth hχ (d i)).continuous.pow 2).mul (hu.continuous.norm.pow 2)
    have hkc : HasCompactSupport (c i) :=
      (cutoff_sq_compact (cutoff_dir_compact hk (d i))).mul_right
    exact hc.integrable_of_hasCompactSupport hkc
  have he (i : ι) : (∫ x, a i x) + (∫ x, b i x) = ∫ x, c i x := by
    have h := integral_cutoff_directional_dissipation u χ (d i) hu hχ hk
    change (∫ x : V₃, a i x + b i x - c i x) = 0 at h
    rw [integral_sub ((ia i).add (ib i)) (ic i), integral_add (ia i) (ib i)] at h
    exact sub_eq_zero.mp h
  have hs (s : Finset ι) :
      Integrable (fun x : V₃ => ∑ i ∈ s, c i x) ∧
        (∫ x : V₃, ∑ i ∈ s, c i x) = ∑ i ∈ s, ∫ x : V₃, c i x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ⟨(ic j).add ih.1, by rw [integral_add (ic j) ih.1, ih.2]⟩
  have hsum : (∑ i, ((∫ x, a i x) + ∫ x, b i x)) = ∑ i, ∫ x, c i x :=
    Finset.sum_congr rfl fun i _ => he i
  have huI : Integrable (fun x : V₃ => ‖u x‖ ^ 2) := by
    simpa only [norm_norm] using
      (memLp_two_iff_integrable_sq_norm hu.continuous.norm.aestronglyMeasurable).mp h₂
  change (∑ i, ((∫ x, a i x) + ∫ x, b i x)) ∈ Icc 0 _
  rw [hsum, ← (hs Finset.univ).2]
  constructor
  · apply integral_nonneg
    intro x
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · calc
      (∫ x : V₃, ∑ i, c i x) ≤ ∫ x : V₃, L ^ 2 * ‖u x‖ ^ 2 := by
        apply integral_mono (hs Finset.univ).1 (huI.const_mul _)
        intro x
        simpa only [c, Finset.sum_mul] using
          mul_le_mul_of_nonneg_right (hL x) (sq_nonneg ‖u x‖)
      _ = _ := by rw [integral_const_mul]

end
```
