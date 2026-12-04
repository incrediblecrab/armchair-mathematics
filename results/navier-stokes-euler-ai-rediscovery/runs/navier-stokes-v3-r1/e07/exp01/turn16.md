```lean
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem select_zoom_centers {X : Type*} (v : X → ℝ → ℝ) {T : ℝ}
    (hunbounded : ∀ a < T, ∀ B : ℝ, ∃ t ∈ Ioo a T, ∃ x, B < v x t)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ (c : ℕ → X) (s : ℕ → ℝ), ∀ n : ℕ,
      -(1 / ((n : ℝ) + 1)) < s n ∧ s n < 0 ∧
      (n : ℝ) < r n * v (c n) (T + r n ^ 2 * s n) := by
  have one (n : ℕ) : ∃ (c : X) (s : ℝ),
      -(1 / ((n : ℝ) + 1)) < s ∧ s < 0 ∧
      (n : ℝ) < r n * v c (T + r n ^ 2 * s) := by
    have hp : 0 < r n ^ 2 := pow_pos (hr n) 2
    have hq : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨t, ht, c, hc⟩ := hunbounded (T - r n ^ 2 / ((n : ℝ) + 1))
      (sub_lt_self _ (div_pos hp hq)) ((n : ℝ) / r n)
    refine ⟨c, (t-T) / r n ^ 2, (lt_div_iff₀ hp).2 ?_,
      div_neg_of_neg_of_pos (sub_neg.mpr ht.2) hp, ?_⟩
    · linarith only [ht.1, show 1 / ((n : ℝ) + 1) * r n ^ 2 =
          r n ^ 2 / ((n : ℝ) + 1) by ring]
    · have he : T + r n ^ 2 * ((t-T) / r n ^ 2) = t := by
        rw [mul_comm (r n ^ 2), div_mul_cancel₀ _ hp.ne']
        ring
      rw [he, mul_comm (r n)]
      exact (div_lt_iff₀ (hr n)).1 hc
  choose c s hs using one
  exact ⟨c, s, hs⟩

theorem split_local_kinetic_mass {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Set α) (hs : μ s < ⊤) (u A D : α → ℝ)
    (hu : AEStronglyMeasurable u μ)
    (hdom : ∀ x, |u x| ≤ |A x| + |D x|)
    (hA : Integrable (fun x => A x ^ 4) μ) (hD : Integrable (fun x => D x ^ 2) μ) :
    IntegrableOn (fun x => u x ^ 2) s μ ∧
      (∫ x in s, u x ^ 2 ∂μ) ≤ μ.real s + (∫ x, A x ^ 4 ∂μ) + 2 * ∫ x, D x ^ 2 ∂μ := by
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs⟩
  have hc : IntegrableOn (fun _ : α => (1 : ℝ)) s μ := integrable_const _
  have hD' : IntegrableOn (fun x => 2 * D x ^ 2) s μ := hD.integrableOn.const_mul _
  have hsum : IntegrableOn (fun x => 1 + A x ^ 4 + 2 * D x ^ 2) s μ :=
    (hc.add hA.integrableOn).add hD'
  have one (x : α) : u x ^ 2 ≤ 1 + A x ^ 4 + 2 * D x ^ 2 := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hdom x) 2
    nlinarith only [hb, sq_nonneg (|A x| - |D x|), sq_abs (u x), sq_abs (A x),
      sq_abs (D x), sq_nonneg (1 - A x ^ 2)]
  have hi : IntegrableOn (fun x => u x ^ 2) s μ :=
    hsum.mono' ((hu.pow 2).restrict) (Eventually.of_forall fun x => by
      change ‖u x ^ 2‖ ≤ 1 + A x ^ 4 + 2 * D x ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u x))]
      exact one x)
  refine ⟨hi, ?_⟩
  have h₁ := integral_mono hi hsum one
  have hcA : IntegrableOn (fun x => 1 + A x ^ 4) s μ := hc.add hA.integrableOn
  rw [integral_add hcA hD', integral_add hc hA.integrableOn, setIntegral_const,
    smul_eq_mul, mul_one, integral_const_mul] at h₁
  have h₂ := setIntegral_le_integral (s := s) hA
    (Eventually.of_forall fun x => show 0 ≤ A x ^ 4 by positivity)
  have h₃ := setIntegral_le_integral (s := s) hD (Eventually.of_forall fun x => sq_nonneg (D x))
  linarith only [h₁, h₂, h₃]

#check lintegral_liminf_le
#check lintegral_liminf_le'
#check ofReal_integral_eq_lintegral_ofReal
#check TendstoInMeasure.exists_seq_tendsto_ae
#check Filter.Tendsto.liminf_eq
#check Filter.liminf_le_of_frequently_le
```
