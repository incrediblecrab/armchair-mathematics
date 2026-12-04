import Mathlib

namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  div_free : ∀ x, divR u₀ x = 0
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure AdmissibleForce
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiffOn ℝ ∞ (↿f) (Set.univ ×ˢ Set.Ici 0)
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (Set.univ ×ˢ Set.Ici 0) (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ K

structure NSGlobalSol (nu : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t
  div_free : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ nu : ℝ, nu > 0 →
    ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
    AdmissibleInit u₀ → AdmissibleForce f → ∃ v p, NSGlobalSol nu u₀ f v p


local notation "E₃" => EuclideanSpace ℝ (Fin 3)

#check fun (f : E₃ → ℝ → E₃) (x : E₃) (t : ℝ) => (↿f) (x, t)
example (f : E₃ → ℝ → E₃) (x : E₃) (t : ℝ) :
    ‖(↿f) (x, t)‖ = ‖f x t‖ := by rfl

theorem force_zoom_bound {f : E₃ → ℝ → E₃} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T S r : ℝ) (x₀ y : E₃) (s : ℝ),
      0 < r → -S ≤ s → r ^ 2 * S ≤ T →
      ‖r ^ 3 • f (x₀ + r • y) (T + r ^ 2 * s)‖ ≤ C * r ^ 3 := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hb (x : E₃) (t : ℝ) (ht : 0 ≤ t) : ‖f x t‖ ≤ C := by
    have h := hC x t ht
    simp at h
    exact h
  refine ⟨C, (norm_nonneg _).trans (hb 0 0 le_rfl), ?_⟩
  intro T S r x₀ y s hr hs hTS
  have ht : 0 ≤ T + r ^ 2 * s := by
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ S + s by linarith)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le 3), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb _ _ ht) (pow_nonneg hr.le 3)

open Filter
open scoped Topology

theorem force_zoom_uniform {f : E₃ → ℝ → E₃} (hf : AdmissibleForce f)
    (center : ℝ → E₃) {T : ℝ} (hT : 0 < T) (S : ℝ) :
    TendstoUniformlyOn
      (fun (r : ℝ) (z : E₃ × ℝ) =>
        r ^ 3 • f (center r + r • z.1) (T + r ^ 2 * z.2))
      (fun _ => 0) (𝓝[>] (0 : ℝ)) (univ ×ˢ Icc (-S) 0) := by
  obtain ⟨C, _, hC⟩ := force_zoom_bound hf
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have small (g : ℝ → ℝ) (hg : Continuous g) (a : ℝ) (ha : g 0 < a) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), g r < a :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds ha)
  have ht := small (fun r => r ^ 2 * S) (by fun_prop) T (by simpa using hT)
  have he := small (fun r => C * r ^ 3) (by fun_prop) ε (by simpa using hε)
  filter_upwards [self_mem_nhdsWithin, ht, he] with r hr hrt hre
  intro z hz
  rw [dist_zero_left]
  exact (hC T S r (center r) z.1 z.2 hr hz.2.1 hrt.le).trans_lt hre



end Problem
