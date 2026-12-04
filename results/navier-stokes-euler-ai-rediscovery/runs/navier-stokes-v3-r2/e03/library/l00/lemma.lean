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


-- from e01/library/l01
private abbrev V := EuclideanSpace ℝ (Fin 3)

private theorem compact_decay (u : V → V) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u x‖ ≤ C / (1 + ‖x‖) ^ K := by
  let g := iteratedFDeriv ℝ m u
  have hg : Continuous g := hu.continuous_iteratedFDeriv (by simp)
  have hcg : HasCompactSupport g := hc.iteratedFDeriv m
  have hpow (x : V) : 0 < (1 + ‖x‖) ^ K :=
    Real.rpow_pos_of_pos (by positivity) _
  have hweight : Continuous (fun x : V => (1 + ‖x‖) ^ K) := by
    apply Continuous.rpow_const (by fun_prop)
    exact fun x => Or.inl (ne_of_gt (by positivity))
  obtain ⟨C, hC⟩ := hcg.bddAbove_image (hg.norm.mul hweight).continuousOn
  refine ⟨max 0 C, fun x => (le_div_iff₀ (hpow x)).mpr ?_⟩
  change ‖g x‖ * (1 + ‖x‖) ^ K ≤ max 0 C
  by_cases hx : x ∈ tsupport g
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_right ..)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private noncomputable def curlAtom (F : V → ℝ) (a b : V) (x : V) : V :=
  (fderiv ℝ F x a) • b - (fderiv ℝ F x b) • a

private theorem curlAtom_init (F : V → ℝ) (a b : V)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    AdmissibleInit (curlAtom F a b) ∧ HasCompactSupport (curlAtom F a b) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := by
    first
    | exact hF.fderiv_right (by simp)
    | exact (contDiff_infty_iff_fderiv.mp hF).2
    | exact?
  have hp (q : V) : ContDiff ℝ ∞ (fun x => fderiv ℝ F x q) :=
    (ContinuousLinearMap.apply ℝ ℝ q).contDiff.comp hD
  have hU : ContDiff ℝ ∞ (curlAtom F a b) :=
    ((hp a).smul contDiff_const).sub ((hp b).smul contDiff_const)
  have hcU : HasCompactSupport (curlAtom F a b) := by
    apply IsCompact.of_isClosed_subset (hc.fderiv ℝ) (isClosed_tsupport _)
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    apply subset_closure
    intro hz
    exact hx (by simp [curlAtom, hz])
  refine ⟨⟨hU, ?_, compact_decay _ hU hcU⟩, hcU⟩
  intro x
  let D := fderiv ℝ (fderiv ℝ F) x
  let L (q : V) : V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ q).comp D
  have hL (q : V) : HasFDerivAt (fun y => fderiv ℝ F y q) (L q) x :=
    (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp x
      (hD.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (curlAtom F a b)
      ((L a).smulRight b - (L b).smulRight a) x :=
    ((hL a).smul_const b).sub ((hL b).smul_const a)
  unfold divR
  rw [h.fderiv]
  change (LinearMap.trace ℝ V)
    (((L a : V →ₗ[ℝ] ℝ).smulRight b) - ((L b : V →ₗ[ℝ] ℝ).smulRight a)) = 0
  rw [map_sub, LinearMap.trace_smulRight, LinearMap.trace_smulRight, sub_eq_zero]
  have hs : IsSymmSndFDerivAt ℝ F x :=
    hF.contDiffAt.isSymmSndFDerivAt (by
      simp [minSmoothness] <;>
        first | infer_instance | exact ⟨inferInstance, rfl⟩ | exact ⟨inferInstance⟩ | exact?)
  exact hs b a

private theorem add_init {u v : V → V}
    (hu : AdmissibleInit u ∧ HasCompactSupport u)
    (hv : AdmissibleInit v ∧ HasCompactSupport v) :
    AdmissibleInit (u + v) ∧ HasCompactSupport (u + v) := by
  have hs : ContDiff ℝ ∞ (u + v) := hu.1.smooth.add hv.1.smooth
  have hc : HasCompactSupport (u + v) := hu.2.add hv.2
  refine ⟨⟨hs, ?_, compact_decay _ hs hc⟩, hc⟩
  intro x
  have hdu := hu.1.smooth.differentiable (by simp) x
  have hdv := hv.1.smooth.differentiable (by simp) x
  unfold divR
  rw [fderiv_add hdu hdv]
  change (LinearMap.trace ℝ V)
    ((fderiv ℝ u x : V →ₗ[ℝ] V) + (fderiv ℝ v x : V →ₗ[ℝ] V)) = 0
  rw [map_add]
  change divR u x + divR v x = 0
  rw [hu.1.div_free x, hv.1.div_free x, add_zero]

private theorem cutoffCurl_init (χ F G H : V → ℝ) (a b c : V)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
    AdmissibleInit
      (curlAtom (χ * F) c b + curlAtom (χ * G) a c + curlAtom (χ * H) b a) := by
  have atom (q : V → ℝ) (hq : ContDiff ℝ ∞ q) (i j : V) :
      AdmissibleInit (curlAtom (χ * q) i j) ∧ HasCompactSupport (curlAtom (χ * q) i j) :=
    curlAtom_init _ _ _ (hχ.mul hq) (show HasCompactSupport (χ • q) from hc.smul_right)
  exact (add_init (add_init (atom F hF c b) (atom G hG a c)) (atom H hH b a)).1

private theorem core_gain {A x y : ℝ} (hA : 0 ≤ A) (hx : 2 * A ≤ x)
    (hy : 0 ≤ y) (hstep : 2 * x ^ 2 - 2 * A * x ≤ y ^ 2) :
    x + (x - 2 * A) / 3 ≤ y := by
  have hp := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + A by linarith)
  by_contra! h
  have hsq := mul_pos (sub_pos.mpr h)
    (show 0 < (x + (x - 2 * A) / 3) + y by linarith)
  nlinarith

private theorem core_slope {R : ℕ → ℝ} {A a b : ℝ} (hA : 0 ≤ A)
    (hR : ∀ n, 0 ≤ R n)
    (hstep : ∀ n, 2 * (R n) ^ 2 - 2 * A * R n ≤ (R (n+1)) ^ 2)
    (henv : ∀ n : ℕ, R n ≤ a + b * (n : ℝ))
    (j : ℕ) (hj : 2 * A ≤ R j) : (R j - 2 * A) / 3 ≤ b := by
  let d := (R j - 2 * A) / 3
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hg (n : ℕ) : R j + (n : ℝ) * d ≤ R (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd
      have hs := core_gain hA (show 2 * A ≤ R (j+n) by linarith)
        (hR _) (hstep (j+n))
      rw [Nat.cast_succ, Nat.add_succ]
      dsimp [d] at ih hn ⊢
      linarith
  change d ≤ b
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((a + b * (j : ℝ) - R j) / (d - b))
  have hbig := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  have hu := henv (j+n)
  rw [Nat.cast_add] at hu
  linarith [hg n]

private theorem core_threshold {R : ℕ → ℝ} {A a b : ℝ} (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hR : ∀ n, 0 ≤ R n)
    (hstep : ∀ n, 2 * (R n) ^ 2 - 2 * A * R n ≤ (R (n+1)) ^ 2)
    (henv : ∀ n : ℕ, R n ≤ a + b * (n : ℝ)) :
    ∀ j, R j ≤ 2 * A := by
  have hcap (n : ℕ) : R n ≤ (2 * A + 3 * b) + 0 * (n : ℝ) := by
    by_cases hn : 2 * A ≤ R n
    · linarith [core_slope hA hR hstep henv n hn]
    · linarith
  intro j
  by_contra! hj
  linarith [core_slope hA hR hstep hcap j hj.le]

private theorem turnover_mvt {F D : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hD : ∀ s ∈ Ioo a b, HasDerivAt F (D s) s) :
    ∃ s ∈ Ioo a b, F b - F a = D s * (b - a) := by
  have hd : DifferentiableOn ℝ F (Ioo a b) :=
    fun s hs => (hD s hs).differentiableAt.differentiableWithinAt
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope F hab hF hd
  rw [(hD s hs).deriv] at he
  exact ⟨s, hs, ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

private theorem turnover_energy_step {E Y : ℝ → ℝ} {a b r R S D L : ℝ}
    (hab : a < b) (hr : 0 < r) (hR : 0 < R) (hD : 0 ≤ D)
    (ht : b - a ≤ L * r ^ 2 / R)
    (hE : ContinuousOn E (Icc a b))
    (hE' : ∀ s ∈ Ioo a b, HasDerivAt E (-2 * Y s) s)
    (hY : ∀ s ∈ Ioo a b, Y s ≤ D * R ^ 2 / r)
    (hstart : E a = r * R ^ 2) (hend : E b = (r / 2) * S ^ 2) :
    2 * R ^ 2 - 2 * (2 * D * L) * R ≤ S ^ 2 := by
  obtain ⟨s, hs, he⟩ := turnover_mvt hab hE hE'
  rw [hstart, hend] at he
  have hm : Y s * (b - a) ≤ D * L * R * r := calc
    Y s * (b - a) ≤ (D * R ^ 2 / r) * (b - a) :=
      mul_le_mul_of_nonneg_right (hY s hs) (sub_nonneg.mpr hab.le)
    _ ≤ (D * R ^ 2 / r) * (L * r ^ 2 / R) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = D * L * R * r := by field_simp <;> ring
  by_contra! h
  have hpos := mul_pos hr (sub_pos.mpr h)
  nlinarith only [he, hm, hpos]

private theorem turnover_circulation_step {G K : ℝ → ℝ} {a b r R L H B : ℝ}
    (hab : a < b) (hr : 0 < r) (hR : 0 < R) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (ht : b - a ≤ L * r ^ 2 / R)
    (hG : ContinuousOn G (Icc a b))
    (hG' : ∀ s ∈ Ioo a b, HasDerivAt G (K s) s)
    (hKelvin : ∀ s ∈ Ioo a b, |K s| ≤ (H * r) * (B * R / r ^ 3)) :
    |G b - G a| ≤ H * B * L := by
  obtain ⟨s, hs, he⟩ := turnover_mvt hab hG hG'
  calc
    |G b - G a| = |K s| * (b - a) := by
      rw [he, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    _ ≤ ((H * r) * (B * R / r ^ 3)) * (b - a) :=
      mul_le_mul_of_nonneg_right (hKelvin s hs) (sub_nonneg.mpr hab.le)
    _ ≤ ((H * r) * (B * R / r ^ 3)) * (L * r ^ 2 / R) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = H * B * L := by field_simp <;> ring

private theorem inherited_core_bound
    {t r R : ℕ → ℝ} {E Y G K : ℝ → ℝ} {D L H B c : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hH : 0 ≤ H) (hB : 0 ≤ B) (hc : 0 < c)
    (ht : ∀ j, t j < t (j+1)) (hr : ∀ j, 0 < r j) (hR : ∀ j, 0 < R j)
    (hhalf : ∀ j, r (j+1) = r j / 2)
    (hduration : ∀ j, t (j+1) - t j ≤ L * (r j)^2 / R j)
    (hendpoint : ∀ j, E (t j) = r j * (R j)^2)
    (hE : ∀ j, ContinuousOn E (Icc (t j) (t (j+1))))
    (hE' : ∀ j, ∀ s ∈ Ioo (t j) (t (j+1)), HasDerivAt E (-2 * Y s) s)
    (hY : ∀ j, ∀ s ∈ Ioo (t j) (t (j+1)), Y s ≤ D * (R j)^2 / r j)
    (hG : ∀ j, ContinuousOn G (Icc (t j) (t (j+1))))
    (hG' : ∀ j, ∀ s ∈ Ioo (t j) (t (j+1)), HasDerivAt G (K s) s)
    (hKelvin : ∀ j, ∀ s ∈ Ioo (t j) (t (j+1)),
      |K s| ≤ (H * r j) * (B * R j / (r j)^3))
    (hinherit : ∀ j, c * R j ≤ |G (t j)|) :
    ∀ j, R j ≤ 4 * D * L := by
  have he j : 2 * (R j)^2 - 2 * (2 * D * L) * R j ≤ (R (j+1))^2 :=
    turnover_energy_step (ht j) (hr j) (hR j) hD (hduration j)
      (hE j) (hE' j) (hY j) (hendpoint j) (by rw [hendpoint, hhalf])
  have hg j : |G (t (j+1)) - G (t j)| ≤ H * B * L :=
    turnover_circulation_step (ht j) (hr j) (hR j) hH hB (hduration j)
      (hG j) (hG' j) (hKelvin j)
  have hlin (j : ℕ) : |G (t j)| ≤ |G (t 0)| + (j : ℝ) * (H * B * L) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        |G (t (j+1))| = |(G (t (j+1)) - G (t j)) + G (t j)| := by
          rw [sub_add_cancel]
        _ ≤ |G (t (j+1)) - G (t j)| + |G (t j)| := abs_add_le ..
        _ ≤ H * B * L + (|G (t 0)| + (j : ℝ) * (H * B * L)) := add_le_add (hg j) ih
        _ = _ := by rw [Nat.cast_succ]; ring
  have henv (j : ℕ) : R j ≤ |G (t 0)| / c + (H * B * L / c) * (j : ℝ) := calc
    R j ≤ (|G (t 0)| + (j : ℝ) * (H * B * L)) / c :=
      (le_div_iff₀ hc).mpr (by linarith [hinherit j, hlin j])
    _ = _ := by ring
  intro j
  calc
    R j ≤ 2 * (2 * D * L) :=
      core_threshold (by positivity) (by positivity) (fun n => (hR n).le) he henv j
    _ = 4 * D * L := by ring


end Problem
