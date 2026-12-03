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


-- from e01/library/l00
namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

theorem force_slice_pointwise {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t →
      ‖f x t‖ ≤ C / (1 + t)^3 / (1 + ‖x‖)^3 := by
  obtain ⟨C, hC⟩ := hf.decay 0 6
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t ht
  have h₀ : ‖(↿f) (x,t)‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) := by
    simpa using hC x t ht
  change ‖f x t‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) at h₀
  rw [Real.rpow_ofNat] at h₀
  have h₁ : 1 + t ≤ 1 + ‖x‖ + t := by linarith [norm_nonneg x]
  have h₂ : 1 + ‖x‖ ≤ 1 + ‖x‖ + t := by linarith
  have hd : (1 + t)^3 * (1 + ‖x‖)^3 ≤ (1 + ‖x‖ + t)^6 := calc
    _ ≤ (1 + ‖x‖ + t)^3 * (1 + ‖x‖ + t)^3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
        (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
    _ = _ := by ring
  calc
    ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^6 := h₀
    _ ≤ max C 0 / (1 + ‖x‖ + t)^6 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 / ((1 + t)^3 * (1 + ‖x‖)^3) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hd
    _ = _ := by rw [div_div]

theorem force_slice_continuous {f : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => f x t) := by
  have hm : MapsTo (fun x : Space3 => (x, t)) univ (univ ×ˢ Ici 0) :=
    fun x _ => ⟨mem_univ x, ht⟩
  exact continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)

private noncomputable def spatialWeight (x : Space3) : ℝ := ((1 + ‖x‖)^3)⁻¹

private theorem spatialWeight_nonneg (x : Space3) : 0 ≤ spatialWeight x := by
  unfold spatialWeight
  positivity

private theorem spatialWeight_memLp : MemLp spatialWeight 2 := by
  have hw : Continuous spatialWeight := by
    have h : Continuous (fun x : Space3 => (1 + ‖x‖)^3) := by fun_prop
    exact h.inv₀ (fun x => by dsimp; positivity)
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2
  have hi : Integrable (fun x : Space3 => (1 + ‖x‖) ^ (-(6 : ℝ))) :=
    integrable_one_add_norm (by norm_num [Space3])
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(6 : ℝ)) = ‖spatialWeight x‖^2
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (spatialWeight_nonneg x)]
  unfold spatialWeight
  rw [inv_pow, ← pow_mul]

set_option maxHeartbeats 2000000 in
theorem force_slice_L2_bound {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, 0 ≤ t →
      MemLp (fun x => f x t) 2 ∧
      (eLpNorm (fun x => f x t) 2).toReal ≤ A / (1+t)^3 := by
  obtain ⟨C, hC, hbound⟩ := force_slice_pointwise hf
  let W : ℝ := (eLpNorm spatialWeight 2).toReal
  refine ⟨C * W, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  let c : ℝ := C / (1+t)^3
  have hc : 0 ≤ c := div_nonneg hC (by positivity)
  have hmajor : ∀ᵐ x ∂volume, ‖f x t‖ ≤ ‖(c • spatialWeight) x‖ :=
    Filter.Eventually.of_forall fun x => by
      change ‖f x t‖ ≤ ‖c * spatialWeight x‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (spatialWeight_nonneg x))]
      simpa only [c, spatialWeight, div_eq_mul_inv] using hbound x t ht
  have hg : MemLp (c • spatialWeight) 2 volume := spatialWeight_memLp.const_smul c
  have hfmeas := (force_slice_continuous hf ht).aestronglyMeasurable (μ := volume)
  refine ⟨hg.mono hfmeas hmajor, ?_⟩
  calc
    _ ≤ (eLpNorm (c • spatialWeight) 2 volume).toReal :=
      ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hmajor)
    _ = c * W := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp [W, Real.norm_eq_abs, abs_of_nonneg hc]
    _ = _ := by change C / (1+t)^3 * W = C * W / (1+t)^3; ring

theorem scalar_energy_bound {A : ℝ} (hA : 0 ≤ A) {E : ℝ → ℝ}
    (hn : ∀ t ≥ 0, 0 ≤ E t) (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ E t)
    (he : ∀ t > 0, deriv E t ≤ 2 * (A / (1+t)^3) * Real.sqrt (E t)) :
    ∀ t ≥ 0, 1 + E t ≤ (1 + E 0) * Real.exp (A / 2) := by
  let B : ℝ → ℝ := fun t => (A / 2) / (1+t)^2
  let F : ℝ → ℝ := fun t => (1 + E t) * Real.exp (B t)
  have hB (x : ℝ) (hx : 0 ≤ x) : HasDerivAt B (-(A / (1+x)^3)) x := by
    have hp : 0 < 1 + x := by linarith
    have hden := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    change HasDerivAt (fun s : ℝ => 1 + s) ((0 : ℝ) + 1) x at hden
    rw [zero_add] at hden
    have hq := (hasDerivAt_const x (A / 2)).div (hden.pow 2) (pow_ne_zero 2 hp.ne')
    change HasDerivAt B _ x at hq
    convert hq using 1 <;> first
      | rfl
      | (try norm_num [Pi.pow_apply]) <;> field_simp [hp.ne'] <;> ring
  have hF (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (Real.exp (B x) * (deriv E x - A / (1+x)^3 * (1 + E x))) x := by
    have hu := (hasDerivAt_const x (1 : ℝ)).add (hd x hx).hasDerivAt
    change HasDerivAt (fun s : ℝ => 1 + E s) (0 + deriv E x) x at hu
    rw [zero_add] at hu
    have hprod := hu.mul ((Real.hasDerivAt_exp (B x)).comp x (hB x hx.le))
    change HasDerivAt F _ x at hprod
    convert hprod using 1 <;> first
      | rfl
      | (try dsimp only [Function.comp_apply]) <;> ring
  have hcB : ContinuousOn B (Ici 0) :=
    fun x hx => (hB x hx).continuousAt.continuousWithinAt
  have hcF : ContinuousOn F (Ici 0) :=
    (continuousOn_const.add hc).mul (Real.continuous_exp.comp_continuousOn hcB)
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hcF
    · intro x hx
      rw [interior_Ici] at hx
      exact (hF x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hF x hx').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      apply sub_nonpos.mpr
      have hs : 2 * Real.sqrt (E x) ≤ 1 + E x := by
        nlinarith [Real.sq_sqrt (hn x hx'.le), sq_nonneg (Real.sqrt (E x) - 1)]
      calc
        deriv E x ≤ 2 * (A / (1+x)^3) * Real.sqrt (E x) := he x hx'
        _ = A / (1+x)^3 * (2 * Real.sqrt (E x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  intro t ht
  have hexp : 1 ≤ Real.exp (B t) := calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [B]; positivity)
  calc
    1 + E t ≤ F t := by
      simpa only [F, mul_one] using
        mul_le_mul_of_nonneg_left hexp (show 0 ≤ 1 + E t by linarith [hn t ht])
    _ ≤ F 0 := hanti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
    _ = _ := by simp [F, B]

noncomputable def kineticEnergy (v : Space3 → ℝ → Space3) (t : ℝ) : ℝ :=
  ∫ x : Space3, ‖v x t‖ ^ 2

theorem bounded_energy_of_energy_inequality {f v : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f)
    (hc : ContinuousOn (kineticEnergy v) (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ (kineticEnergy v) t)
    (he : ∀ t > 0, deriv (kineticEnergy v) t ≤
      2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (kineticEnergy v t)) :
    ∃ M : ℝ, ∀ t ≥ 0, (∫ x : Space3, ‖v x t‖ ^ 2) < M := by
  obtain ⟨A, hA, hforce⟩ := force_slice_L2_bound hf
  have hn (t : ℝ) (_ht : 0 ≤ t) : 0 ≤ kineticEnergy v t := by
    unfold kineticEnergy
    exact integral_nonneg fun x => sq_nonneg _
  have heA (t : ℝ) (ht : 0 < t) :
      deriv (kineticEnergy v) t ≤ 2 * (A / (1+t)^3) * Real.sqrt (kineticEnergy v t) :=
    (he t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hforce t ht.le).2 (by norm_num)) (Real.sqrt_nonneg _))
  refine ⟨(1 + kineticEnergy v 0) * Real.exp (A / 2), ?_⟩
  intro t ht
  change kineticEnergy v t < _
  linarith only [scalar_energy_bound hA hn hc hd heA t ht]

end Problem

open Set Filter Topology
namespace ZoomWindow

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem zoom_vorticity_balance_at (w : X × ℝ → ℝ) (D : (X × ℝ) →L[ℝ] ℝ)
    (x₀ y : X) (T τ n F : ℝ) (r s : ℝ → ℝ)
    (hr : HasDerivAt r (-(r τ / 2)) τ) (hs : HasDerivAt s (-(s τ)) τ)
    (hw : HasFDerivAt w D (x₀ + r τ • y, T - s τ))
    (hphys : D (0,1) + n = F) :
    deriv (fun u => s u * w (x₀ + r u • y, T - s u)) τ +
      s τ * w (x₀ + r τ • y,T - s τ) + s τ * r τ / 2 * D (y,0) +
      s τ ^ 2 * n = s τ ^ 2 * F := by
  have hx := (hasDerivAt_const τ x₀).add (hr.smul_const y)
  have ht := (hasDerivAt_const τ T).sub hs
  have hp := hx.prodMk ht
  have h := (hs.mul (hw.comp_hasDerivAt τ hp)).deriv
  change deriv (fun u => s u * w (x₀ + r u • y, T - s u)) τ = _ at h
  rw [h]
  have hv : (0 + (-(r τ / 2)) • y, (0 : ℝ) - -s τ) =
      (-(r τ / 2)) • (y,(0 : ℝ)) + s τ • ((0 : X),(1 : ℝ)) := by
    apply Prod.ext <;> simp
  rw [hv, map_add, map_smul, map_smul]
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [← hphys]
  ring

theorem window_estimate {g r : ℝ → ℝ} {a h q ε η : ℝ} (hh : 0 < h)
    (hc : ContinuousOn g (Icc a (a+h)))
    (hd : DifferentiableOn ℝ g (Ioo a (a+h)))
    (hbal : ∀ c ∈ Ioo a (a+h), |deriv g c + r c| ≤ η)
    (hnear : ∀ c ∈ Ioo a (a+h), |r c - q| ≤ ε) :
    |(g (a+h) - g a) / h + q| ≤ η + ε := by
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope g (show a < a+h by linarith) hc hd
  rw [show a+h-a=h by ring] at he
  calc
    _ = |(deriv g c + r c) + (q - r c)| := by rw [he]; ring_nf
    _ ≤ |deriv g c + r c| + |q - r c| := abs_add_le ..
    _ ≤ η + ε := add_le_add (hbal c hc') (by rw [abs_sub_comm]; exact hnear c hc')

theorem no_trapped_window {g r : ℝ → ℝ} {a h q u : ℝ} (hh : 0 < h) (hq : q ≠ 0)
    (hc : ContinuousOn g (Icc a (a+h)))
    (hd : DifferentiableOn ℝ g (Ioo a (a+h)))
    (hbal : ∀ c ∈ Ioo a (a+h), |deriv g c + r c| ≤ |q| / 4)
    (hnear : ∀ c ∈ Ioo a (a+h), |r c - q| ≤ |q| / 4)
    (hstart : |g a - u| ≤ h * |q| / 8) :
    h * |q| / 8 < |g (a+h) - u| := by
  by_contra! hstay
  have hw := window_estimate hh hc hd hbal hnear
  have hΔ : |(g (a+h) - g a) / h| ≤ |q| / 4 := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    linarith [abs_sub_le (g (a+h)) u (g a), abs_sub_comm u (g a)]
  have he : |q| ≤ |(g (a+h) - g a) / h + q| + |(g (a+h) - g a) / h| := by
    simpa only [add_sub_cancel_left] using
      abs_sub ((g (a+h) - g a) / h + q) ((g (a+h) - g a) / h)
  linarith [abs_pos.mpr hq]

theorem compact_finite_tests {A J : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) (radius : J → ℝ) (q : A → J → ℝ)
    (hc : ∀ j, Continuous (fun a => q a j))
    (hdetect : ∀ a ∈ K, ∃ j, q a j ≠ 0) :
    ∃ (H : Finset J) (n : ℕ) (O : Set A), IsOpen O ∧ K ⊆ O ∧
      ∀ a ∈ O, ∃ j ∈ H, radius j < (n : ℝ) + 1 ∧
        1 / ((n : ℝ) + 1) < |q a j| := by
  classical
  let G (i : J × ℕ) : Set A :=
    {a | radius i.1 < (i.2 : ℝ) + 1 ∧ 1 / ((i.2 : ℝ) + 1) < |q a i.1|}
  have ho (i) : IsOpen (G i) := IsOpen.inter isOpen_const
    (isOpen_lt continuous_const (hc i.1).abs)
  have hcov : K ⊆ ⋃ i, G i := by
    intro a ha
    obtain ⟨j,hj⟩ := hdetect a ha
    have hpos := abs_pos.mpr hj
    obtain ⟨n,hn⟩ := exists_nat_gt (max (radius j) (1 / |q a j|))
    have hr := (le_max_left (radius j) (1 / |q a j|)).trans_lt hn
    have hv := (div_lt_iff₀ hpos).1 ((le_max_right (radius j) (1 / |q a j|)).trans_lt hn)
    refine mem_iUnion.mpr ⟨(j,n), ?_⟩
    change radius j < (n : ℝ) + 1 ∧ 1 / ((n : ℝ) + 1) < |q a j|
    exact ⟨by linarith, (div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover G ho hcov
  refine ⟨S.image Prod.fst, S.sup Prod.snd, ⋃ i ∈ S, G i,
    isOpen_iUnion (fun i => isOpen_iUnion (fun _ => ho i)), hS, ?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨hiS,hi⟩ := mem_iUnion.mp hi
  have hn : i.2 ≤ S.sup Prod.snd := Finset.le_sup (f := Prod.snd) hiS
  have hle : (i.2 : ℝ) + 1 ≤ ((S.sup Prod.snd : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hn
  exact ⟨i.1, Finset.mem_image_of_mem _ hiS, hi.1.trans_le hle,
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hle).trans_lt hi.2⟩

theorem compact_drift {A J I : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) (radius : J → ℝ) (q : A → J → ℝ)
    (hc : ∀ j, Continuous (fun a => q a j))
    (hdetect : ∀ a ∈ K, ∃ j, q a j ≠ 0)
    {l : Filter I} (V : I → A) (d : I → J → ℝ)
    (hbal : ∀ j, Tendsto (fun i => d i j + q (V i) j) l (𝓝 0)) :
    ∃ (H : Finset J) (n : ℕ) (O : Set A), IsOpen O ∧ K ⊆ O ∧
      ∀ᶠ i in l, V i ∈ O → ∃ j ∈ H, radius j < (n : ℝ) + 1 ∧
        1 / ((n : ℝ) + 1) / 2 < |d i j| := by
  classical
  obtain ⟨H,n,O,ho,hK',hO⟩ := compact_finite_tests hK radius q hc hdetect
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hj (j : J) : ∀ᶠ i in l, |d i j + q (V i) j| < δ / 2 := by
    have hp : 0 < δ / 2 := by dsimp [δ]; positivity
    simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp (hbal j)) _ hp
  have hall (S : Finset J) : ∀ᶠ i in l, ∀ j ∈ S, |d i j + q (V i) j| < δ / 2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S _ ih =>
      filter_upwards [hj j, ih] with i hi hi'
      simpa only [Finset.forall_mem_insert] using And.intro hi hi'
  refine ⟨H,n,O,ho,hK',?_⟩
  filter_upwards [hall H] with i hi
  intro hx
  obtain ⟨j,hjH,hr,hq⟩ := hO _ hx
  refine ⟨j,hjH,hr,?_⟩
  change δ < |q (V i) j| at hq
  change δ / 2 < |d i j|
  have htri : |q (V i) j| ≤ |d i j + q (V i) j| + |d i j| := by
    simpa only [add_sub_cancel_left] using abs_sub (d i j + q (V i) j) (d i j)
  linarith [hi j hjH]

end ZoomWindow



end Problem
