import Mathlib

namespace Problem

open ContDiff Set MeasureTheory

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  cinf : ContDiff ℝ ∞ u₀
  solenoidal : ∀ x, divR u₀ x = 0
  rapid_decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure EulerGlobalSol
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  incompressible : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  init : ∀ x, v x 0 = u₀ x
  v_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  p_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    AdmissibleInit u₀ → ∃ v p, EulerGlobalSol u₀ v p


-- from e01/library/l00
theorem AdmissibleInit.deriv_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m u₀) 2 := by
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hf := ContDiff.continuous_iteratedFDeriv hm h.cinf
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  obtain ⟨C, hC⟩ := h.rapid_decay m 2
  have hw : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  apply (hw.const_mul (C ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h₂ : (1 + ‖x‖) ^ (2 : ℝ) = (1 + ‖x‖) ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 2
  have h₄ : (1 + ‖x‖) ^ (4 : ℝ) = (1 + ‖x‖) ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 4
  have hb := hC x
  rw [h₂] at hb
  change ‖‖iteratedFDeriv ℝ m u₀ x‖ ^ 2‖ ≤ C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity), h₄]
  calc
    ‖iteratedFDeriv ℝ m u₀ x‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by rw [div_pow, ← pow_mul, div_eq_mul_inv]

-- from e01/library/l01
theorem AdmissibleInit.deriv_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (fun x => ‖iteratedFDeriv ℝ m u₀ x‖) 2 :=
  (h.deriv_memLp_two m).norm

-- from e01/library/l02
theorem AdmissibleInit.velocity_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : MemLp (fun x => ‖u₀ x‖) 2 := by
  simpa only [norm_iteratedFDeriv_zero] using h.deriv_norm_memLp_two 0

-- from e01/library/l03
theorem AdmissibleInit.energy_integrable
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : Integrable (fun x => ‖u₀ x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq h.cinf.continuous.norm.aestronglyMeasurable).1
    h.velocity_norm_memLp_two

-- from e04/library/l00
namespace CircleCascade

theorem compression_integral {r u : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ t ∈ uIcc a b, 0 < r t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt r (u t) t)
    (hc : ContinuousOn u (uIcc a b)) :
    (∫ t in a..b, -(u t / r t)) = Real.log (r a / r b) := by
  have cr : ContinuousOn r (uIcc a b) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t => -Real.log (r t)) (f' := fun t => -(u t / r t))
    (fun t ht => ((hu t ht).log (hr t ht).ne').neg)
    (hc.div cr (fun t ht => (hr t ht).ne')).neg.intervalIntegrable
  rw [Real.log_div (hr a left_mem_uIcc).ne' (hr b right_mem_uIcc).ne']
  linarith only [he]

theorem pressure_work_derivative
    {r u F : ℝ → ℝ} {G t : ℝ} (hr : 0 < r t)
    (hu : HasDerivAt r (u t) t)
    (ha : HasDerivAt u (G ^ 2 / r t ^ 3 - F t) t) :
    HasDerivAt (fun s => -(r s * u s) - 2 * G * Real.log (r s))
      (r t * F t - (u t + G / r t) ^ 2) t := by
  convert (hu.mul ha).neg.sub ((hu.log hr.ne').const_mul (2 * G)) using 1 <;>
    field_simp [hr.ne'] <;> ring

theorem pressure_work_identity {r u F : ℝ → ℝ} {a b G : ℝ}
    (hr : ∀ t ∈ uIcc a b, 0 < r t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt r (u t) t)
    (ha : ∀ t ∈ uIcc a b, HasDerivAt u (G ^ 2 / r t ^ 3 - F t) t)
    (hF : ContinuousOn F (uIcc a b)) :
    (∫ t in a..b, r t * F t) =
      r a * u a - r b * u b + 2 * G * Real.log (r a / r b) +
        (∫ t in a..b, (u t + G / r t) ^ 2) := by
  have cr : ContinuousOn r (uIcc a b) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have cu : ContinuousOn u (uIcc a b) :=
    fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have cp : ContinuousOn (fun t => r t * F t) (uIcc a b) := cr.mul hF
  have cs : ContinuousOn (fun t => (u t + G / r t) ^ 2) (uIcc a b) :=
    (cu.add (continuousOn_const.div cr (fun t ht => (hr t ht).ne'))).pow 2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t => -(r t * u t) - 2 * G * Real.log (r t))
    (f' := fun t => r t * F t - (u t + G / r t) ^ 2)
    (fun t ht => pressure_work_derivative (hr t ht) (hu t ht) (ha t ht))
    (cp.sub cs).intervalIntegrable
  rw [intervalIntegral.integral_sub cp.intervalIntegrable cs.intervalIntegrable] at he
  rw [Real.log_div (hr a left_mem_uIcc).ne' (hr b right_mem_uIcc).ne']
  linear_combination he

theorem crossing_pressure_lower_bound {r u F : ℝ → ℝ} {a b G : ℝ} (hab : a ≤ b)
    (hr : ∀ t ∈ uIcc a b, 0 < r t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt r (u t) t)
    (ha : ∀ t ∈ uIcc a b, HasDerivAt u (G ^ 2 / r t ^ 3 - F t) t)
    (hF : ContinuousOn F (uIcc a b)) (hub : u b ≤ 0) :
    r a * u a + 2 * G * Real.log (r a / r b) ≤ ∫ t in a..b, r t * F t := by
  rw [pressure_work_identity hr hu ha hF]
  have hs : 0 ≤ ∫ t in a..b, (u t + G / r t) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  linarith only [hs, mul_nonpos_of_nonneg_of_nonpos (hr b right_mem_uIcc).le hub]

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem material_acceleration
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {t : ℝ} (ht : 0 < t)
    (hx : HasDerivAt x (v (x t) t) t) :
    HasDerivAt (fun s => v (x s) s) (-gradient (p · t) (x t)) t := by
  let V : X × ℝ → X := fun y => v y.1 y.2
  have hn : univ ×ˢ Ici (0 : ℝ) ∈ nhds (x t, t) :=
    prod_mem_nhds (by simp) (Ici_mem_nhds ht)
  have hd : DifferentiableAt ℝ V (x t, t) :=
    (hs.v_smooth.differentiableOn (by simp) _ (mem_of_mem_nhds hn)).differentiableAt hn
  let D := fderiv ℝ V (x t, t)
  have chain (k : ℝ → X × ℝ) (w : X × ℝ) (hk : k t = (x t, t))
      (hw : HasDerivAt k w t) : HasDerivAt (V ∘ k) (D w) t := by
    have hdk : HasFDerivAt V D (k t) := by rw [hk]; exact hd.hasFDerivAt
    exact hdk.comp_hasDerivAt t hw
  have hpath : HasDerivAt (fun s => v (x s) s) (D (v (x t) t, 1)) t :=
    chain (fun s => (x s, s)) _ rfl (hx.prodMk (hasDerivAt_id t))
  have htime : HasDerivAt (v (x t) ·) (D (0, 1)) t :=
    chain (fun s => (x t, s)) _ rfl ((hasDerivAt_const t (x t)).prodMk (hasDerivAt_id t))
  have hspaceMap : HasFDerivAt (fun y : X => (y, t))
      ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) (x t) :=
    (hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const t (x t))
  have hspace := (hd.hasFDerivAt.comp (x t) hspaceMap).fderiv
  have hpart : fderiv ℝ (v · t) (x t) (v (x t) t) = D (v (x t) t, 0) :=
    DFunLike.congr_fun hspace (v (x t) t)
  have he := hs.equation (x t) t ht.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), htime.deriv, hpart] at he
  have hsplit : D (v (x t) t, 1) = D (0, 1) + D (v (x t) t, 0) := by
    rw [← map_add]
    simp
  rwa [hsplit, he] at hpath

def axial (y w : X) : ℝ := y 0 * w 1 - y 1 * w 0

theorem material_angular_momentum
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {t : ℝ} (ht : 0 < t)
    (hx : HasDerivAt x (v (x t) t) t) :
    HasDerivAt (fun s => axial (x s) (v (x s) s))
      (axial (x t) (-gradient (p · t) (x t))) t := by
  have coord {q : ℝ → X} {d : X} (hq : HasDerivAt q d t) (i : Fin 3) :
      HasDerivAt (fun s => q s i) (d i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hq
  have hw := material_acceleration hs ht hx
  convert ((coord hx 0).mul (coord hw 1)).sub ((coord hx 1).mul (coord hw 0)) using 1
  all_goals first | rfl | (dsimp [axial]; ring)

theorem torque_free_endpoint
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {T : ℝ} (hT : 0 < T)
    (cx : ContinuousOn x (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (v (x t) t) t)
    (hp : ∀ t ∈ Ioo 0 T, axial (x t) (-gradient (p · t) (x t)) = 0) :
    axial (x T) (v (x T) T) = axial (x 0) (u₀ (x 0)) := by
  let L := fun t => axial (x t) (v (x t) t)
  let k := fun s : ℝ => (x s, s)
  have ck : ContinuousOn k (Icc 0 T) := cx.prodMk continuousOn_id
  have mk : MapsTo k (Icc 0 T) (univ ×ˢ Ici 0) := fun s hs' => ⟨mem_univ _, hs'.1⟩
  have cv : ContinuousOn (fun s => v (x s) s) (Icc 0 T) := hs.v_smooth.continuousOn.comp ck mk
  have cc {q : ℝ → X} (cq : ContinuousOn q (Icc 0 T)) (i : Fin 3) :
      ContinuousOn (fun s => q s i) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn cq
  have cL : ContinuousOn L (Icc 0 T) :=
    ((cc cx 0).mul (cc cv 1)).sub ((cc cx 1).mul (cc cv 0))
  have dL (s : ℝ) (hs' : s ∈ Ioo 0 T) : HasDerivAt L 0 s := by
    rw [← hp s hs']
    exact material_angular_momentum hs hs'.1 (hx s hs')
  obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope L hT cL
    (fun s hs' => (dL s hs').differentiableAt.differentiableWithinAt)
  rw [(dL c hc).deriv] at h
  have he : L T = L 0 := by
    have he' := (eq_div_iff (sub_ne_zero.mpr hT.ne')).mp h
    linarith
  simpa only [L, hs.init] using he

theorem no_finite_cascade
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {τ : ℕ → ℝ} {T : ℝ}
    (ht : ∀ n, 0 < τ n) (hT : 0 ≤ T)
    (hτ : Filter.Tendsto τ Filter.atTop (nhds T))
    (hy : Filter.Tendsto (fun n => x (τ n)) Filter.atTop (nhds 0))
    (cx : ∀ n, ContinuousOn x (Icc 0 (τ n)))
    (hx : ∀ n t, t ∈ Ioo 0 (τ n) → HasDerivAt x (v (x t) t) t)
    (hp : ∀ n t, t ∈ Ioo 0 (τ n) → axial (x t) (-gradient (p · t) (x t)) = 0) :
    axial (x 0) (u₀ (x 0)) = 0 := by
  have hm : Filter.Tendsto (fun n => (x (τ n), τ n)) Filter.atTop
      (nhdsWithin (0, T) (univ ×ˢ Ici 0)) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨hy.prodMk_nhds hτ,
      Filter.Eventually.of_forall (fun n => ⟨mem_univ _, (ht n).le⟩)⟩
  have hc : ContinuousWithinAt (↿v) (univ ×ˢ Ici 0) (0, T) :=
    hs.v_smooth.continuousOn _ ⟨mem_univ _, hT⟩
  have hv : Filter.Tendsto (fun n => v (x (τ n)) (τ n)) Filter.atTop (nhds (v 0 T)) :=
    hc.tendsto.comp hm
  have coord {q : ℕ → X} {w : X} (hq : Filter.Tendsto q Filter.atTop (nhds w)) (i : Fin 3) :
      Filter.Tendsto (fun n => q n i) Filter.atTop (nhds (w i)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hq
  have hL : Filter.Tendsto (fun n => axial (x (τ n)) (v (x (τ n)) (τ n))) Filter.atTop
      (nhds (axial 0 (v 0 T))) :=
    ((coord hy 0).mul (coord hv 1)).sub ((coord hy 1).mul (coord hv 0))
  have hG (n : ℕ) := torque_free_endpoint hs (ht n) (cx n) (hx n) (hp n)
  have hconst : Filter.Tendsto (fun n => axial (x (τ n)) (v (x (τ n)) (τ n))) Filter.atTop
      (nhds (axial (x 0) (u₀ (x 0)))) := by
    simp_rw [hG]
    exact tendsto_const_nhds
  simpa [axial] using tendsto_nhds_unique hconst hL

end CircleCascade

-- from e04/library/l01
namespace CirclePressure

theorem hasDerivAt_radialWork {r v : ℝ → ℝ} {t g H b : ℝ}
    (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v ((g ^ 2 - H) / r t ^ 3) t) (hpos : 0 < r t) :
    HasDerivAt (fun s => v s ^ 2 - b / r s ^ 2)
      (2 * v t * (g ^ 2 + b - H) / r t ^ 3) t := by
  convert (hv.pow 2).sub ((hasDerivAt_const t b).div (hr.pow 2)
    (pow_ne_zero 2 hpos.ne')) using 1 <;>
    dsimp <;> field_simp [hpos.ne'] <;> ring

structure RadialLeg (r v H : ℝ → ℝ) (g a b : ℝ) : Prop where
  r_cont : ContinuousOn r (Icc a b)
  v_cont : ContinuousOn v (Icc a b)
  pos : ∀ t ∈ Icc a b, 0 < r t
  vel : ∀ t ∈ Ioo a b, HasDerivAt r (v t) t
  acc : ∀ t ∈ Ioo a b, HasDerivAt v ((g ^ 2 - H t) / r t ^ 3) t

variable {r v H : ℝ → ℝ} {g a b : ℝ}

theorem RadialLeg.work_step (L : RadialLeg r v H g a b) (hab : a < b) (k : ℝ) :
    ∃ c ∈ Ioo a b,
      (v b ^ 2 - k / r b ^ 2) - (v a ^ 2 - k / r a ^ 2) =
        (2 * v c * (g ^ 2 + k - H c) / r c ^ 3) * (b - a) := by
  let F := fun t => v t ^ 2 - k / r t ^ 2
  have hC : ContinuousOn F (Icc a b) :=
    (L.v_cont.pow 2).sub (continuousOn_const.div (L.r_cont.pow 2)
      (fun t ht => pow_ne_zero 2 (L.pos t ht).ne'))
  have hD : ∀ t ∈ Ioo a b, HasDerivAt F
      (2 * v t * (g ^ 2 + k - H t) / r t ^ 3) t := by
    intro t ht
    have hpos := L.pos t ⟨ht.1.le, ht.2.le⟩
    convert ((L.acc t ht).pow 2).sub ((hasDerivAt_const t k).div
      ((L.vel t ht).pow 2) (pow_ne_zero 2 hpos.ne')) using 1 <;>
      dsimp [F] <;> field_simp [hpos.ne'] <;> ring
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F _ hab hC hD
  exact ⟨c, hc, (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp he.symm⟩

theorem RadialLeg.dyadic_pressure_sample (L : RadialLeg r v H g a b)
    (hab : a < b) (half : r a = 2 * r b) (inward : ∀ t ∈ Ioo a b, v t < 0) :
    ∃ c ∈ Ioo a b, 3 * (H c - g ^ 2) =
      4 * (r b * v b) ^ 2 - (r a * v a) ^ 2 := by
  let k := (4 * (r b * v b) ^ 2 - (r a * v a) ^ 2) / 3
  have hb := L.pos b ⟨hab.le, le_rfl⟩
  have hEnd : (v b ^ 2 - k / r b ^ 2) - (v a ^ 2 - k / r a ^ 2) = 0 := by
    dsimp [k]
    rw [half]
    field_simp [hb.ne'] <;> ring
  obtain ⟨c, hc, he⟩ := L.work_step hab k
  have hr := L.pos c ⟨hc.1.le, hc.2.le⟩
  have hz := (mul_eq_zero.mp (he.symm.trans hEnd)).resolve_right
    (sub_ne_zero.mpr hab.ne')
  have hn := ((div_eq_iff (pow_ne_zero 3 hr.ne')).mp hz).trans (zero_mul _)
  have hk := (mul_eq_zero.mp hn).resolve_left
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (inward c hc).ne)
  refine ⟨c, hc, ?_⟩
  dsimp [k] at hk
  linarith only [hk]

theorem dyadic_deficit_budget (τ δ : ℕ → ℝ)
    (legs : ∀ n, RadialLeg r v H g (τ n) (τ (n + 1)))
    (ordered : ∀ n, τ n < τ (n + 1))
    (half : ∀ n, r (τ n) = 2 * r (τ (n + 1)))
    (inward : ∀ n, ∀ t ∈ Ioo (τ n) (τ (n + 1)), v t < 0)
    (deficit : ∀ n, ∀ t ∈ Ioo (τ n) (τ (n + 1)), H t ≤ g ^ 2 - δ n)
    (N : ℕ) :
    3 * (∑ j ∈ Finset.range N, (4 : ℝ) ^ j * δ j) +
      (4 : ℝ) ^ N * (r (τ N) * v (τ N)) ^ 2 ≤ (r (τ 0) * v (τ 0)) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc, he⟩ :=
      (legs n).dyadic_pressure_sample (ordered n) (half n) (inward n)
    have hstep : 3 * δ n + 4 * (r (τ (n + 1)) * v (τ (n + 1))) ^ 2 ≤
        (r (τ n) * v (τ n)) ^ 2 := by
      linarith only [he, deficit n c hc]
    have hscale := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (4 : ℝ) ^ n by positivity)
    rw [Finset.sum_range_succ, pow_succ (4 : ℝ) n]
    nlinarith only [ih, hscale]

end CirclePressure

-- from e06/library/l00
namespace VortexTube

theorem log_strength_cost {z d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ∀ s ∈ uIcc a b, 0 < z s)
    (hd : ContinuousOn d (uIcc a b))
    (hline : ∀ s ∈ uIcc a b, HasDerivAt z (-(d s) * z s) s) :
    (∫ s in a..b, d s) = Real.log (z a / z b) ∧
      |Real.log (z a / z b)| ≤ ∫ s in a..b, |d s| := by
  have hlog (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun y => Real.log (z y)) (-(d s)) s := by
    convert (hline s hs).log (hz s hs).ne' using 1 <;>
      field_simp [(hz s hs).ne']
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun s => Real.log (z s)) (f' := fun s => -(d s))
    hlog hd.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg] at he
  have hid : (∫ s in a..b, d s) = Real.log (z a / z b) := by
    rw [Real.log_div (hz a left_mem_uIcc).ne' (hz b right_mem_uIcc).ne']
    linarith only [he]
  refine ⟨hid, ?_⟩
  rw [← hid, abs_le]
  have h₁ : (∫ s in a..b, d s) ≤ ∫ s in a..b, |d s| :=
    intervalIntegral.integral_mono_on hab hd.intervalIntegrable
      hd.abs.intervalIntegrable (fun s _ => le_abs_self (d s))
  have h₂ : (∫ s in a..b, -(d s)) ≤ ∫ s in a..b, |d s| :=
    intervalIntegral.integral_mono_on hab hd.neg.intervalIntegrable
      hd.abs.intervalIntegrable (fun s _ => neg_le_abs (d s))
  rw [intervalIntegral.integral_neg] at h₂
  exact ⟨by linarith only [h₂], h₁⟩

theorem far_end_lower_bound {z d : ℝ → ℝ} {a b B M : ℝ} (hab : a ≤ b)
    (hz : ∀ s ∈ uIcc a b, 0 < z s)
    (hd : ContinuousOn d (uIcc a b))
    (hline : ∀ s ∈ uIcc a b, HasDerivAt z (-(d s) * z s) s)
    (hpeak : M ≤ z a) (hcost : (∫ s in a..b, |d s|) ≤ B) :
    M / Real.exp B ≤ z b := by
  have h := (le_abs_self (Real.log (z a / z b))).trans
    ((log_strength_cost hab hz hd hline).2.trans hcost)
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (div_pos (hz a left_mem_uIcc) (hz b right_mem_uIcc))] at he
  apply (div_le_iff₀ (Real.exp_pos B)).2
  simpa only [mul_comm] using hpeak.trans ((div_le_iff₀ (hz b right_mem_uIcc)).1 he)

theorem pulled_length_ratio {z₀ z₁ d : ℝ → ℝ} {L Ω B M : ℝ}
    (hL : 0 ≤ L) (hΩ : 0 < Ω) (hM : 0 ≤ M)
    (hc₀ : ContinuousOn z₀ (uIcc 0 L))
    (hz₀ : ∀ q ∈ uIcc 0 L, 0 < z₀ q ∧ z₀ q ≤ Ω)
    (hz₁ : ∀ q ∈ uIcc 0 L, 0 < z₁ q)
    (hd : ContinuousOn d (uIcc 0 L))
    (hline : ∀ q ∈ uIcc 0 L, HasDerivAt z₁ (-(d q) * z₁ q) q)
    (hpeak : M ≤ z₁ 0)
    (hcost : ∀ q ∈ Icc 0 L, (∫ s in 0..q, |d s|) ≤ B) :
    M / (Ω * Real.exp B) * L ≤ ∫ q in 0..L, z₁ q / z₀ q := by
  have hc₁ : ContinuousOn z₁ (uIcc 0 L) :=
    fun q hq => (hline q hq).continuousAt.continuousWithinAt
  have hc := hc₁.div hc₀ (fun q hq => (hz₀ q hq).1.ne')
  have hp (q : ℝ) (hq : q ∈ Icc 0 L) : M / (Ω * Real.exp B) ≤ z₁ q / z₀ q := by
    have hsub : uIcc 0 q ⊆ uIcc 0 L := by
      rw [uIcc_of_le hq.1, uIcc_of_le hL]
      exact Icc_subset_Icc le_rfl hq.2
    have hq' := hsub right_mem_uIcc
    have hend := far_end_lower_bound hq.1 (fun s hs => hz₁ s (hsub hs))
      (hd.mono hsub) (fun s hs => hline s (hsub hs)) hpeak (hcost q hq)
    apply (le_div_iff₀ (hz₀ q hq').1).2
    calc
      M / (Ω * Real.exp B) * z₀ q ≤ M / (Ω * Real.exp B) * Ω :=
        mul_le_mul_of_nonneg_left (hz₀ q hq').2 (by positivity)
      _ = M / Real.exp B := by field_simp
      _ ≤ z₁ q := hend
  have hi : (∫ _q in 0..L, M / (Ω * Real.exp B)) ≤ ∫ q in 0..L, z₁ q / z₀ q :=
    intervalIntegral.integral_mono_on hL intervalIntegrable_const hc.intervalIntegrable hp
  calc
    M / (Ω * Real.exp B) * L = ∫ _q in 0..L, M / (Ω * Real.exp B) := by
      simp [intervalIntegral.integral_const, smul_eq_mul] <;> ring
    _ ≤ _ := hi

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem line_integration_by_parts
    {w ξ wq ξq : ℝ → X} {a b : ℝ}
    (hw : ∀ q ∈ uIcc a b, HasDerivAt w (wq q) q)
    (hξ : ∀ q ∈ uIcc a b, HasDerivAt ξ (ξq q) q)
    (cw : ContinuousOn wq (uIcc a b))
    (cξ : ContinuousOn ξq (uIcc a b)) :
    (∫ q in a..b, Inner.inner ℝ (wq q) (ξ q)) =
      Inner.inner ℝ (w b) (ξ b) - Inner.inner ℝ (w a) (ξ a) -
        ∫ q in a..b, Inner.inner ℝ (w q) (ξq q) := by
  have hwc : ContinuousOn w (uIcc a b) :=
    fun q hq => (hw q hq).continuousAt.continuousWithinAt
  have hξc : ContinuousOn ξ (uIcc a b) :=
    fun q hq => (hξ q hq).continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun q => Inner.inner ℝ (wq q) (ξ q)) (uIcc a b) :=
    cw.inner hξc
  have hk : ContinuousOn (fun q => Inner.inner ℝ (w q) (ξq q)) (uIcc a b) :=
    hwc.inner cξ
  have hprod (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => Inner.inner ℝ (w s) (ξ s))
        (Inner.inner ℝ (wq q) (ξ q) + Inner.inner ℝ (w q) (ξq q)) q := by
    simpa only [add_comm] using HasDerivAt.inner ℝ (hw q hq) (hξ q hq)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) hprod (hs.add hk).intervalIntegrable
  rw [intervalIntegral.integral_add hs.intervalIntegrable hk.intervalIntegrable] at he
  linarith only [he]

theorem tangent_norm_rate {Y : ℝ → X} {w : X} {t : ℝ}
    (hY : HasDerivAt Y w t) (hn : 0 < ‖Y t‖) :
    HasDerivAt (fun s => ‖Y s‖) (Inner.inner ℝ (Y t) w / ‖Y t‖) t := by
  have hd := hY.norm_sq.sqrt (pow_ne_zero 2 hn.ne')
  simp only [Real.sqrt_sq, norm_nonneg] at hd
  convert hd using 1
  field_simp [hn.ne'] <;> ring

theorem flux_length_balance {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [SFinite ν] {a b : ℝ} (hab : a ≤ b)
    (L e k : A → ℝ → ℝ)
    (ha : Integrable (fun y => L y a) ν)
    (hb : Integrable (fun y => L y b) ν)
    (hd : ∀ᵐ y ∂ν, ∀ t ∈ uIcc a b, HasDerivAt (L y) (e y t - k y t) t)
    (hi : ∀ᵐ y ∂ν, IntervalIntegrable (fun t => e y t - k y t) volume a b)
    (hp : Integrable (Function.uncurry (fun y t => e y t - k y t))
      (ν.prod (volume.restrict (Ioc a b)))) :
    (∫ y, L y b ∂ν) - (∫ y, L y a ∂ν) =
      ∫ t in a..b, ∫ y, e y t - k y t ∂ν := by
  rw [← integral_sub hb ha, intervalIntegral.integral_of_le hab]
  calc
    (∫ y, L y b - L y a ∂ν) =
        ∫ y, (∫ t in Ioc a b, e y t - k y t) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hd, hi] with y dy iy
      rw [← intervalIntegral.integral_of_le hab]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (dy) iy).symm
    _ = _ := integral_integral_swap hp

theorem doubling_time_budget {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] {a b c ℓ Q : ℝ} (hab : a ≤ b)
    (hc : 0 ≤ c) (hQ : 0 < Q) (L₀ L₁ : A → ℝ) (e k : A → ℝ → ℝ)
    (h₀ : Integrable L₀ ν) (h₁ : Integrable L₁ ν)
    (hbase : ∀ᵐ y ∂ν, ℓ ≤ L₀ y)
    (hgain : ∀ᵐ y ∂ν, (1 + c) * L₀ y ≤ L₁ y)
    (hbal : (∫ y, L₁ y ∂ν) - (∫ y, L₀ y ∂ν) =
      ∫ t in a..b, ∫ y, e y t - k y t ∂ν)
    (hi : IntervalIntegrable (fun t => ∫ y, e y t - k y t ∂ν) volume a b)
    (hrate : ∀ t ∈ Icc a b, (∫ y, e y t - k y t ∂ν) ≤ Q) :
    c * (ν.real univ * ℓ) / Q ≤ b - a := by
  have hmass : ν.real univ * ℓ ≤ ∫ y, L₀ y ∂ν := by
    simpa only [integral_const, smul_eq_mul] using
      (integral_mono_ae (integrable_const ℓ) h₀ hbase)
  have hg : (1 + c) * (∫ y, L₀ y ∂ν) ≤ ∫ y, L₁ y ∂ν := by
    simpa only [integral_const_mul] using
      (integral_mono_ae (h₀.const_mul (1 + c)) h₁ hgain)
  have ht : (∫ t in a..b, ∫ y, e y t - k y t ∂ν) ≤ ∫ _t in a..b, Q :=
    intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hrate
  rw [intervalIntegral.integral_const, smul_eq_mul] at ht
  apply (div_le_iff₀ hQ).2
  calc
    c * (ν.real univ * ℓ) ≤ c * (∫ y, L₀ y ∂ν) :=
      mul_le_mul_of_nonneg_left hmass hc
    _ ≤ (∫ y, L₁ y ∂ν) - (∫ y, L₀ y ∂ν) := by linarith only [hg]
    _ ≤ (b - a) * Q := hbal ▸ ht

end VortexTube

-- from e06/library/l01
namespace VortexTube

theorem centered_deriv (S q : ℝ) :
    HasDerivAt (fun x : ℝ => S / 2 - x) (-1) q := by
  convert (hasDerivAt_const q (S / 2)).sub (hasDerivAt_id q) using 1 <;>
    first | rfl | norm_num [Pi.sub_def, id]

theorem cutoff_moment {χ d : ℝ → ℝ} {S : ℝ}
    (hχ : ∀ q ∈ uIcc 0 S, HasDerivAt χ (d q) q)
    (cd : ContinuousOn d (uIcc 0 S)) (h₀ : χ 0 = 0) (hS : χ S = 0) :
    (∫ q in 0..S, (S / 2 - q) * d q) = ∫ q in 0..S, χ q := by
  have cχ : ContinuousOn χ (uIcc 0 S) :=
    fun q hq => (hχ q hq).continuousAt.continuousWithinAt
  have cm : ContinuousOn (fun q : ℝ => (S / 2 - q) * d q) (uIcc 0 S) :=
    (continuousOn_const.sub continuousOn_id).mul cd
  have hd (q : ℝ) (hq : q ∈ uIcc 0 S) :
      HasDerivAt (fun x => (S / 2 - x) * χ x) ((S / 2 - q) * d q - χ q) q := by
    convert (centered_deriv S q).mul (hχ q hq) using 1 <;> first | rfl | ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cm.sub cχ).intervalIntegrable
  rw [intervalIntegral.integral_sub cm.intervalIntegrable cχ.intervalIntegrable] at he
  simpa only [hS, h₀, mul_zero, sub_zero, sub_eq_zero] using he

theorem centered_second_moment (S : ℝ) :
    (∫ q in 0..S, (S / 2 - q) ^ 2) = S ^ 3 / 12 := by
  have hd (q : ℝ) (_ : q ∈ uIcc 0 S) :
      HasDerivAt (fun x : ℝ => (-1 / 3 : ℝ) * (S / 2 - x) ^ 3) ((S / 2 - q) ^ 2) q := by
    convert ((centered_deriv S q).pow 3).const_mul (-1 / 3 : ℝ) using 1 <;>
      first | rfl | (norm_num <;> ring)
  have hc : Continuous (fun q : ℝ => (S / 2 - q) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 S)]
  ring

theorem cutoff_efficiency {χ d : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hχ : ∀ q ∈ uIcc 0 S, HasDerivAt χ (d q) q)
    (cd : ContinuousOn d (uIcc 0 S)) (ha : χ 0 = 0) (hb : χ S = 0) :
    (∫ q in 0..S, χ q) ^ 2 ≤ S ^ 3 / 12 * ∫ q in 0..S, (d q) ^ 2 := by
  let A := ∫ q in 0..S, χ q
  let M := S ^ 3 / 12
  let m := fun q : ℝ => S / 2 - q
  have cm : ContinuousOn m (uIcc 0 S) := continuousOn_const.sub continuousOn_id
  have hm : 0 < M := by dsimp [M]; positivity
  have hmd : (∫ q in 0..S, m q * d q) = A := cutoff_moment hχ cd ha hb
  have hmm : (∫ q in 0..S, m q ^ 2) = M := centered_second_moment S
  let f := fun q => M ^ 2 * d q ^ 2
  let g := fun q => (2 * M * A) * (m q * d q)
  let h := fun q => A ^ 2 * m q ^ 2
  have cf : ContinuousOn f (uIcc 0 S) := continuousOn_const.mul (cd.pow 2)
  have cg : ContinuousOn g (uIcc 0 S) := continuousOn_const.mul (cm.mul cd)
  have ch : ContinuousOn h (uIcc 0 S) := continuousOn_const.mul (cm.pow 2)
  have hn : 0 ≤ ∫ q in 0..S, (f q - g q) + h q := by
    apply intervalIntegral.integral_nonneg hS.le
    intro q _
    dsimp [f, g, h]
    nlinarith only [sq_nonneg (M * d q - A * m q)]
  have iSub : IntervalIntegrable (fun q => f q - g q) volume 0 S :=
    cf.intervalIntegrable.sub cg.intervalIntegrable
  rw [intervalIntegral.integral_add iSub ch.intervalIntegrable,
    intervalIntegral.integral_sub cf.intervalIntegrable cg.intervalIntegrable] at hn
  dsimp only [f, g, h] at hn
  simp only [intervalIntegral.integral_const_mul, hmd, hmm] at hn
  change A ^ 2 ≤ M * ∫ q in 0..S, d q ^ 2
  by_contra! hbad
  nlinarith only [hn, mul_pos hm (sub_pos.mpr hbad)]

end VortexTube

-- from e06/library/l02
namespace VortexTube

theorem endpoint_displacement_cost {z d : ℝ → ℝ} {S h : ℝ}
    (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hz : ∀ q ∈ uIcc 0 S, HasDerivAt z (d q) q)
    (cd : ContinuousOn d (uIcc 0 S))
    (hl : ∀ q ∈ Icc 0 S, h ≤ d q) :
    h ^ 2 * S ^ 3 / 12 ≤ ∫ q in 0..S, z q ^ 2 := by
  let m := fun q : ℝ => q - S / 2
  let w := fun q : ℝ => q * (S - q)
  let k := fun q : ℝ => z q - h * m q
  let F := fun q => (h ^ 2 / 3) * m q ^ 3 - h * (w q * k q)
  let g := fun q : ℝ =>
    h ^ 2 * m q ^ 2 - h * ((S - 2 * q) * k q + w q * (d q - h))
  have dm (q : ℝ) : HasDerivAt m 1 q := (hasDerivAt_id q).sub_const (S / 2)
  have dw (q : ℝ) : HasDerivAt w (S - 2 * q) q := by
    have dn : HasDerivAt (fun x : ℝ => S - x) (-1) q := by
      convert (hasDerivAt_const q S).sub (hasDerivAt_id q) using 1 <;>
        first | rfl | norm_num [Pi.sub_def, id]
    convert (hasDerivAt_id q).mul dn using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hF (q : ℝ) (hq : q ∈ uIcc 0 S) : HasDerivAt F (g q) q := by
    have dk : HasDerivAt k (d q - h) q := by
      convert (hz q hq).sub ((dm q).const_mul h) using 1 <;> first | rfl | ring
    convert (((dm q).pow 3).const_mul (h ^ 2 / 3)).sub
      (((dw q).mul dk).const_mul h) using 1 <;>
      first | rfl | (simp only [g, Nat.cast_ofNat, Nat.reduceSub]; ring)
  have cz : ContinuousOn z (uIcc 0 S) :=
    fun q hq => (hz q hq).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (uIcc 0 S) := by
    dsimp [g, k, w, m]
    fun_prop
  have hi : (∫ q in 0..S, g q) ≤ ∫ q in 0..S, z q ^ 2 := by
    apply intervalIntegral.integral_mono_on hS cg.intervalIntegrable
      (cz.pow 2).intervalIntegrable
    intro q hq
    have hw := mul_nonneg (mul_nonneg hh (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)))
      (sub_nonneg.mpr (hl q hq))
    dsimp [g, k, w, m]
    nlinarith only [hw, sq_nonneg (z q - h * (q - S / 2))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF cg.intervalIntegrable] at hi
  calc
    h ^ 2 * S ^ 3 / 12 = F S - F 0 := by dsimp [F, m, w, k]; ring
    _ ≤ _ := hi

theorem projected_time_action {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (cw : ContinuousOn w (uIcc a b)) :
    (∫ t in a..b, w t) ^ 2 ≤ (b - a) * ∫ t in a..b, w t ^ 2 := by
  let m := (∫ t in a..b, w t) / (b - a)
  have cl : ContinuousOn (fun t => (2 * m) * w t) (uIcc a b) :=
    continuousOn_const.mul cw
  have cs : ContinuousOn (fun t => w t ^ 2) (uIcc a b) := cw.pow 2
  have cr : ContinuousOn (fun t => w t ^ 2 + m ^ 2) (uIcc a b) :=
    cs.add continuousOn_const
  have hv : (∫ t in a..b, (2 * m) * w t) ≤ ∫ t in a..b, w t ^ 2 + m ^ 2 :=
    intervalIntegral.integral_mono_on hab.le cl.intervalIntegrable cr.intervalIntegrable
      (fun t _ => by nlinarith only [sq_nonneg (w t - m)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add cs.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hv
  have hm : (∫ t in a..b, w t) = (b - a) * m := by
    dsimp [m]
    field_simp [sub_ne_zero.mpr hab.ne'] <;> ring
  rw [hm] at hv ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hab.le)]

theorem tube_displacement_action {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ] (w : A → ℝ → ℝ) {a b E : ℝ} (hab : a < b)
    (cw : ∀ᵐ y ∂μ, ContinuousOn (w y) (uIcc a b))
    (iz : Integrable (fun y => (∫ t in a..b, w y t) ^ 2) μ)
    (ia : Integrable (fun y => ∫ t in a..b, w y t ^ 2) μ)
    (ip : Integrable (Function.uncurry (fun y t => w y t ^ 2))
      (μ.prod (volume.restrict (Ioc a b))))
    (it : IntervalIntegrable (fun t => ∫ y, w y t ^ 2 ∂μ) volume a b)
    (hE : ∀ t ∈ Icc a b, (∫ y, w y t ^ 2 ∂μ) ≤ E) :
    (∫ y, (∫ t in a..b, w y t) ^ 2 ∂μ) ≤ (b - a) ^ 2 * E := by
  have hp : ∀ᵐ y ∂μ, (∫ t in a..b, w y t) ^ 2 ≤ (b - a) * ∫ t in a..b, w y t ^ 2 :=
    cw.mono (fun y hy => projected_time_action hab hy)
  have hi : (∫ y, (∫ t in a..b, w y t) ^ 2 ∂μ) ≤
      (b - a) * ∫ y, (∫ t in a..b, w y t ^ 2) ∂μ := by
    simpa only [integral_const_mul] using (integral_mono_ae iz (ia.const_mul (b - a)) hp)
  have hs : (∫ y, (∫ t in a..b, w y t ^ 2) ∂μ) =
      ∫ t in a..b, ∫ y, w y t ^ 2 ∂μ := by
    simp only [intervalIntegral.integral_of_le hab.le]
    exact integral_integral_swap ip
  have he : (∫ t in a..b, ∫ y, w y t ^ 2 ∂μ) ≤ ∫ _t in a..b, E :=
    intervalIntegral.integral_mono_on hab.le it intervalIntegrable_const hE
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  rw [hs] at hi
  exact hi.trans (by nlinarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab.le)])

theorem coherent_doubling_time {A : Type*} [MeasurableSpace A]
    (ν : Measure A) (S Z : A → ℝ) {h E a b : ℝ} (hab : a ≤ b) (hE : 0 < E)
    (iS : Integrable (fun y => S y ^ 3) ν) (iZ : Integrable Z ν)
    (hline : ∀ᵐ y ∂ν, (h ^ 2 / 12) * S y ^ 3 ≤ Z y)
    (haction : (∫ y, Z y ∂ν) ≤ (b - a) ^ 2 * E) :
    Real.sqrt ((h ^ 2 / 12) * (∫ y, S y ^ 3 ∂ν) / E) ≤ b - a := by
  have hi : (h ^ 2 / 12) * (∫ y, S y ^ 3 ∂ν) ≤ ∫ y, Z y ∂ν := by
    simpa only [integral_const_mul] using
      (integral_mono_ae (iS.const_mul (h ^ 2 / 12)) iZ hline)
  calc
    _ ≤ Real.sqrt ((b - a) ^ 2) := Real.sqrt_le_sqrt ((div_le_iff₀ hE).2 (hi.trans haction))
    _ = _ := Real.sqrt_sq (sub_nonneg.mpr hab)

theorem no_accumulation_of_unbounded_budget {τ g : ℕ → ℝ}
    (hleg : ∀ n, g n ≤ τ (n + 1) - τ n)
    (hbudget : ∀ B : ℝ, ∃ N, B < ∑ j ∈ Finset.range N, g j) :
    ¬ ∃ T : ℝ, ∀ n, τ n ≤ T := by
  have hs (N : ℕ) : (∑ j ∈ Finset.range N, g j) ≤ τ N - τ 0 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hleg n]
  rintro ⟨T, hT⟩
  obtain ⟨N, hN⟩ := hbudget (T - τ 0)
  linarith only [hs N, hN, hT N]

end VortexTube

-- from e06/library/l03
namespace VortexTube.AffineCore

theorem material_acceleration {x y z ε : ℝ → ℝ} {c t : ℝ}
    (he : 0 < ε t) (ht : HasDerivAt ε (-1) t)
    (hx : HasDerivAt x ((-(x t / 2) - c * y t) / ε t) t)
    (hy : HasDerivAt y ((c * x t - y t / 2) / ε t) t)
    (hz : HasDerivAt z (z t / ε t) t) :
    HasDerivAt (fun s => (-(x s / 2) - c * y s) / ε s)
      (-((1 / 4 + c ^ 2) * x t) / ε t ^ 2) t ∧
    HasDerivAt (fun s => (c * x s - y s / 2) / ε s)
      (-((1 / 4 + c ^ 2) * y t) / ε t ^ 2) t ∧
    HasDerivAt (fun s => z s / ε s) (2 * z t / ε t ^ 2) t := by
  refine ⟨?_, ?_, ?_⟩
  · convert (((hx.div_const 2).neg.sub (hy.const_mul c)).div ht he.ne') using 1 <;>
      first | rfl | (simp only [Pi.sub_apply, Pi.neg_apply] <;> field_simp [he.ne'] <;> ring)
  · convert (((hx.const_mul c).sub (hy.div_const 2)).div ht he.ne') using 1 <;>
      first | rfl | (simp only [Pi.sub_apply] <;> field_simp [he.ne'] <;> ring)
  · convert hz.div ht he.ne' using 1 <;> first | rfl | (field_simp [he.ne'] <;> ring)

end VortexTube.AffineCore

-- from e06/library/l04
namespace VortexTube.CompactCore

theorem fixed_flux_cap_budget (Φ : ℝ) {e : ℝ} (hΦ : 0 < Φ) (he : 0 < e) :
    let Z := e * Real.sqrt e
    Z / e ^ 2 = 1 / Real.sqrt e ∧
    Φ * (Z / e - Z / (2 * e)) / (Φ * (Z / e ^ 2)) = e / 2 := by
  dsimp only
  constructor
  · have hs := Real.sq_sqrt he.le
    field_simp [he.ne', (Real.sqrt_pos.mpr he).ne'] <;>
      nlinarith only [hs, congrArg (fun x : ℝ => e * x) hs]
  · field_simp [hΦ.ne', he.ne', (Real.sqrt_pos.mpr he).ne'] <;> ring

end VortexTube.CompactCore

namespace EquatorialDisk

theorem strain_moments {s ds d : ℝ → ℝ} {R : ℝ}
    (hs : ∀ q ∈ uIcc 0 R, HasDerivAt s (ds q) q)
    (hd : ∀ q ∈ uIcc 0 R, d q = -2 * s q - q * ds q)
    (cd : ContinuousOn d (uIcc 0 R)) (cs : ContinuousOn ds (uIcc 0 R)) :
    (∫ q in 0..R, q * d q) = -(R ^ 2 * s R) ∧
    (∫ q in 0..R, q * d q ^ 2) =
      2 * R ^ 2 * s R ^ 2 + ∫ q in 0..R, q ^ 3 * ds q ^ 2 := by
  have h₁ (q : ℝ) (hq : q ∈ uIcc 0 R) :
      HasDerivAt (fun x => -(x ^ 2 * s x)) (q * d q) q := by
    convert (((hasDerivAt_id q).pow 2).mul (hs q hq)).neg using 1 <;>
      first | rfl | (simp only [Pi.pow_apply, id_eq, hd q hq, Nat.cast_ofNat,
        Nat.reduceSub, pow_one]; ring)
  have h₂ (q : ℝ) (hq : q ∈ uIcc 0 R) :
      HasDerivAt (fun x => 2 * (x ^ 2 * s x ^ 2))
        (q * d q ^ 2 - q ^ 3 * ds q ^ 2) q := by
    convert ((((hasDerivAt_id q).pow 2).mul ((hs q hq).pow 2)).const_mul 2) using 1 <;>
      first | rfl | (simp only [Pi.pow_apply, id_eq, hd q hq, Nat.cast_ofNat,
        Nat.reduceSub, pow_one]; ring)
  have c₁ : ContinuousOn (fun q => q * d q ^ 2) (uIcc 0 R) :=
    continuousOn_id.mul (cd.pow 2)
  have c₂ : ContinuousOn (fun q => q ^ 3 * ds q ^ 2) (uIcc 0 R) :=
    (continuousOn_id.pow 3).mul (cs.pow 2)
  constructor
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt h₁
      (continuousOn_id.mul cd).intervalIntegrable
  · have he := intervalIntegral.integral_eq_sub_of_hasDerivAt h₂ (c₁.sub c₂).intervalIntegrable
    rw [intervalIntegral.integral_sub c₁.intervalIntegrable c₂.intervalIntegrable] at he
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, sub_zero] at he
    linarith only [he]

theorem annular_shear_cost {s ds : ℝ → ℝ} {ρ R : ℝ} (hρ : 0 < ρ) (hlt : ρ < R)
    (hs : ∀ q ∈ uIcc ρ R, HasDerivAt s (ds q) q)
    (cs : ContinuousOn ds (uIcc ρ R)) :
    2 * ρ ^ 2 * R ^ 2 * (s R - s ρ) ^ 2 ≤
      (R ^ 2 - ρ ^ 2) * ∫ q in ρ..R, q ^ 3 * ds q ^ 2 := by
  have hR := hρ.trans hlt
  have hΔ : 0 < R ^ 2 - ρ ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr hlt) (add_pos hR hρ)]
  let K := 2 * ρ ^ 2 * R ^ 2 * (s R - s ρ) / (R ^ 2 - ρ ^ 2)
  let F := fun q : ℝ => (2 * K) * s q + (K ^ 2 / 2) / q ^ 2
  have hp (q : ℝ) (hq : q ∈ uIcc ρ R) : 0 < q := by
    rw [uIcc_of_le hlt.le] at hq
    exact hρ.trans_le hq.1
  have hF (q : ℝ) (hq : q ∈ uIcc ρ R) :
      HasDerivAt F (2 * K * ds q - K ^ 2 / q ^ 3) q := by
    convert ((hs q hq).const_mul (2 * K)).add
      ((hasDerivAt_const q (K ^ 2 / 2)).div ((hasDerivAt_id q).pow 2)
        (pow_ne_zero 2 (hp q hq).ne')) using 1 <;>
      first | rfl | (simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
        pow_one, zero_mul, zero_sub] <;> field_simp [(hp q hq).ne'] <;> ring)
  have cF : ContinuousOn (fun q => 2 * K * ds q - K ^ 2 / q ^ 3) (uIcc ρ R) :=
    (continuousOn_const.mul cs).sub (continuousOn_const.div (continuousOn_id.pow 3)
      (fun q hq => pow_ne_zero 3 (hp q hq).ne'))
  have cS : ContinuousOn (fun q => q ^ 3 * ds q ^ 2) (uIcc ρ R) :=
    (continuousOn_id.pow 3).mul (cs.pow 2)
  have hi : (∫ q in ρ..R, 2 * K * ds q - K ^ 2 / q ^ 3) ≤
      ∫ q in ρ..R, q ^ 3 * ds q ^ 2 := by
    apply intervalIntegral.integral_mono_on hlt.le cF.intervalIntegrable cS.intervalIntegrable
    intro q hq
    have hq₀ := hρ.trans_le hq.1
    apply sub_nonneg.mp
    calc
      0 ≤ q ^ 3 * (ds q - K / q ^ 3) ^ 2 := by positivity
      _ = _ := by field_simp [hq₀.ne'] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF cF.intervalIntegrable] at hi
  calc
    2 * ρ ^ 2 * R ^ 2 * (s R - s ρ) ^ 2 =
        (R ^ 2 - ρ ^ 2) * (F R - F ρ) := by
      dsimp only [F, K]
      field_simp [hρ.ne', hR.ne', hΔ.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi hΔ.le

theorem nested_rim_rate_bound {s ds : ℝ → ℝ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hlt : ρ < R)
    (hs : ∀ q ∈ uIcc 0 R, HasDerivAt s (ds q) q)
    (cs : ContinuousOn ds (uIcc 0 R)) :
    4 * (ρ / R * (s ρ - s R)) ^ 2 ≤
      (1 - (ρ / R) ^ 2) * (2 / R ^ 2 * ∫ q in 0..R, q ^ 3 * ds q ^ 2) := by
  have hR := hρ.trans hlt
  have hL : uIcc 0 ρ ⊆ uIcc 0 R := by
    rw [uIcc_of_le hρ.le, uIcc_of_le hR.le]
    exact Icc_subset_Icc le_rfl hlt.le
  have hU : uIcc ρ R ⊆ uIcc 0 R := by
    rw [uIcc_of_le hlt.le, uIcc_of_le hR.le]
    exact Icc_subset_Icc hρ.le le_rfl
  let e := fun q : ℝ => q ^ 3 * ds q ^ 2
  have ce : ContinuousOn e (uIcc 0 R) := (continuousOn_id.pow 3).mul (cs.pow 2)
  have hsum : (∫ q in 0..ρ, e q) + (∫ q in ρ..R, e q) = ∫ q in 0..R, e q :=
    intervalIntegral.integral_add_adjacent_intervals
      (ce.mono hL).intervalIntegrable (ce.mono hU).intervalIntegrable
  have h₀ : 0 ≤ ∫ q in 0..ρ, e q := by
    apply intervalIntegral.integral_nonneg hρ.le
    intro q hq
    exact mul_nonneg (pow_nonneg hq.1 3) (sq_nonneg _)
  have htot : (∫ q in ρ..R, e q) ≤ ∫ q in 0..R, e q := by linarith only [hsum, h₀]
  have hΔ : 0 ≤ R ^ 2 - ρ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hlt) (add_pos hR hρ)]
  have h := (annular_shear_cost hρ hlt (fun q hq => hs q (hU hq)) (cs.mono hU)).trans
    (mul_le_mul_of_nonneg_left htot hΔ)
  calc
    4 * (ρ / R * (s ρ - s R)) ^ 2 =
        (2 / R ^ 4) * (2 * ρ ^ 2 * R ^ 2 * (s R - s ρ) ^ 2) := by
      field_simp [hR.ne'] <;> ring
    _ ≤ (2 / R ^ 4) * ((R ^ 2 - ρ ^ 2) * ∫ q in 0..R, e q) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by dsimp only [e]; field_simp [hR.ne'] <;> ring

theorem angle_action {x w V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hx : ∀ t ∈ uIcc a b, HasDerivAt x (w t) t)
    (hr : ∀ t ∈ uIcc a b, 0 < x t ∧ x t < 1)
    (cw : ContinuousOn w (uIcc a b)) (cV : ContinuousOn V (uIcc a b))
    (hcost : ∀ t ∈ Icc a b, 4 * w t ^ 2 ≤ (1 - x t ^ 2) * V t) :
    4 * (Real.arcsin (x b) - Real.arcsin (x a)) ^ 2 ≤
      (b - a) * ∫ t in a..b, V t := by
  have hp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < 1 - x t ^ 2 := by
    obtain ⟨h₀, h₁⟩ := hr t ht
    nlinarith only [mul_pos (sub_pos.mpr h₁) (show 0 < 1 + x t by linarith)]
  let f := fun t => 1 / Real.sqrt (1 - x t ^ 2) * w t
  have cx : ContinuousOn x (uIcc a b) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun t => Real.sqrt (1 - x t ^ 2)) (uIcc a b) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (cx.pow 2))
  have cf : ContinuousOn f (uIcc a b) :=
    (continuousOn_const.div cs (fun t ht => (Real.sqrt_pos.mpr (hp t ht)).ne')).mul cw
  have hf (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun y => Real.arcsin (x y)) (f t) t := by
    obtain ⟨h₀, h₁⟩ := hr t ht
    exact (Real.hasDerivAt_arcsin (by linarith : x t ≠ -1) h₁.ne).comp t (hx t ht)
  have ha := VortexTube.projected_time_action hab cf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf cf.intervalIntegrable] at ha
  have hi : (∫ t in a..b, 4 * f t ^ 2) ≤ ∫ t in a..b, V t := by
    apply intervalIntegral.integral_mono_on hab.le
      (continuousOn_const.mul (cf.pow 2)).intervalIntegrable cV.intervalIntegrable
    intro t ht
    have ht' : t ∈ uIcc a b := by simpa only [uIcc_of_le hab.le] using ht
    calc
      4 * f t ^ 2 = (4 * w t ^ 2) / (1 - x t ^ 2) := by
        dsimp only [f]
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (hp t ht').le]
        ring
      _ ≤ V t := (div_le_iff₀ (hp t ht')).2 (by rw [mul_comm (V t)]; exact hcost t ht)
  rw [intervalIntegral.integral_const_mul] at hi
  calc
    _ ≤ 4 * ((b - a) * ∫ t in a..b, f t ^ 2) :=
      mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = (b - a) * (4 * ∫ t in a..b, f t ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hab.le)

theorem pressure_cost_of_slip {j k H V : ℝ → ℝ} {a b m θ : ℝ} (hab : a < b)
    (hm : 0 ≤ m) (cj : ContinuousOn j (uIcc a b))
    (cH : ContinuousOn H (uIcc a b)) (cV : ContinuousOn V (uIcc a b))
    (hk : ∀ t ∈ uIcc a b, HasDerivAt k (-(j t) * (H t + 2 * V t)) t)
    (hmin : ∀ t ∈ Icc a b, m ≤ j t * k t)
    (hV : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hslip : 4 * θ ^ 2 ≤ (b - a) * ∫ t in a..b, V t) :
    k b ^ 2 - k a ^ 2 + 16 * m * θ ^ 2 / (b - a) ≤
      ∫ t in a..b, -2 * j t * k t * H t := by
  have ck : ContinuousOn k (uIcc a b) :=
    fun t ht => (hk t ht).continuousAt.continuousWithinAt
  let A := fun t => -2 * j t * k t * (H t + 2 * V t)
  have cA : ContinuousOn A (uIcc a b) :=
    ((continuousOn_const.mul cj).mul ck).mul (cH.add (continuousOn_const.mul cV))
  have cL : ContinuousOn (fun t => (4 * m) * V t) (uIcc a b) :=
    continuousOn_const.mul cV
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun y => k y ^ 2) (A t) t := by
    convert (hk t ht).pow 2 using 1 <;> first | rfl | (dsimp [A]; ring)
  have pay : (∫ t in a..b, A t + (4 * m) * V t) ≤
      ∫ t in a..b, -2 * j t * k t * H t := by
    apply intervalIntegral.integral_mono_on hab.le (cA.add cL).intervalIntegrable
      (((continuousOn_const.mul cj).mul ck).mul cH).intervalIntegrable
    intro t ht
    dsimp only [A]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hmin t ht)) (hV t ht)]
  rw [intervalIntegral.integral_add cA.intervalIntegrable cL.intervalIntegrable,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd cA.intervalIntegrable] at pay
  have hterm : 16 * m * θ ^ 2 / (b - a) ≤ (4 * m) * ∫ t in a..b, V t := by
    apply (div_le_iff₀ (sub_pos.mpr hab)).2
    nlinarith only [mul_le_mul_of_nonneg_left hslip (show 0 ≤ 4 * m by positivity)]
  exact (add_le_add_left hterm _).trans pay

end EquatorialDisk



end Problem
