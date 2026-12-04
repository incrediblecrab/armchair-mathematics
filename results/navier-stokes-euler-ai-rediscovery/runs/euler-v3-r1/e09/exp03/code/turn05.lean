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

-- from e08/library/l00
namespace HalvingAction

theorem hit_cost {r u w : ℝ → ℝ} {T s g : ℝ} (n : ℕ) (hs : s ∈ Icc 0 T)
    (hr : ∀ t ∈ Icc 0 T, 0 < r t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt r (u t) t)
    (cu : ContinuousOn u (Icc 0 T)) (cw : ContinuousOn w (Icc 0 T))
    (hw : ∀ t ∈ Icc 0 T, u t ^ 2 + (g / r t) ^ 2 ≤ w t)
    (hit : (2 : ℝ) ^ n * r s ≤ r 0) :
    2 * Real.log 2 * |g| * (n : ℝ) ≤ ∫ t in 0..T, w t := by
  have hp : uIcc 0 s ⊆ Icc 0 T := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc le_rfl hs.2
  have hq : uIcc s T ⊆ Icc 0 T := by
    rw [uIcc_of_le hs.2]
    exact Icc_subset_Icc hs.1 le_rfl
  have cr : ContinuousOn r (uIcc 0 s) :=
    fun t ht => (hu t (hp ht)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun t => 2 * |g| * (-(u t / r t))) (uIcc 0 s) :=
    continuousOn_const.mul ((cu.mono hp).div cr (fun t ht => (hr t (hp ht)).ne')).neg
  have work : 2 * |g| * Real.log (r 0 / r s) ≤ ∫ t in 0..s, w t := by
    rw [← CircleCascade.compression_integral
      (fun t ht => hr t (hp ht)) (fun t ht => hu t (hp ht)) (cu.mono hp),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hs.1 hc.intervalIntegrable
      (cw.mono hp).intervalIntegrable
    intro t ht
    calc
      2 * |g| * (-(u t / r t)) ≤ u t ^ 2 + (|g| / r t) ^ 2 := by
        simp only [div_eq_mul_inv]
        nlinarith only [sq_nonneg (u t + |g| * (r t)⁻¹)]
      _ = u t ^ 2 + (g / r t) ^ 2 := by simp only [div_pow, sq_abs]
      _ ≤ w t := hw t ⟨ht.1, ht.2.trans hs.2⟩
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ n)
    ((le_div_iff₀ (hr s hs)).2 hit)
  rw [Real.log_pow] at hl
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * |g| by positivity)
  have tail : 0 ≤ ∫ t in s..T, w t := by
    apply intervalIntegral.integral_nonneg hs.2
    intro t ht
    exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hw t ⟨hs.1.trans ht.1, ht.2⟩)
  have hadd : (∫ t in 0..s, w t) + (∫ t in s..T, w t) = ∫ t in 0..T, w t :=
    intervalIntegral.integral_add_adjacent_intervals
      (cw.mono hp).intervalIntegrable (cw.mono hq).intervalIntegrable
  linarith only [hm, work, tail, hadd]

def hits {A : Type*} (r : A → ℝ → ℝ) (T : ℝ) (j : ℕ) : Set A :=
  {a | ∃ s ∈ Icc 0 T, (2 : ℝ) ^ (j+1) * r a s ≤ r a 0}

theorem hits_closed {A : Type*} [TopologicalSpace A] {T : ℝ} {r : A → ℝ → ℝ}
    (hr : Continuous (fun z : A × (Icc 0 T) => r z.1 z.2))
    (hbase : Continuous (fun a => r a 0)) (j : ℕ) : IsClosed (hits r T j) := by
  have hp : IsClosedMap (Prod.fst : A × (Icc 0 T) → A) := isClosedMap_fst_of_compactSpace
  have hc : IsClosed {z : A × (Icc 0 T) | (2 : ℝ) ^ (j+1) * r z.1 z.2 ≤ r z.1 0} :=
    isClosed_le (continuous_const.mul hr) (hbase.comp continuous_fst)
  have he : hits r T j =
      Prod.fst '' {z : A × (Icc 0 T) | (2 : ℝ) ^ (j+1) * r z.1 z.2 ≤ r z.1 0} := by
    ext a
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(a, ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨b,t⟩, h, rfl⟩
      exact ⟨t, t.property, h⟩
  rw [he]
  exact hp _ hc

theorem crossing_budget {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (H : ℕ → Set A) (q W : A → ENNReal)
    (hH : ∀ j, MeasurableSet (H j)) (hq : Measurable q)
    (hit : ∀ᵐ a ∂μ, ∀ j : ℕ, a ∈ H j → q a * (↑(j+1) : ENNReal) ≤ W a) :
    (∑' j, ∫⁻ a in H j, q a ∂μ) ≤ ∫⁻ a, W a ∂μ := by
  classical
  calc
    _ = ∑' j, ∫⁻ a, (H j).indicator q a ∂μ := by simp_rw [lintegral_indicator (hH _) q]
    _ = ∫⁻ a, ∑' j, (H j).indicator q a ∂μ :=
      (lintegral_tsum (fun j => (hq.indicator (hH j)).aemeasurable)).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hit] with a ha
      apply ENNReal.tsum_le_of_sum_range_le
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        by_cases hn : a ∈ H n
        · calc
            _ ≤ ∑ _j ∈ Finset.range (n+1), q a := by
              apply Finset.sum_le_sum
              intro j _
              by_cases hj : a ∈ H j <;> simp [hj]
            _ = q a * (↑(n+1) : ENNReal) := by simp [mul_comm]
            _ ≤ W a := ha n hn
        · simpa [Finset.sum_range_succ, hn] using ih

theorem strip_budget {A B : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [MeasurableSpace B] (μ : Measure A) [SFinite μ] (ν : Measure B)
    (X : A → ℝ → B) (k : B → ℝ → ℝ) (r u : A → ℝ → ℝ) (g : A → ℝ)
    {E T : ℝ} (hT : 0 ≤ T)
    (hg : Measurable g)
    (cr : Continuous (fun z : A × (Icc 0 T) => r z.1 z.2))
    (c₀ : Continuous (fun a => r a 0))
    (flow : ∀ t ∈ Ioc 0 T, MeasurePreserving (fun a => X a t) μ ν)
    (hk : ∀ t ∈ Ioc 0 T, Measurable (fun x => ENNReal.ofReal (k x t)))
    (hprod : AEMeasurable (fun z : A × ℝ => ENNReal.ofReal (k (X z.1 z.2) z.2))
      (μ.prod (volume.restrict (Ioc 0 T))))
    (energy : ∀ t ∈ Ioc 0 T, (∫⁻ x, ENNReal.ofReal (k x t) ∂ν) ≤ ENNReal.ofReal E)
    (paths : ∀ᵐ a ∂μ, g a ≠ 0 →
      (∀ t ∈ Icc 0 T, 0 < r a t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt (r a) (u a t) t) ∧
      ContinuousOn (u a) (Icc 0 T) ∧ ContinuousOn (fun t => k (X a t) t) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, u a t ^ 2 + (g a / r a t) ^ 2 ≤ k (X a t) t) :
    (∑' j, ∫⁻ a in hits r T j, ENNReal.ofReal (2 * Real.log 2 * |g a|) ∂μ) ≤
      ENNReal.ofReal E * ENNReal.ofReal T := by
  calc
    _ ≤ ∫⁻ a, ∫⁻ t in Ioc 0 T, ENNReal.ofReal (k (X a t) t) ∂volume ∂μ := by
      apply crossing_budget μ (hits r T) _ _ (fun j => (hits_closed cr c₀ j).measurableSet)
      · fun_prop
      filter_upwards [paths] with a ha
      intro j hj
      by_cases hz : g a = 0
      · simp [hz]
      obtain ⟨hr, hu, cu, cw, hw⟩ := ha hz
      obtain ⟨s, hs, hh⟩ := hj
      have h := hit_cost (j+1) hs hr hu cu cw hw hh
      rw [intervalIntegral.integral_of_le hT] at h
      have hi : IntervalIntegrable (fun t => k (X a t) t) volume 0 T :=
        (show ContinuousOn (fun t => k (X a t) t) (uIcc 0 T) by
          rwa [uIcc_of_le hT]).intervalIntegrable
      have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] (fun t => k (X a t) t) := by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hw t ⟨ht.1.le, ht.2⟩)
      rw [← ofReal_integral_eq_lintegral_ofReal hi.1 nn]
      have h' := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul (by positivity)] at h'
      have hcast (n : ℕ) : ENNReal.ofReal (n : ℝ) = (n : ENNReal) := by
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [Nat.cast_succ, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
            ENNReal.ofReal_one, ih]
      rw [hcast (j+1)] at h'
      exact h'
    _ = ∫⁻ t in Ioc 0 T, ∫⁻ a, ENNReal.ofReal (k (X a t) t) ∂μ :=
      lintegral_lintegral_swap (f := fun a t => ENNReal.ofReal (k (X a t) t)) hprod
    _ ≤ ∫⁻ _t in Ioc 0 T, ENNReal.ofReal E := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      rw [(flow t ht).lintegral_comp (hk t ht)]
      exact energy t ht
    _ = _ := by simp [Real.volume_Ioc]

abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def radius (x : X) : ℝ := Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)

noncomputable def radialSpeed (x w : X) : ℝ :=
  (x 0 * w 0 + x 1 * w 1) / radius x

theorem radius_pos {x w : X} (h : CircleCascade.axial x w ≠ 0) : 0 < radius x := by
  apply Real.sqrt_pos.mpr
  by_contra! hn
  have h₀ : (x 0) ^ 2 = 0 := by linarith only [hn, sq_nonneg (x 0), sq_nonneg (x 1)]
  have h₁ : (x 1) ^ 2 = 0 := by linarith only [hn, sq_nonneg (x 0), sq_nonneg (x 1)]
  have e₀ : x 0 = 0 := by simpa using h₀
  have e₁ : x 1 = 0 := by simpa using h₁
  exact h (by simp [CircleCascade.axial, e₀, e₁])

theorem radius_rate {x : ℝ → X} {w : X} {t : ℝ}
    (hx : HasDerivAt x w t) (hp : 0 < radius (x t)) :
    HasDerivAt (fun s => radius (x s)) (radialSpeed (x t) w) t := by
  have coord (i : Fin 3) : HasDerivAt (fun s => x s i) (w i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx
  have hn : (x t 0) ^ 2 + (x t 1) ^ 2 ≠ 0 := (Real.sqrt_pos.mp hp).ne'
  have hs : Real.sqrt ((x t 0) ^ 2 + (x t 1) ^ 2) ≠ 0 := hp.ne'
  convert (((coord 0).pow 2).add ((coord 1).pow 2)).sqrt hn using 1 <;>
    first | rfl | (dsimp [radialSpeed, radius]; field_simp [hs] <;> ring)

theorem cylindrical_energy (x w : X) (hp : 0 < radius x) :
    radialSpeed x w ^ 2 + (CircleCascade.axial x w / radius x) ^ 2 ≤ ‖w‖ ^ 2 := by
  have hr : radius x ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hid : radialSpeed x w ^ 2 + (CircleCascade.axial x w / radius x) ^ 2 =
      (w 0) ^ 2 + (w 1) ^ 2 := by
    dsimp only [radialSpeed, CircleCascade.axial]
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hp.ne'), hr]
    ring
  have hn : ‖w‖ ^ 2 = ∑ i : Fin 3, (w i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hid, hn, Fin.sum_univ_three]
  linarith only [sq_nonneg (w 2)]

theorem torque_free_path_kinematics
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {T : ℝ}
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (v (x t) t) t)
    (htorque : ∀ t ∈ Ioo 0 T, CircleCascade.axial (x t) (-gradient (p · t) (x t)) = 0)
    (hg : CircleCascade.axial (x 0) (u₀ (x 0)) ≠ 0) :
    let r := fun t => radius (x t)
    let u := fun t => radialSpeed (x t) (v (x t) t)
    let g := CircleCascade.axial (x 0) (u₀ (x 0))
    (∀ t ∈ Icc 0 T, 0 < r t) ∧ (∀ t ∈ Icc 0 T, HasDerivAt r (u t) t) ∧
      ContinuousOn u (Icc 0 T) ∧ ContinuousOn (fun t => ‖v (x t) t‖ ^ 2) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, u t ^ 2 + (g / r t) ^ 2 ≤ ‖v (x t) t‖ ^ 2 := by
  dsimp only
  have cx : ContinuousOn x (Icc 0 T) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have cm (s : ℝ) (h : s ∈ Icc 0 T) :
      CircleCascade.axial (x s) (v (x s) s) = CircleCascade.axial (x 0) (u₀ (x 0)) := by
    rcases h.1.eq_or_lt with he | hp
    · rw [← he, hs.init]
    · exact CircleCascade.torque_free_endpoint hs hp (cx.mono (Icc_subset_Icc le_rfl h.2))
        (fun t ht => hx t ⟨ht.1.le, ht.2.le.trans h.2⟩)
        (fun t ht => htorque t ⟨ht.1, ht.2.trans_le h.2⟩)
  have rp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < radius (x t) :=
    radius_pos (w := v (x t) t) (by rwa [cm t ht])
  let k := fun t : ℝ => (x t, t)
  have ck : ContinuousOn k (Icc 0 T) := cx.prodMk continuousOn_id
  have mk : MapsTo k (Icc 0 T) (univ ×ˢ Ici 0) := fun _ h => ⟨mem_univ _, h.1⟩
  have cv : ContinuousOn (fun s => v (x s) s) (Icc 0 T) :=
    hs.v_smooth.continuousOn.comp ck mk
  have cc {f : ℝ → X} (cf : ContinuousOn f (Icc 0 T)) (i : Fin 3) :
      ContinuousOn (fun t => f t i) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn cf
  have cr : ContinuousOn (fun t => radius (x t)) (Icc 0 T) :=
    (((cc cx 0).pow 2).add ((cc cx 1).pow 2)).sqrt
  refine ⟨rp, fun t ht => radius_rate (hx t ht) (rp t ht), ?_, cv.norm.pow 2, ?_⟩
  · exact (((cc cx 0).mul (cc cv 0)).add ((cc cx 1).mul (cc cv 1))).div cr
      (fun t ht => (rp t ht).ne')
  · intro t ht
    rw [← cm t ht]
    exact cylindrical_energy _ _ (rp t ht)

theorem euler_energy_charge
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ} (hs : EulerGlobalSol u₀ v p) :
    ∃ E : ℝ, ∀ t ≥ 0, (∫⁻ x : X, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ ENNReal.ofReal E := by
  obtain ⟨E, hE⟩ := hs.bounded_energy
  refine ⟨E, fun t ht => ?_⟩
  have hm : MemLp (fun x => ‖v x t‖) 2 := hs.square_integrable t ht
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hE t ht).le

end HalvingAction

-- from e08/library/l01
namespace AxialAnnulus

theorem signed_work_identity {H S B w q : ℝ → ℝ} {a b : ℝ}
    (dB : ∀ t ∈ uIcc a b, HasDerivAt B (H t + S t) t)
    (dw : ∀ t ∈ uIcc a b, HasDerivAt w (q t) t)
    (cH : ContinuousOn H (uIcc a b)) (cS : ContinuousOn S (uIcc a b))
    (cq : ContinuousOn q (uIcc a b)) :
    (∫ t in a..b, w t * S t) =
      w b * B b - w a * B a - (∫ t in a..b, q t * B t) -
        ∫ t in a..b, w t * H t := by
  have cB : ContinuousOn B (uIcc a b) :=
    fun t ht => (dB t ht).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (uIcc a b) :=
    fun t ht => (dw t ht).continuousAt.continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => w s * B s)
        ((q t * B t + w t * H t) + w t * S t) t := by
    convert (dw t ht).mul (dB t ht) using 1 <;> first | rfl | ring
  have i₁ : IntervalIntegrable (fun t => q t * B t) volume a b :=
    (cq.mul cB).intervalIntegrable
  have i₂ : IntervalIntegrable (fun t => w t * H t) volume a b :=
    (cw.mul cH).intervalIntegrable
  have i₃ : IntervalIntegrable (fun t => w t * S t) volume a b :=
    (cw.mul cS).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((i₁.add i₂).add i₃)
  rw [intervalIntegral.integral_add (i₁.add i₂) i₃,
      intervalIntegral.integral_add i₁ i₂] at he
  linarith only [he]

theorem affine_doubling_signed_budget {J a g H B S : ℝ → ℝ} {s t : ℝ}
    (hst : s < t) (hJ : ∀ u ∈ uIcc s t, 0 < J u)
    (dJ : ∀ u ∈ uIcc s t, HasDerivAt J (a u * J u) u)
    (da : ∀ u ∈ uIcc s t, HasDerivAt a (-(H u) - a u ^ 2) u)
    (dB : ∀ u ∈ uIcc s t, HasDerivAt B
      (H u - ((-61 / 70 : ℝ) * a u ^ 2 + (2 / 5 : ℝ) * g u ^ 2) + S u) u)
    (cS : ContinuousOn S (uIcc s t)) (cg : ContinuousOn g (uIcc s t))
    (doubling : J t = 2 * J s) :
    (B t + a t) - (B s + a s) +
        (9 / 70 : ℝ) * ((Real.log 2) ^ 2 / (t - s)) +
        (2 / 5 : ℝ) * (∫ u in s..t, g u ^ 2) ≤ ∫ u in s..t, S u := by
  have ca : ContinuousOn a (uIcc s t) :=
    fun u hu => (da u hu).continuousAt.continuousWithinAt
  have dsum (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivAt (fun x => B x + a x)
        ((S u - (9 / 70 : ℝ) * a u ^ 2) - (2 / 5 : ℝ) * g u ^ 2) u := by
    convert (dB u hu).add (da u hu) using 1 <;> first | rfl | ring
  have ia : IntervalIntegrable (fun u => (9 / 70 : ℝ) * a u ^ 2) volume s t :=
    (continuousOn_const.mul (ca.pow 2)).intervalIntegrable
  have ig : IntervalIntegrable (fun u => (2 / 5 : ℝ) * g u ^ 2) volume s t :=
    (continuousOn_const.mul (cg.pow 2)).intervalIntegrable
  have iS : IntervalIntegrable S volume s t := cS.intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt dsum ((iS.sub ia).sub ig)
  rw [intervalIntegral.integral_sub (iS.sub ia) ig,
      intervalIntegral.integral_sub iS ia] at he
  simp only [intervalIntegral.integral_const_mul] at he
  have dlog (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivAt (fun x => Real.log (J x)) (a u) u := by
    convert (dJ u hu).log (hJ u hu).ne' using 1 <;> field_simp [(hJ u hu).ne']
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt dlog ca.intervalIntegrable
  change (∫ u in s..t, a u) = Real.log (J t) - Real.log (J s) at hl
  rw [doubling, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (hJ s left_mem_uIcc).ne'] at hl
  have hint : (∫ u in s..t, a u) = Real.log 2 := by linarith only [hl]
  have hc := VortexTube.projected_time_action hst ca
  rw [hint] at hc
  have hcs : (Real.log 2) ^ 2 / (t - s) ≤ ∫ u in s..t, a u ^ 2 :=
    (div_le_iff₀ (sub_pos.mpr hst)).mpr (by simpa only [mul_comm] using hc)
  linarith only [he, hcs]

end AxialAnnulus

-- from e08/library/l02
namespace MaterialTurn

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem no_cap_over_turn
    {w ξ wq ξq : ℝ → X} {S : ℝ} (R : X ≃ₗᵢ[ℝ] X)
    (hw : ∀ q ∈ uIcc 0 S, HasDerivAt w (wq q) q)
    (hξ : ∀ q ∈ uIcc 0 S, HasDerivAt ξ (ξq q) q)
    (cw : ContinuousOn wq (uIcc 0 S))
    (cξ : ContinuousOn ξq (uIcc 0 S))
    (wS : w S = R (w 0)) (ξS : ξ S = R (ξ 0)) :
    (∫ q in 0..S, Inner.inner ℝ (wq q) (ξ q)) =
      -(∫ q in 0..S, Inner.inner ℝ (w q) (ξq q)) := by
  rw [VortexTube.line_integration_by_parts hw hξ cw cξ, wS, ξS,
    R.inner_map_map, sub_self, zero_sub]

open VortexTube

theorem transport_turn
    (F : X → X) (ω₀ ω₁ : X → X) (x : ℝ → X) (S : ℝ)
    (R : ℝ → X ≃ₗᵢ[ℝ] X)
    (hinj : Function.Injective F)
    (heqv : ∀ θ y, F (R θ y) = R θ (F y))
    (hF : ∀ q ∈ uIcc 0 S, DifferentiableAt ℝ F (x q))
    (hpush : ∀ q ∈ uIcc 0 S, fderiv ℝ F (x q) (ω₀ (x q)) = ω₁ (F (x q)))
    (hx : ∀ q ∈ uIcc 0 S, HasDerivAt x (ω₀ (x q)) q) :
    (∀ q ∈ uIcc 0 S, HasDerivAt (F ∘ x) (ω₁ (F (x q))) q) ∧
    (∀ q θ, F (x q) = R θ (F (x 0)) ↔ x q = R θ (x 0)) := by
  constructor
  · intro q hq
    rw [← hpush q hq]
    exact (hF q hq).hasFDerivAt.comp_hasDerivAt q (hx q hq)
  · intro q θ
    rw [← heqv θ (x 0)]
    exact hinj.eq_iff

theorem turn_length_balance
    {S a b : ℝ} (hS : 0 ≤ S) (hab : a ≤ b)
    (Y w wq ξ ξq : ℝ → ℝ → X) (R : X ≃ₗᵢ[ℝ] X)
    (hY : ∀ q ∈ uIcc 0 S, ∀ t ∈ uIcc a b, HasDerivAt (Y q) (wq q t) t)
    (hn : ∀ q ∈ uIcc 0 S, ∀ t ∈ uIcc a b, 0 < ‖Y q t‖)
    (hdir : ∀ q ∈ uIcc 0 S, ∀ t ∈ uIcc a b, ξ q t = (‖Y q t‖)⁻¹ • Y q t)
    (hw : ∀ t ∈ uIcc a b, ∀ q ∈ uIcc 0 S,
      HasDerivAt (fun s => w s t) (wq q t) q)
    (hξ : ∀ t ∈ uIcc a b, ∀ q ∈ uIcc 0 S,
      HasDerivAt (fun s => ξ s t) (ξq q t) q)
    (cw : ∀ t ∈ uIcc a b, ContinuousOn (fun q => wq q t) (uIcc 0 S))
    (cξ : ∀ t ∈ uIcc a b, ContinuousOn (fun q => ξq q t) (uIcc 0 S))
    (wend : ∀ t ∈ uIcc a b, w S t = R (w 0 t))
    (ξend : ∀ t ∈ uIcc a b, ξ S t = R (ξ 0 t))
    (ha : IntegrableOn (fun q => ‖Y q a‖) (Ioc 0 S))
    (hb : IntegrableOn (fun q => ‖Y q b‖) (Ioc 0 S))
    (it : ∀ q ∈ uIcc 0 S, IntervalIntegrable
      (fun t => Inner.inner ℝ (wq q t) (ξ q t)) volume a b)
    (ip : Integrable (Function.uncurry (fun q t => Inner.inner ℝ (wq q t) (ξ q t)))
      ((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc a b)))) :
    (∫ q in 0..S, ‖Y q b‖) - (∫ q in 0..S, ‖Y q a‖) =
      -(∫ t in a..b, ∫ q in 0..S, Inner.inner ℝ (w q t) (ξq q t)) := by
  let G := fun q t => Inner.inner ℝ (wq q t) (ξ q t)
  have time_step (q : ℝ) (hq : q ∈ uIcc 0 S) :
      (∫ t in a..b, G q t) = ‖Y q b‖ - ‖Y q a‖ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ‖Y q t‖) _ (it q hq)
    intro t ht
    change HasDerivAt (fun s => ‖Y q s‖) (Inner.inner ℝ (wq q t) (ξ q t)) t
    rw [hdir q hq t ht]
    convert tangent_norm_rate (hY q hq t ht) (hn q hq t ht) using 1
    rw [real_inner_smul_right, real_inner_comm (wq q t) (Y q t), div_eq_mul_inv, mul_comm]
  have turn_step (t : ℝ) (ht : t ∈ uIcc a b) :
      (∫ q in 0..S, G q t) = -(∫ q in 0..S, Inner.inner ℝ (w q t) (ξq q t)) := by
    have he := line_integration_by_parts (hw t ht) (hξ t ht) (cw t ht) (cξ t ht)
    rw [wend t ht, ξend t ht, R.inner_map_map, sub_self, zero_sub] at he
    exact he
  simp only [intervalIntegral.integral_of_le hS, intervalIntegral.integral_of_le hab]
  rw [← integral_sub hb ha]
  calc
    _ = ∫ q in Ioc 0 S, ∫ t in Ioc a b, G q t := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro q hq
      have hq' : q ∈ uIcc 0 S := by
        rw [uIcc_of_le hS]
        exact ⟨hq.1.le, hq.2⟩
      simpa only [intervalIntegral.integral_of_le hab] using (time_step q hq').symm
    _ = ∫ t in Ioc a b, ∫ q in Ioc 0 S, G q t := integral_integral_swap ip
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ht' : t ∈ uIcc a b := by
        rw [uIcc_of_le hab]
        exact ⟨ht.1.le, ht.2⟩
      simpa only [intervalIntegral.integral_of_le hS] using turn_step t ht'

theorem enclosed_content_rate_zero
    {r rq zq ur uz uzq ψ : ℝ → ℝ} {S : ℝ}
    (hr : ∀ q ∈ uIcc 0 S, HasDerivAt r (rq q) q)
    (hu : ∀ q ∈ uIcc 0 S, HasDerivAt uz (uzq q) q)
    (hψ : ∀ q ∈ uIcc 0 S,
      HasDerivAt ψ (r q * (uz q * rq q - ur q * zq q)) q)
    (hi : IntervalIntegrable (fun q => 2 * r q * ur q * zq q + r q ^ 2 * uzq q)
      volume 0 S)
    (rend : r S = r 0) (uend : uz S = uz 0) (ψend : ψ S = ψ 0) :
    (∫ q in 0..S, 2 * r q * ur q * zq q + r q ^ 2 * uzq q) = 0 := by
  let F := fun q => r q ^ 2 * uz q - 2 * ψ q
  have hd (q : ℝ) (hq : q ∈ uIcc 0 S) :
      HasDerivAt F (2 * r q * ur q * zq q + r q ^ 2 * uzq q) q := by
    convert (((hr q hq).pow 2).mul (hu q hq)).sub ((hψ q hq).const_mul 2) using 1 <;>
      first | rfl | (norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) hd hi]
  simp only [F, rend, uend, ψend, sub_self]

end MaterialTurn

-- from e08/library/l03
namespace SwirlWinding

theorem endpoint_winding_cost {F dF : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (horder : F b ≤ F a)
    (hF : ∀ q ∈ uIcc a b, HasDerivAt F (dF q) q)
    (hd : ContinuousOn dF (uIcc a b))
    (hpos : ∀ q ∈ Icc a b, 0 ≤ F q)
    (hK : ∀ q ∈ Icc a b, |dF q| ≤ K) :
    (F a - F b) ^ 2 ≤ 2 * K * ∫ q in a..b, F q := by
  have cF : ContinuousOn F (uIcc a b) :=
    fun q hq => (hF q hq).continuousAt.continuousWithinAt
  have hD (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => -(F s ^ 2)) (2 * F q * (-dF q)) q := by
    convert ((hF q hq).pow 2).neg using 1 <;> simp <;> ring
  have cg : ContinuousOn (fun q => 2 * F q * (-dF q)) (uIcc a b) :=
    (continuousOn_const.mul cF).mul hd.neg
  have cu : ContinuousOn (fun q => (2 * K) * F q) (uIcc a b) :=
    continuousOn_const.mul cF
  have hi : (∫ q in a..b, 2 * F q * (-dF q)) ≤ ∫ q in a..b, (2 * K) * F q :=
    intervalIntegral.integral_mono_on hab cg.intervalIntegrable cu.intervalIntegrable
      (fun q hq => calc
        2 * F q * (-dF q) ≤ (2 * F q) * K :=
          mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hK q hq))
            (mul_nonneg (by norm_num) (hpos q hq))
        _ = (2 * K) * F q := by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD cg.intervalIntegrable,
    intervalIntegral.integral_const_mul] at hi
  have hp := mul_nonneg (hpos b ⟨hab, le_rfl⟩) (sub_nonneg.mpr horder)
  nlinarith only [hi, hp]

theorem band_winding_cost {G : Set ℝ} {D A : ℝ → ℝ} {K E t : ℝ}
    (hG : MeasurableSet G) (hg : ∀ g ∈ G, 0 ≤ g) (hK : 0 ≤ K)
    (hD : IntegrableOn (fun g => g * D g ^ 2) G)
    (hA : IntegrableOn (fun g => g * A g) G)
    (hleg : ∀ g ∈ G, D g ^ 2 ≤ 2 * K * A g)
    (henergy : 2 * Real.pi * (∫ g in G, g * A g) ≤ E * t) :
    Real.pi * (∫ g in G, g * D g ^ 2) ≤ K * (E * t) := by
  have hAi : Integrable (fun g => g * A g) (volume.restrict G) := hA
  have hi : (∫ g in G, g * D g ^ 2) ≤ ∫ g in G, (2 * K) * (g * A g) := by
    apply integral_mono_ae hD (hAi.const_mul _)
    filter_upwards [ae_restrict_mem hG] with g hmem
    calc
      g * D g ^ 2 ≤ g * (2 * K * A g) :=
        mul_le_mul_of_nonneg_left (hleg g hmem) (hg g hmem)
      _ = (2 * K) * (g * A g) := by ring
  rw [integral_const_mul] at hi
  calc
    _ ≤ Real.pi * ((2 * K) * ∫ g in G, g * A g) :=
      mul_le_mul_of_nonneg_left hi Real.pi_pos.le
    _ = K * (2 * Real.pi * ∫ g in G, g * A g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy hK

theorem generated_strain_pairing {F W dW η₀ η₁ : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ q ∈ uIcc a b, HasDerivAt F (η₁ q - η₀ q) q)
    (hW : ∀ q ∈ uIcc a b, HasDerivAt W (dW q) q)
    (cη : ContinuousOn (fun q => η₁ q - η₀ q) (uIcc a b))
    (cdW : ContinuousOn dW (uIcc a b)) (ha : W a = 0) (hb : W b = 0) :
    (∫ q in a..b, W q * (η₁ q - η₀ q)) = -(∫ q in a..b, F q * dW q) := by
  have cF : ContinuousOn F (uIcc a b) :=
    fun q hq => (hF q hq).continuousAt.continuousWithinAt
  have cW : ContinuousOn W (uIcc a b) :=
    fun q hq => (hW q hq).continuousAt.continuousWithinAt
  have c₁ : ContinuousOn (fun q => W q * (η₁ q - η₀ q)) (uIcc a b) := cW.mul cη
  have c₂ : ContinuousOn (fun q => F q * dW q) (uIcc a b) := cF.mul cdW
  have hprod (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => F s * W s)
        (W q * (η₁ q - η₀ q) + F q * dW q) q := by
    convert (hF q hq).mul (hW q hq) using 1 <;> first | rfl | ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
    (c₁.add c₂).intervalIntegrable
  rw [intervalIntegral.integral_add c₁.intervalIntegrable c₂.intervalIntegrable,
    ha, hb, mul_zero, mul_zero, sub_zero] at he
  linarith only [he]

end SwirlWinding

-- from e08/library/l04
namespace ShrinkingSwirl

theorem local_current
    {B C W G : ℝ → ℝ → ℝ → ℝ} {f F : ℝ → ℝ}
    {r z s br cz wr wz ws gr gz gs df : ℝ}
    (hB : HasDerivAt (fun x => B x z s) br r)
    (hC : HasDerivAt (fun x => C r x s) cz z)
    (hwR : HasDerivAt (fun x => W x z s) wr r)
    (hwZ : HasDerivAt (fun x => W r x s) wz z)
    (hwS : HasDerivAt (W r z) ws s)
    (hgR : HasDerivAt (fun x => G x z s) gr r)
    (hgZ : HasDerivAt (fun x => G r x s) gz z)
    (hgS : HasDerivAt (G r z) gs s)
    (hf : HasDerivAt f df (G r z s))
    (hF : HasDerivAt F (2 * G r z s * f (G r z s)) (G r z s))
    (hdiv : br + cz = 3 / 2 - B r z s / r)
    (hG : gs + B r z s * gr + C r z s * gz = 0)
    (hW : ws + B r z s * wr + C r z s * wz =
      (B r z s / r - 3 / 2) * W r z s + 2 * G r z s * gz / r ^ 3) :
    let m := fun R Z t => W R Z t * f (G R Z t)
    deriv (m r z) s +
      deriv (fun R => B R z s * m R z s) r +
      deriv (fun Z => C r Z s * m r Z s - F (G r Z s) / r ^ 3) z = 0 := by
  dsimp only
  have ht := (hwS.mul (hf.comp s hgS)).deriv
  have hr := (hB.mul (hwR.mul (hf.comp r hgR))).deriv
  have hz := ((hC.mul (hwZ.mul (hf.comp z hgZ))).sub
    ((hF.comp z hgZ).div_const (r ^ 3))).deriv
  change deriv (fun t => W r z t * f (G r z t)) s = _ at ht
  change deriv (fun R => B R z s * (W R z s * f (G R z s))) r = _ at hr
  change deriv (fun Z => C r Z s * (W r Z s * f (G r Z s)) -
    F (G r Z s) / r ^ 3) z = _ at hz
  rw [ht, hr, hz]
  dsimp only [Pi.mul_apply, Function.comp_apply]
  linear_combination
    f (G r z s) * hW + W r z s * df * hG + W r z s * f (G r z s) * hdiv

theorem cap_contrast {η dη U : ℝ → ℝ} {H A : ℝ}
    (hη : ∀ z ∈ uIcc 0 H, HasDerivAt η (dη z) z)
    (iη : IntervalIntegrable dη volume 0 H)
    (iU : IntervalIntegrable (fun z => (-dη z) * U z) volume 0 H)
    (h0 : η 0 = 1) (hH : η H = 0) :
    A - (∫ z in 0..H, (-dη z) * U z) =
      ∫ z in 0..H, (-dη z) * (A - U z) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hη iη
  rw [hH, h0, zero_sub] at he
  calc
    _ = (∫ z in 0..H, (-dη z) * A) - ∫ z in 0..H, (-dη z) * U z := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, he]
      ring
    _ = ∫ z in 0..H, ((-dη z) * A - (-dη z) * U z) :=
      (intervalIntegral.integral_sub (iη.neg.mul_const A) iU).symm
    _ = _ := intervalIntegral.integral_congr (fun z _ => (mul_sub _ _ _).symm)

theorem annular_flux {φ : ℝ → ℝ} {c d A : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hi : IntervalIntegrable φ volume c d)
    (hl : ∀ R ∈ Icc c d, A / R ^ 3 ≤ φ R) :
    A / 2 * (1 / c ^ 2 - 1 / d ^ 2) ≤ ∫ R in c..d, φ R := by
  let K := fun R : ℝ => (-(A / 2)) / R ^ 2
  have pos (R : ℝ) (hR : R ∈ uIcc c d) : 0 < R := by
    rw [uIcc_of_le hcd] at hR
    exact hc.trans_le hR.1
  have hd (R : ℝ) (hR : R ∈ uIcc c d) : HasDerivAt K (A / R ^ 3) R := by
    convert (hasDerivAt_const R (-(A / 2))).div ((hasDerivAt_id R).pow 2)
      (pow_ne_zero 2 (pos R hR).ne') using 1 <;>
      first | rfl | (dsimp; field_simp [(pos R hR).ne'] <;> ring)
  have cc : ContinuousOn (fun R : ℝ => A / R ^ 3) (uIcc c d) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      (fun R hR => pow_ne_zero 3 (pos R hR).ne')
  calc
    _ = K d - K c := by dsimp [K]; ring
    _ = ∫ R in c..d, A / R ^ 3 :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd cc.intervalIntegrable).symm
    _ ≤ _ := intervalIntegral.integral_mono_on hcd cc.intervalIntegrable hi hl

private theorem restrict_nonnegative_cost {w : ℝ → ℝ} {a c d b : ℝ}
    (cw : Continuous w) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hw : ∀ x ∈ Icc a b, 0 ≤ w x) :
    (∫ x in c..d, w x) ≤ ∫ x in a..b, w x := by
  have h₁ : (∫ x in a..c, w x) + (∫ x in c..d, w x) = ∫ x in a..d, w x :=
    intervalIntegral.integral_add_adjacent_intervals (cw.intervalIntegrable a c)
      (cw.intervalIntegrable c d)
  have h₂ : (∫ x in a..d, w x) + (∫ x in d..b, w x) = ∫ x in a..b, w x :=
    intervalIntegral.integral_add_adjacent_intervals (cw.intervalIntegrable a d)
      (cw.intervalIntegrable d b)
  have hl : 0 ≤ ∫ x in a..c, w x :=
    intervalIntegral.integral_nonneg hac (fun x hx => hw x ⟨hx.1,hx.2.trans (hcd.trans hdb)⟩)
  have hr : 0 ≤ ∫ x in d..b, w x :=
    intervalIntegral.integral_nonneg hdb (fun x hx => hw x ⟨(hac.trans hcd).trans hx.1,hx.2⟩)
  linarith only [h₁, h₂, hl, hr]

theorem recurrent_plateau_cost {M J : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    {a u v b L c d A : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hdL : d ≤ L)
    (cq : Continuous (Function.uncurry q)) (iJ : IntervalIntegrable J volume a b)
    (hm : ∀ s ∈ uIcc a b, HasDerivAt M (J s - ∫ R in 0..L, q s R) s)
    (ret : M b = M a)
    (hn : ∀ s ∈ Icc a b, ∀ R ∈ Icc 0 L, 0 ≤ q s R)
    (plateau : ∀ s ∈ Icc u v, ∀ R ∈ Icc c d, A / R ^ 3 ≤ q s R) :
    (v - u) * (A / 2 * (1 / c ^ 2 - 1 / d ^ 2)) ≤ ∫ s in a..b, J s := by
  let Q := fun s => ∫ R in 0..L, q s R
  have cs (s : ℝ) : Continuous (q s) := cq.comp (continuous_const.prodMk continuous_id)
  have cQ : Continuous Q :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := 0) (s := fun _ : ℝ => L) cq continuous_const
  have hQ (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ Q s :=
    intervalIntegral.integral_nonneg (hc.le.trans (hcd.trans hdL)) (hn s hs)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hm (iJ.sub (cQ.intervalIntegrable a b))
  change (∫ s in a..b, J s - Q s) = M b - M a at he
  rw [intervalIntegral.integral_sub iJ (cQ.intervalIntegrable a b), ret, sub_self] at he
  have hlow : (∫ _s in u..v, A / 2 * (1 / c ^ 2 - 1 / d ^ 2)) ≤ ∫ s in u..v, Q s := by
    apply intervalIntegral.integral_mono_on huv intervalIntegrable_const (cQ.intervalIntegrable u v)
    intro s hs
    have hs' : s ∈ Icc a b := ⟨hau.trans hs.1, hs.2.trans hvb⟩
    exact (annular_flux hc hcd ((cs s).intervalIntegrable c d) (plateau s hs)).trans
      (restrict_nonnegative_cost (cs s) hc.le hcd hdL (hn s hs'))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  exact hlow.trans ((restrict_nonnegative_cost cQ hau huv hvb hQ).trans (by linarith only [he]))

end ShrinkingSwirl

open MeasureTheory Set
open scoped ContDiff

namespace EnergyFlux

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem compact_of_zero {A B C : Type*} [TopologicalSpace A] [Zero B] [Zero C]
    {f : A → B} {g : A → C} (hf : HasCompactSupport f)
    (hg : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g := by
  apply (show IsCompact (tsupport f) from hf).of_isClosed_subset (isClosed_tsupport g)
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  apply subset_closure
  exact fun hz => hx (hg x hz)

theorem space_time_step {F G : X → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {K : Set X} (hK : IsCompact K)
    (cF : ContinuousOn (Function.uncurry F) (K ×ˢ Icc a b))
    (cG : ContinuousOn (Function.uncurry G) (K ×ˢ Icc a b))
    (zF : ∀ x ∉ K, ∀ t ∈ Icc a b, F x t = 0)
    (zG : ∀ x ∉ K, ∀ t ∈ Icc a b, G x t = 0)
    (dF : ∀ x ∈ K, ∀ t ∈ Ioo a b, HasDerivAt (F x) (G x t) t) :
    (∫ x, F x b) - (∫ x, F x a) = ∫ t in a..b, ∫ x, G x t := by
  have cspace (t : ℝ) (ht : t ∈ Icc a b) : ContinuousOn (fun x => F x t) K :=
    cF.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx, ht⟩)
  have ctime {H : X → ℝ → ℝ} (h : ContinuousOn (Function.uncurry H) (K ×ˢ Icc a b))
      (x : X) (hx : x ∈ K) : ContinuousOn (H x) (Icc a b) :=
    h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx, ht⟩)
  have ip : Integrable (Function.uncurry G) ((volume.restrict K).prod
      (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact (μ := volume.prod volume)
      (hK.prod isCompact_Icc) cG).mono_set (fun z hz => ⟨hz.1, ⟨hz.2.1.le, hz.2.2⟩⟩)
  have ep (t : ℝ) (ht : t ∈ Icc a b) : (∫ x in K, F x t) = ∫ x, F x t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => zF x hx t ht)
  rw [← ep b ⟨hab, le_rfl⟩, ← ep a ⟨le_rfl, hab⟩,
    ← integral_sub ((cspace b ⟨hab, le_rfl⟩).integrableOn_compact hK)
      ((cspace a ⟨le_rfl, hab⟩).integrableOn_compact hK),
    intervalIntegral.integral_of_le hab]
  calc
    _ = ∫ x in K, ∫ t in Ioc a b, G x t := by
      apply setIntegral_congr_fun hK.measurableSet
      intro x hx
      change F x b - F x a = ∫ t in Ioc a b, G x t
      rw [← intervalIntegral.integral_of_le hab]
      apply Eq.symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (ctime cF x hx) (dF x hx)
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact ctime cG x hx
    _ = ∫ t in Ioc a b, ∫ x in K, G x t := integral_integral_swap ip
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => zG x hx t ⟨ht.1.le, ht.2⟩)

theorem integral_directional_zero {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (e : X) : (∫ x, fderiv ℝ f x e) = 0 := by
  let I := Icc (0 : ℝ) 1
  let B := tsupport f ∪ tsupport (fderiv ℝ f)
  let K := (fun z : X × ℝ => z.1 - z.2 • e) '' (B ×ˢ I)
  have hB : IsCompact B := hc.union (hc.fderiv ℝ)
  have hK : IsCompact K := (hB.prod isCompact_Icc).image (by fun_prop)
  have cover (x : X) (t : ℝ) (ht : t ∈ I) (hx : x + t • e ∈ B) : x ∈ K :=
    ⟨(x + t • e, t), ⟨hx, ht⟩, add_sub_cancel_right _ _⟩
  let F := fun (x : X) (t : ℝ) => f (x + t • e)
  let G := fun (x : X) (t : ℝ) => fderiv ℝ f (x + t • e) e
  have cf := hf.continuous
  have cd := hf.continuous_fderiv (by simp)
  have cF : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have cG : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have zF (x : X) (hx : x ∉ K) (t : ℝ) (ht : t ∈ I) : F x t = 0 := by
    by_contra hn
    exact hx (cover x t ht (Or.inl (subset_closure hn)))
  have zG (x : X) (hx : x ∉ K) (t : ℝ) (ht : t ∈ I) : G x t = 0 := by
    have hz : fderiv ℝ f (x + t • e) = 0 := by
      by_contra hn
      exact hx (cover x t ht (Or.inr (subset_closure hn)))
    simp [G, hz]
  have dF (x : X) (t : ℝ) : HasDerivAt (F x) (G x t) t := by
    apply ((hf.differentiable (by simp) (x + t • e)).hasFDerivAt).comp_hasDerivAt
    simpa using (((hasDerivAt_id t).smul_const e).const_add x)
  have he := space_time_step (F := F) (G := G) zero_le_one hK
    cF.continuousOn cG.continuousOn zF zG (fun x _ t _ => dF x t)
  have hshift (t : ℝ) : (∫ x, G x t) = ∫ x, fderiv ℝ f x e :=
    integral_add_right_eq_self (fun x => fderiv ℝ f x e) (t • e)
  have hbase (t : ℝ) : (∫ x, F x t) = ∫ x, f x := integral_add_right_eq_self f (t • e)
  simpa only [hbase, sub_self, hshift, intervalIntegral.integral_const, sub_zero, one_smul]
    using he.symm

theorem div_diag (u : X → X) (x : X) :
    divR u x = ∑ i : Fin 3, (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 3) ℝ i)) i := by
  change LinearMap.trace ℝ X ((fderiv ℝ u x) : X →ₗ[ℝ] X) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

theorem integral_div_zero {u : X → X} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (∫ x, divR u x) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let f := fun (i : Fin 3) (x : X) => u x i
  have cf (i) : ContDiff ℝ ∞ (f i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have kf (i) : HasCompactSupport (f i) :=
    compact_of_zero hc (fun x hx => by simp [f, hx])
  have hd (i) (x : X) : fderiv ℝ (f i) x (e i) = (fderiv ℝ u x (e i)) i :=
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      ((hu.differentiable (by simp) x).hasFDerivAt)).fderiv) (e i)
  have hi (i) : Integrable (fun x => fderiv ℝ (f i) x (e i)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((cf i).continuous_fderiv (by simp)).clm_apply continuous_const
    · apply compact_of_zero ((kf i).fderiv ℝ)
      intro x hx
      simp [hx]
  calc
    _ = ∫ x, ∑ i, fderiv ℝ (f i) x (e i) := by simp_rw [div_diag, hd]; rfl
    _ = ∑ i, ∫ x, fderiv ℝ (f i) x (e i) := by
      apply integral_finsetSum
      exact fun i _ => hi i
    _ = 0 := by simp [integral_directional_zero (cf _) (kf _)]

theorem div_smul_at {b : X → ℝ} {u : X → X} {x : X}
    (hb : DifferentiableAt ℝ b x) (hu : DifferentiableAt ℝ u x) :
    divR (fun y => b y • u y) x = fderiv ℝ b x (u x) + b x * divR u x := by
  change LinearMap.trace ℝ X (fderiv ℝ (b • u) x : X →ₗ[ℝ] X) = _
  rw [(hb.hasFDerivAt.smul hu.hasFDerivAt).fderiv]
  change LinearMap.trace ℝ X (b x • (fderiv ℝ u x : X →ₗ[ℝ] X) +
    (fderiv ℝ b x : X →ₗ[ℝ] ℝ).smulRight (u x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  exact add_comm _ _

theorem div_add_at {f g : X → X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    divR (f + g) x = divR f x + divR g x := by
  unfold divR
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  exact map_add (LinearMap.trace ℝ X) _ _

theorem slice_pair {u φ a : X → X} {q : X → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q) (ca : Continuous a)
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (du : ∀ x, divR u x = 0) (dφ : ∀ x, divR φ x = 0)
    (eqn : ∀ x, a x + fderiv ℝ u x (u x) = -gradient q x) :
    (∫ x, Inner.inner ℝ (a x) (φ x)) =
      ∫ x, Inner.inner ℝ (u x) (fderiv ℝ φ x (u x)) := by
  let b := fun x => Inner.inner ℝ (u x) (φ x)
  let B := fun x => b x • u x
  let C := fun x => q x • φ x
  have cb : ContDiff ℝ ∞ b := hu.inner ℝ hφ
  have cB : ContDiff ℝ ∞ B := cb.smul hu
  have cC : ContDiff ℝ ∞ C := hq.smul hφ
  have k : HasCompactSupport (B + C) :=
    compact_of_zero kφ (fun x hx => by simp [B, C, b, hx])
  let A := fun x => Inner.inner ℝ (a x) (φ x)
  let S := fun x => Inner.inner ℝ (u x) (fderiv ℝ φ x (u x))
  have kA : HasCompactSupport A := compact_of_zero (g := A) kφ (fun x hx => by
    change Inner.inner ℝ (a x) (φ x) = 0
    rw [hx, inner_zero_right])
  have kS : HasCompactSupport S := compact_of_zero (g := S) (kφ.fderiv ℝ) (fun x hx => by
    change Inner.inner ℝ (u x) (fderiv ℝ φ x (u x)) = 0
    simp [hx])
  have iA : Integrable A := (ca.inner hφ.continuous).integrable_of_hasCompactSupport kA
  have iS : Integrable S :=
    (hu.continuous.inner ((hφ.continuous_fderiv (by simp)).clm_apply hu.continuous)
      ).integrable_of_hasCompactSupport kS
  have pt (x : X) : S x - A x = divR (B + C) x := by
    rw [div_add_at (cB.differentiable (by simp) x) (cC.differentiable (by simp) x)]
    dsimp only [B, C]
    rw [div_smul_at (cb.differentiable (by simp) x) (hu.differentiable (by simp) x),
      div_smul_at (hq.differentiable (by simp) x) (hφ.differentiable (by simp) x),
      du x, dφ x]
    dsimp only [b, S, A]
    rw [fderiv_inner_apply ℝ (hu.differentiable (by simp) x)
      (hφ.differentiable (by simp) x), ← inner_gradient_left (f := q)]
    have he := congrArg (fun z => Inner.inner ℝ z (φ x)) (eqn x)
    simp only [inner_add_left, inner_neg_left] at he
    linarith
  have hz : (∫ x, S x - A x) = 0 := by
    simp_rw [pt]
    exact integral_div_zero (cB.add cC) k
  rw [integral_sub iS iA] at hz
  exact (sub_eq_zero.mp hz).symm

theorem slice_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × ℝ → F} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => f (x,t)) :=
  contDiffOn_univ.mp (hf.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ _ => ⟨mem_univ _, ht⟩))

theorem time_field {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) :
    ∃ A : X × ℝ → X, ContinuousOn A (univ ×ˢ Ici 0) ∧
      (∀ x t, 0 < t → HasDerivAt (v x) (A (x,t)) t) ∧
      ∀ t, 0 < t → ∀ x, A (x,t) + fderiv ℝ (v · t) x (v x t) = -gradient (p · t) x := by
  let V : X × ℝ → X := ↿v
  let H : Set (X × ℝ) := univ ×ˢ Ici 0
  let D := fderivWithin ℝ V H
  let A := fun z : X × ℝ => D z (0,1)
  have hd : ContinuousOn D H := hs.v_smooth.continuousOn_fderivWithin
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)) (by simp)
  have cA : ContinuousOn A H := hd.clm_apply continuousOn_const
  have dt (x : X) (t : ℝ) (ht : 0 < t) : HasDerivAt (v x) (A (x,t)) t := by
    have hn : H ∈ nhds (x,t) := prod_mem_nhds (by simp) (Ici_mem_nhds ht)
    have df : DifferentiableAt ℝ V (x,t) :=
      (hs.v_smooth.differentiableOn (by simp) _ (mem_of_mem_nhds hn)).differentiableAt hn
    change HasDerivAt (v x) (fderivWithin ℝ V H (x,t) (0,1)) t
    rw [fderivWithin_of_mem_nhds hn]
    exact df.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  refine ⟨A, cA, dt, ?_⟩
  intro t ht x
  have eqn := hs.equation x t ht.le
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht), (dt x t ht).deriv] at eqn

theorem compact_test_identity {u₀ φ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (dφ : ∀ x, divR φ x = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x, Inner.inner ℝ (v x b) (φ x)) - (∫ x, Inner.inner ℝ (v x a) (φ x)) =
      ∫ t in a..b, ∫ x, Inner.inner ℝ (v x t) (fderiv ℝ φ x (v x t)) := by
  obtain ⟨A, cA, dt, eqn⟩ := time_field hs
  let H : Set (X × ℝ) := univ ×ˢ Ici 0
  let F := fun (x : X) t => Inner.inner ℝ (v x t) (φ x)
  let G := fun (x : X) t => Inner.inner ℝ (A (x,t)) (φ x)
  have cφ : ContinuousOn (fun z : X × ℝ => φ z.1) H :=
    (hφ.continuous.comp continuous_fst).continuousOn
  have cF : ContinuousOn (Function.uncurry F) H := hs.v_smooth.continuousOn.inner cφ
  have cG : ContinuousOn (Function.uncurry G) H := cA.inner cφ
  have sub : tsupport φ ×ˢ Icc a b ⊆ H := fun z hz => ⟨mem_univ _, ha.trans hz.2.1⟩
  have vanish (x : X) (hx : x ∉ tsupport φ) : φ x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  have he := space_time_step (F := F) (G := G) hab kφ (cF.mono sub) (cG.mono sub)
    (fun x hx _ _ => by simp [F, vanish x hx])
    (fun x hx _ _ => by simp [G, vanish x hx])
    (fun x _ t ht => by
      simpa only [F, G, inner_zero_right, zero_add, add_zero] using
        HasDerivAt.inner ℝ (dt x t (ha.trans_lt ht.1)) (hasDerivAt_const t (φ x)))
  refine he.trans ?_
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' := ha.trans_lt ht.1
  have cs : Continuous (fun x : X => A (x,t)) :=
    continuousOn_univ.mp (cA.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ _ => ⟨mem_univ _, ht'.le⟩))
  exact slice_pair (slice_smooth hs.v_smooth ht'.le) (slice_smooth hs.p_smooth ht'.le)
    cs hφ kφ (fun x => hs.incompressible x t ht'.le) dφ (eqn t ht')

theorem stress_bound {u : X → X} {φ : X → X} {K : ℝ}
    (hu : MemLp (fun x => ‖u x‖) 2) (hb : ∀ x, ‖fderiv ℝ φ x‖ ≤ K) :
    |∫ x, Inner.inner ℝ (u x) (fderiv ℝ φ x (u x))| ≤ K * ∫ x, ‖u x‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hi.const_mul K) ?_)
  apply Filter.Eventually.of_forall
  intro x
  calc
    _ ≤ ‖u x‖ * ‖fderiv ℝ φ x (u x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u x‖ * (K * ‖u x‖) := by
      gcongr
      exact ((fderiv ℝ φ x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
    _ = _ := by ring

theorem compact_test_bound {u₀ φ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (dφ : ∀ x, divR φ x = 0) {E K a b : ℝ}
    (hE : ∀ t ≥ 0, (∫ x : X, ‖v x t‖ ^ 2) ≤ E) (hK : ∀ x, ‖fderiv ℝ φ x‖ ≤ K)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |(∫ x, Inner.inner ℝ (v x b) (φ x)) - (∫ x, Inner.inner ℝ (v x a) (φ x))| ≤
      E * (b-a) * K := by
  rw [compact_test_identity hs hφ kφ dφ ha hab, ← Real.norm_eq_abs]
  have hk := (norm_nonneg _).trans (hK 0)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => ∫ x, Inner.inner ℝ (v x t) (fderiv ℝ φ x (v x t)))
    (a := a) (b := b) (C := K * E) (by
      intro t ht
      rw [uIoc_of_le hab] at ht
      have ht' := ha.trans ht.1.le
      rw [Real.norm_eq_abs]
      exact (stress_bound (hs.square_integrable t ht') hK).trans
        (mul_le_mul_of_nonneg_left (hE t ht') hk))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
  linarith only [he]

theorem slice_energy {u a : X → X} {q χ : X → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q) (ca : Continuous a)
    (hχ : ContDiff ℝ ∞ χ) (kχ : HasCompactSupport χ)
    (du : ∀ x, divR u x = 0)
    (eqn : ∀ x, a x + fderiv ℝ u x (u x) = -gradient q x) :
    (∫ x, 2 * χ x * Inner.inner ℝ (a x) (u x)) =
      ∫ x, (‖u x‖ ^ 2 + 2 * q x) * fderiv ℝ χ x (u x) := by
  let b := fun x => Inner.inner ℝ (u x) (u x)
  let B := fun x => b x • u x
  let C := fun x => q x • u x
  let J := B + (C + C)
  have cb : ContDiff ℝ ∞ b := hu.inner ℝ hu
  have cB : ContDiff ℝ ∞ B := cb.smul hu
  have cC : ContDiff ℝ ∞ C := hq.smul hu
  have cJ : ContDiff ℝ ∞ J := cB.add (cC.add cC)
  have dj (x : X) : divR J x = -(2 * Inner.inner ℝ (a x) (u x)) := by
    have h := hu.differentiable (by simp) x
    have db : divR B x = 2 * Inner.inner ℝ (fderiv ℝ u x (u x)) (u x) := by
      change divR (fun y => b y • u y) x = _
      rw [div_smul_at (cb.differentiable (by simp) x) h, du x, mul_zero, add_zero]
      dsimp only [b]
      rw [fderiv_inner_apply ℝ h h, real_inner_comm (u x) (fderiv ℝ u x (u x))]
      ring
    have dc : divR C x = fderiv ℝ q x (u x) := by
      change divR (fun y => q y • u y) x = _
      rw [div_smul_at (hq.differentiable (by simp) x) h, du x, mul_zero, add_zero]
    change divR (B + (C + C)) x = _
    rw [div_add_at (cB.differentiable (by simp) x) ((cC.add cC).differentiable (by simp) x),
      div_add_at (cC.differentiable (by simp) x) (cC.differentiable (by simp) x), db, dc]
    have he := congrArg (fun z => Inner.inner ℝ z (u x)) (eqn x)
    simp only [inner_add_left, inner_neg_left, inner_gradient_left] at he
    linarith
  let A := fun x => 2 * χ x * Inner.inner ℝ (a x) (u x)
  let S := fun x => (b x + 2 * q x) * fderiv ℝ χ x (u x)
  have cA : Continuous A := (continuous_const.mul hχ.continuous).mul (ca.inner hu.continuous)
  have cS : Continuous S := (cb.continuous.add (continuous_const.mul hq.continuous)).mul
    ((hχ.continuous_fderiv (by simp)).clm_apply hu.continuous)
  have kA : HasCompactSupport A := compact_of_zero kχ (fun x hx => by simp [A, hx])
  have kS : HasCompactSupport S := compact_of_zero (kχ.fderiv ℝ) (fun x hx => by simp [S, hx])
  have kJ : HasCompactSupport (fun x => χ x • J x) :=
    compact_of_zero kχ (fun x hx => by simp [hx])
  have pt (x : X) : S x - A x = divR (fun y => χ y • J y) x := by
    have hj : fderiv ℝ χ x (J x) = (b x + 2 * q x) * fderiv ℝ χ x (u x) := by
      simp [J, B, C, smul_eq_mul] <;> ring
    rw [div_smul_at (hχ.differentiable (by simp) x) (cJ.differentiable (by simp) x), dj, hj]
    dsimp only [S, A]
    ring
  have hz : (∫ x, S x - A x) = 0 := by
    simp_rw [pt]
    exact integral_div_zero (hχ.smul cJ) kJ
  rw [integral_sub (cS.integrable_of_hasCompactSupport kS)
    (cA.integrable_of_hasCompactSupport kA)] at hz
  simpa only [A, S, b, real_inner_self_eq_norm_sq] using (sub_eq_zero.mp hz).symm

theorem cutoff_energy_balance {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (kχ : HasCompactSupport χ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x, χ x * ‖v x b‖ ^ 2) - (∫ x, χ x * ‖v x a‖ ^ 2) =
      ∫ t in a..b, ∫ x, (‖v x t‖ ^ 2 + 2 * p x t) * fderiv ℝ χ x (v x t) := by
  obtain ⟨A, cA, dt, eqn⟩ := time_field hs
  let H : Set (X × ℝ) := univ ×ˢ Ici 0
  let F := fun (x : X) t => χ x * Inner.inner ℝ (v x t) (v x t)
  let G := fun (x : X) t => 2 * χ x * Inner.inner ℝ (A (x,t)) (v x t)
  have cv := hs.v_smooth.continuousOn
  have cχ : ContinuousOn (fun z : X × ℝ => χ z.1) H :=
    (hχ.continuous.comp continuous_fst).continuousOn
  have cF : ContinuousOn (Function.uncurry F) H := cχ.mul (cv.inner cv)
  have cG : ContinuousOn (Function.uncurry G) H := (continuousOn_const.mul cχ).mul (cA.inner cv)
  have sub : tsupport χ ×ˢ Icc a b ⊆ H := fun z hz => ⟨mem_univ _, ha.trans hz.2.1⟩
  have vanish (x : X) (hx : x ∉ tsupport χ) : χ x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  have he := space_time_step (F := F) (G := G) hab kχ (cF.mono sub) (cG.mono sub)
    (fun x hx _ _ => by simp [F, vanish x hx])
    (fun x hx _ _ => by simp [G, vanish x hx])
    (fun x _ t ht => by
      have d := dt x t (ha.trans_lt ht.1)
      convert (HasDerivAt.inner ℝ d d).const_mul (χ x) using 1 <;>
        first | rfl | (simp only [G, real_inner_comm (v x t) (A (x,t))]; ring))
  calc
    _ = ∫ t in a..b, ∫ x, G x t := by
      simpa only [F, real_inner_self_eq_norm_sq] using he
    _ = _ := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ht' := ha.trans_lt ht.1
      have cs : Continuous (fun x : X => A (x,t)) :=
        continuousOn_univ.mp (cA.comp (continuousOn_id.prodMk continuousOn_const)
          (fun _ _ => ⟨mem_univ _, ht'.le⟩))
      exact slice_energy (slice_smooth hs.v_smooth ht'.le) (slice_smooth hs.p_smooth ht'.le)
        cs hχ kχ (fun x => hs.incompressible x t ht'.le) (eqn t ht')

end EnergyFlux



end Problem
