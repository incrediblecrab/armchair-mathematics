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

-- library carried over from euler-v3-r1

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

/-- A signed pressure sample at a prescribed time horizon, without assuming
that any radial halving occurs. If the initial radial velocity extrapolates
to the axis by `T`, the sampled pressure term is strictly below `g ^ 2`. -/
theorem EulerGlobalSol.radial_pressure_sample_before_deadline
    {u₀ : CircleCascade.X → CircleCascade.X}
    {v : CircleCascade.X → ℝ → CircleCascade.X}
    {p : CircleCascade.X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → CircleCascade.X} {T : ℝ}
    (hT : 0 < T) (cx : ContinuousOn x (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (v (x t) t) t)
    (hp : ∀ t ∈ Ioo 0 T, CircleCascade.axial (x t) (-gradient (p · t) (x t)) = 0)
    (hg : CircleCascade.axial (x 0) (u₀ (x 0)) ≠ 0) :
    let r := fun t : ℝ => Real.sqrt ((x t 0) ^ 2 + (x t 1) ^ 2)
    let d₀ := x 0 0 * u₀ (x 0) 0 + x 0 1 * u₀ (x 0) 1
    let g := CircleCascade.axial (x 0) (u₀ (x 0))
    ∃ c ∈ Ioo 0 T,
      2 * (r T - r 0 - T * (d₀ / r 0)) * r c ^ 3 =
        T ^ 2 * (g ^ 2 - r c ^ 2 *
          (x c 0 * gradient (p · c) (x c) 0 + x c 1 * gradient (p · c) (x c) 1)) := by
  let w := fun t : ℝ => v (x t) t
  let P' := fun t : ℝ => gradient (p · t) (x t)
  let G := CircleCascade.axial (x 0) (u₀ (x 0))
  let Q := fun t : ℝ => (x t 0) ^ 2 + (x t 1) ^ 2
  let R := fun t : ℝ => Real.sqrt (Q t)
  let D := fun t : ℝ => x t 0 * w t 0 + x t 1 * w t 1
  let U := fun t : ℝ => D t / R t
  have hL (t : ℝ) (ht : t ∈ Icc 0 T) : CircleCascade.axial (x t) (w t) = G := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [w, G, hs.init]
    · apply CircleCascade.torque_free_endpoint (x := x) hs h
      · exact cx.mono (fun _ hz => ⟨hz.1, hz.2.trans ht.2⟩)
      · exact fun s hz => hx s ⟨hz.1, hz.2.trans_le ht.2⟩
      · exact fun s hz => hp s ⟨hz.1, hz.2.trans_le ht.2⟩
  have hQ (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Q t := by
    rcases eq_or_ne (x t 0) 0 with h₀ | h₀
    · have h₁ : x t 1 ≠ 0 := by
        intro hz
        apply hg
        change G = 0
        rw [← hL t ht]
        simp [CircleCascade.axial, h₀, hz]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₁)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₀) (sq_nonneg _)
  have hR (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < R t := Real.sqrt_pos.2 (hQ t ht)
  have hR₂ (t : ℝ) (ht : t ∈ Icc 0 T) : R t ^ 2 = Q t := Real.sq_sqrt (hQ t ht).le
  have cw : ContinuousOn w (Icc 0 T) :=
    hs.v_smooth.continuousOn.comp (cx.prodMk continuousOn_id)
      (fun t ht => ⟨mem_univ _, ht.1⟩)
  have cc {f : ℝ → CircleCascade.X} (hf : ContinuousOn f (Icc 0 T)) (i : Fin 3) :
      ContinuousOn (fun s => f s i) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hf
  have cR : ContinuousOn R (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn (((cc cx 0).pow 2).add ((cc cx 1).pow 2))
  have cU : ContinuousOn U (Icc 0 T) :=
    (((cc cx 0).mul (cc cw 0)).add ((cc cx 1).mul (cc cw 1))).div cR
      (fun t ht => (hR t ht).ne')
  have coord {f : ℝ → CircleCascade.X} {b : CircleCascade.X} {t : ℝ}
      (hf : HasDerivAt f b t) (i : Fin 3) : HasDerivAt (fun s => f s i) (b i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
  have dR (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt R (U t) t := by
    have dq : HasDerivAt Q (2 * D t) t := by
      convert ((coord (hx t ht) 0).pow 2).add ((coord (hx t ht) 1).pow 2) using 1 <;>
        dsimp [Q, D, w] <;> ring
    have hq := hQ t ⟨ht.1.le, ht.2.le⟩
    have hn : Real.sqrt (Q t) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    convert (Real.hasDerivAt_sqrt hq.ne').comp t dq using 1 <;>
      dsimp [R, U] <;> field_simp [hn] <;> ring
  let B := fun t : ℝ => w t 0 ^ 2 + w t 1 ^ 2 -
    (x t 0 * P' t 0 + x t 1 * P' t 1)
  have dD (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt D (B t) t := by
    have hw : HasDerivAt w (-P' t) t := CircleCascade.material_acceleration hs ht.1 (hx t ht)
    have dx (i : Fin 3) : HasDerivAt (fun s => x s i) (w t i) t := coord (hx t ht) i
    have dw (i : Fin 3) : HasDerivAt (fun s => w s i) (-(P' t i)) t := coord hw i
    convert ((dx 0).mul (dw 0)).add ((dx 1).mul (dw 1)) using 1 <;>
      dsimp [D, B] <;> ring
  let A := fun t : ℝ => (B t * R t - D t * U t) / R t ^ 2
  have dU (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt U (A t) t :=
    (dD t ht).div (dR t ht) (hR t ⟨ht.1.le, ht.2.le⟩).ne'
  let K := (R T - R 0 - T * U 0) / T ^ 2
  have hK : K * T ^ 2 = R T - R 0 - T * U 0 := div_mul_cancel₀ _ (pow_ne_zero 2 hT.ne')
  let F := fun t : ℝ => R t - K * t ^ 2
  let J := fun t : ℝ => U t - 2 * K * t
  have cF : ContinuousOn F (Icc 0 T) := cR.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have dF (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (J t) t := by
    convert (dR t ht).sub (((hasDerivAt_id t).pow 2).const_mul K) using 1 <;>
      dsimp [F, J] <;> ring
  obtain ⟨s, hst, hsl⟩ := exists_hasDerivAt_eq_slope F J hT cF dF
  have he : J s = J 0 := by
    rw [hsl, sub_zero, div_eq_iff hT.ne']
    dsimp only [F, J]
    nlinarith only [hK]
  have cJ : ContinuousOn J (Icc 0 T) := cU.sub (continuousOn_const.mul continuousOn_id)
  have dJ (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt J (A t - 2 * K) t := by
    convert (dU t ⟨ht.1, ht.2.trans hst.2⟩).sub ((hasDerivAt_id t).const_mul (2 * K))
      using 1 <;> dsimp [J] <;> ring
  obtain ⟨c, hcs, hsl'⟩ := exists_hasDerivAt_eq_slope J (fun t => A t - 2 * K)
    hst.1 (cJ.mono (fun _ hz => ⟨hz.1, hz.2.trans hst.2.le⟩)) dJ
  have hc : c ∈ Ioo 0 T := ⟨hcs.1, hcs.2.trans hst.2⟩
  have hcc : c ∈ Icc 0 T := ⟨hc.1.le, hc.2.le⟩
  rw [he, sub_self, zero_div] at hsl'
  have hA : A c = 2 * K := sub_eq_zero.mp hsl'
  have hsamp : A c * R c ^ 3 =
      G ^ 2 - R c ^ 2 * (x c 0 * P' c 0 + x c 1 * P' c 1) := by
    calc
      A c * R c ^ 3 = B c * Q c - D c ^ 2 := by
        rw [← hR₂ c hcc]
        dsimp only [A, U]
        field_simp [(hR c hcc).ne'] <;> ring
      _ = _ := by
        rw [← hL c hcc, hR₂ c hcc]
        dsimp only [CircleCascade.axial, Q, D, B]
        ring
  have hd₀ : D 0 = x 0 0 * u₀ (x 0) 0 + x 0 1 * u₀ (x 0) 1 := by
    simp only [D, w, hs.init]
  refine ⟨c, hc, ?_⟩
  change 2 * (R T - R 0 - T * ((x 0 0 * u₀ (x 0) 0 + x 0 1 * u₀ (x 0) 1) / R 0)) *
    R c ^ 3 = T ^ 2 * (G ^ 2 - R c ^ 2 * (x c 0 * P' c 0 + x c 1 * P' c 1))
  rw [← hd₀, ← hsamp, hA]
  change 2 * (R T - R 0 - T * U 0) * R c ^ 3 = T ^ 2 * (2 * K * R c ^ 3)
  rw [← hK]
  ring



end Problem
