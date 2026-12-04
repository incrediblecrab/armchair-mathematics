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

namespace CutoffFlow

open CircleCascade Filter

private theorem detAlong
    {v : X → ℝ → X} {x : ℝ → X} {J : ℝ → X →L[ℝ] X}
    {a b : ℝ} (hab : a < b)
    (hdiv : ∀ t ∈ Ioo a b, divR (v · t) (x t) = 0)
    (hc : ∀ w, ContinuousOn (fun s => J s w) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∀ w : X, HasDerivAt (fun s => J s w)
      (fderiv ℝ (v · t) (x t) (J t w)) t) :
    LinearMap.det (J b).toLinearMap = LinearMap.det (J a).toLinearMap := by
  classical
  let e : OrthonormalBasis (Fin 3) ℝ X := EuclideanSpace.basisFun _ _
  let B := e.toBasis
  let q (i : Fin 3) : X →L[ℝ] ℝ :=
    ⟨B.coord i, (B.coord i).continuous_of_finiteDimensional⟩
  let A (t : ℝ) := fderiv ℝ (v · t) (x t)
  let N (t : ℝ) := LinearMap.toMatrix B B (A t).toLinearMap
  let M (t : ℝ) := LinearMap.toMatrix B B (J t).toLinearMap
  have entry (s : ℝ) (i j : Fin 3) : M s i j = q i (J s (B j)) := by
    simp only [M, LinearMap.toMatrix_apply] <;> rfl
  have mc (i j : Fin 3) : ContinuousOn (fun s => M s i j) (Icc a b) := by
    simp only [entry]
    exact (q i).continuous.comp_continuousOn (hc (B j))
  have md (t : ℝ) (ht : t ∈ Ioo a b) (i j : Fin 3) :
      HasDerivAt (fun s => M s i j) ((N t * M t) i j) t := by
    have hm : (N t * M t) i j = q i (A t (J t (B j))) := by
      simp only [N, M, ← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply] <;> rfl
    simp only [hm, entry]
    exact (q i).hasFDerivAt.comp_hasDerivAt t (hd t ht (B j))
  let minor (s : ℝ) (i j : Fin 3) :=
    M s 1 i * M s 2 j - M s 1 j * M s 2 i
  let D (s : ℝ) :=
    M s 0 0 * minor s 1 2 - M s 0 1 * minor s 0 2 + M s 0 2 * minor s 0 1
  have det_eq (s : ℝ) : LinearMap.det (J s).toLinearMap = D s := by
    calc
      _ = (M s).det := by symm; apply LinearMap.det_toMatrix
      _ = D s := by rw [Matrix.det_fin_three] <;> dsimp only [D, minor] <;> ring
  have cm (i j : Fin 3) : ContinuousOn (fun s => minor s i j) (Icc a b) :=
    ((mc 1 i).mul (mc 2 j)).sub ((mc 1 j).mul (mc 2 i))
  have cD : ContinuousOn D (Icc a b) :=
    (((mc 0 0).mul (cm 1 2)).sub ((mc 0 1).mul (cm 0 2))).add
      ((mc 0 2).mul (cm 0 1))
  have dD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt D 0 t := by
    have htr := hdiv t ht
    change LinearMap.trace ℝ X (A t).toLinearMap = 0 at htr
    have hmat : LinearMap.trace ℝ X (A t).toLinearMap = (N t).trace := by
      apply LinearMap.trace_eq_matrix_trace
    rw [hmat] at htr
    change (∑ i : Fin 3, N t i i) = 0 at htr
    rw [Fin.sum_univ_three] at htr
    have h22 : N t 2 2 = -(N t 0 0 + N t 1 1) := by linarith only [htr]
    have d := md t ht
    have dm (i j : Fin 3) :=
      ((d 1 i).mul (d 2 j)).sub ((d 1 j).mul (d 2 i))
    have h := (((d 0 0).mul (dm 1 2)).sub ((d 0 1).mul (dm 0 2))).add
      ((d 0 2).mul (dm 0 1))
    convert h using 1 <;> first
      | rfl
      | simp [Matrix.mul_apply, Fin.sum_univ_three, h22] <;> ring
  obtain ⟨s, hs, hsl⟩ := exists_deriv_eq_slope D hab cD
    (fun s hs => (dD s hs).differentiableAt.differentiableWithinAt)
  rw [(dD s hs).deriv] at hsl
  have he := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hsl
  rw [det_eq b, det_eq a]
  linarith only [he]

private theorem variation
    {v : X → ℝ → X} {Φ : X × ℝ → X} {U : Set (X × ℝ)}
    {y : X} {t : ℝ} (hU : IsOpen U) (hyt : (y, t) ∈ U)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hv : DifferentiableAt ℝ (v · t) (Φ (y, t)))
    (hode : ∀ᶠ z in nhds y,
      HasDerivAt (fun s => Φ (z, s)) (v (Φ (z, t)) t) t) (w : X) :
    HasDerivAt (fun s => fderiv ℝ (fun z => Φ (z, s)) y w)
      (fderiv ℝ (v · t) (Φ (y, t)) (fderiv ℝ (fun z => Φ (z, t)) y w)) t := by
  let D := fderiv ℝ Φ
  let S := (ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)
  have hi (z : X) (s : ℝ) : HasFDerivAt (fun z' : X => (z', s)) S z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const s z)
  have hk (z : X) (s : ℝ) : HasDerivAt (fun s' : ℝ => (z, s')) (0, 1) s :=
    (hasDerivAt_const s z).prodMk (hasDerivAt_id s)
  have hyN : ∀ᶠ z : X in nhds y, (z, t) ∈ U :=
    (hi y t).continuousAt.tendsto (hU.mem_nhds hyt)
  have htN : ∀ᶠ s : ℝ in nhds t, (y, s) ∈ U :=
    (hk y t).continuousAt.tendsto (hU.mem_nhds hyt)
  have hd (q : X × ℝ) (hq : q ∈ U) : DifferentiableAt ℝ Φ q :=
    (hΦ.differentiableOn (by norm_num) q hq).differentiableAt (hU.mem_nhds hq)
  have hspace (z : X) (s : ℝ) (hz : (z, s) ∈ U) (d : X) :
      fderiv ℝ (fun z' => Φ (z', s)) z d = D (z, s) (d, 0) :=
    DFunLike.congr_fun (((hd (z, s) hz).hasFDerivAt.comp z (hi z s)).fderiv) d
  have hc : ContDiffAt ℝ 2 Φ (y, t) := (hΦ _ hyt).contDiffAt (hU.mem_nhds hyt)
  have hcD : ContDiffAt ℝ 1 D (y, t) := hc.fderiv_right (by norm_num)
  have hD := (hcD.differentiableAt (by norm_num)).hasFDerivAt
  let ev (d : X × ℝ) : ((X × ℝ) →L[ℝ] X) →L[ℝ] X :=
    ContinuousLinearMap.apply ℝ X d
  have hev (d : X × ℝ) : HasFDerivAt (fun q => D q d)
      ((ev d).comp (fderiv ℝ D (y, t))) (y, t) :=
    (ev d).hasFDerivAt.comp (y, t) hD
  have eqn : (fun z : X => D (z, t) (0, 1)) =ᶠ[nhds y]
      (fun z => v (Φ (z, t)) t) := by
    filter_upwards [hyN, hode] with z hz ho
    exact (((hd (z, t) hz).hasFDerivAt.comp_hasDerivAt t (hk z t))).unique ho
  have hleft := (hev (0, 1)).comp y (hi y t)
  have hright := hv.hasFDerivAt.comp y
    ((hd (y, t) hyt).hasFDerivAt.comp y (hi y t))
  have hmatch : fderiv ℝ D (y, t) (w, 0) (0, 1) =
      fderiv ℝ (v · t) (Φ (y, t)) (fderiv ℝ (fun z => Φ (z, t)) y w) := by
    rw [hspace y t hyt w]
    exact DFunLike.congr_fun ((hleft.congr_of_eventuallyEq eqn.symm).unique hright) w
  have hsym : IsSymmSndFDerivAt ℝ Φ (y, t) := hc.isSymmSndFDerivAt (by norm_num)
  have hswap : fderiv ℝ D (y, t) (0, 1) (w, 0) =
      fderiv ℝ D (y, t) (w, 0) (0, 1) := hsym _ _
  have hpath : HasDerivAt (fun s => D (y, s) (w, 0))
      (fderiv ℝ D (y, t) (0, 1) (w, 0)) t :=
    (hev (w, 0)).comp_hasDerivAt t (hk y t)
  rw [hswap, hmatch] at hpath
  apply hpath.congr_of_eventuallyEq
  filter_upwards [htN] with s hs
  exact hspace y s hs w

theorem unit_jacobian_before_exit
    {v : X → ℝ → X} {Φ : X × ℝ → X} {Ω : Set X} {T : ℝ}
    (hΩ : IsOpen Ω) (hT : 0 ≤ T)
    (hΦ : ContDiffOn ℝ 2 Φ (univ ×ˢ Icc 0 T))
    (hinit : ∀ z, Φ (z, 0) = z)
    (hv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (v · t) x)
    (hdiv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, divR (v · t) x = 0)
    (hode : ∀ t ∈ Ioo 0 T, ∀ z, Φ (z, t) ∈ Ω →
      HasDerivAt (fun s => Φ (z, s)) (v (Φ (z, t)) t) t)
    {y : X} (hstay : ∀ t ∈ Ioo 0 T, Φ (y, t) ∈ Ω) :
    LinearMap.det (fderiv ℝ (fun z => Φ (z, T)) y).toLinearMap = 1 := by
  let J (s : ℝ) := fderiv ℝ (fun z => Φ (z, s)) y
  have hJ0 : J 0 = ContinuousLinearMap.id ℝ X := by
    change fderiv ℝ (fun z => Φ (z, 0)) y = _
    rw [show (fun z => Φ (z, 0)) = id from funext hinit]
    exact (hasFDerivAt_id y).fderiv
  have hd0 : LinearMap.det (J 0).toLinearMap = 1 := by
    rw [hJ0]
    change LinearMap.det (LinearMap.id : X →ₗ[ℝ] X) = 1
    simp
  change LinearMap.det (J T).toLinearMap = 1
  rcases hT.eq_or_lt with he | hpos
  · rw [← he]
    exact hd0
  have hi (z : X) (s : ℝ) : HasFDerivAt (fun z' : X => (z', s))
      ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const s z)
  refine (detAlong (v := v) (x := fun s => Φ (y, s)) (J := J) hpos
    (fun t ht => hdiv t ht _ (hstay t ht)) ?_ ?_).trans hd0
  · intro w
    let ρ (r : ℝ) := T * ((1 - Real.cos r) / 2)
    let σ (s : ℝ) := Real.arccos (1 - 2 * s / T)
    have hrange (r : ℝ) : ρ r ∈ Icc 0 T := by
      constructor
      · exact mul_nonneg hpos.le (by linarith only [Real.cos_le_one r])
      · calc
          T * ((1 - Real.cos r) / 2) ≤ T * 1 :=
            mul_le_mul_of_nonneg_left (by linarith only [Real.neg_one_le_cos r]) hpos.le
          _ = T := mul_one T
    have hrs (s : ℝ) (hs : s ∈ Icc 0 T) : ρ (σ s) = s := by
      have hu : 2 * s / T ≤ 2 := (div_le_iff₀ hpos).2 (by linarith only [hs.2])
      have hl : 0 ≤ 2 * s / T := div_nonneg (mul_nonneg (by norm_num) hs.1) hpos.le
      dsimp only [ρ, σ]
      rw [Real.cos_arccos (by linarith only [hu] : -1 ≤ 1 - 2 * s / T)
        (by linarith only [hl] : 1 - 2 * s / T ≤ 1)]
      field_simp [hpos.ne'] <;> ring
    let Γ : X × ℝ → X := fun q => Φ (q.1, ρ q.2)
    have hπ : ContDiff ℝ 2 (fun q : X × ℝ => (q.1, ρ q.2)) := by
      dsimp [ρ]
      fun_prop
    have hΓ : ContDiff ℝ 2 Γ := by
      apply contDiffOn_univ.mp
      exact hΦ.comp hπ.contDiffOn (fun q _ => ⟨mem_univ _, hrange q.2⟩)
    have hDG : Continuous (fderiv ℝ Γ) := by
      apply continuous_iff_continuousAt.2
      intro q
      have hc : ContDiffAt ℝ 2 Γ q := hΓ.contDiffAt
      have hc' : ContDiffAt ℝ 1 (fderiv ℝ Γ) q := hc.fderiv_right (by norm_num)
      exact hc'.continuousAt
    have hspace (r : ℝ) : J (ρ r) w = fderiv ℝ Γ (y, r) (w, 0) := by
      have hc : ContDiffAt ℝ 2 Γ (y, r) := hΓ.contDiffAt
      have dg : HasFDerivAt Γ (fderiv ℝ Γ (y, r)) (y, r) :=
        (hc.differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := (dg.comp y (hi y r)).fderiv
      have hw := DFunLike.congr_fun hcomp w
      exact hw
    have hσ : Continuous σ := by dsimp [σ]; fun_prop
    have hpair : Continuous (fun s : ℝ => (y, σ s)) := continuous_const.prodMk hσ
    have hc : Continuous (fun s : ℝ => fderiv ℝ Γ (y, σ s) (w, 0)) :=
      (ContinuousLinearMap.apply ℝ X (w, (0 : ℝ))).continuous.comp (hDG.comp hpair)
    apply hc.continuousOn.congr
    intro s hs
    first
    | simpa only [hrs s hs] using hspace (σ s)
    | simpa only [hrs s hs] using (hspace (σ s)).symm
  · intro t ht w
    let U : Set (X × ℝ) := univ ×ˢ Ioo 0 T
    have hopen : IsOpen U := isOpen_univ.prod isOpen_Ioo
    have hyt : (y, t) ∈ U := ⟨mem_univ _, ht⟩
    have hcU : ContDiffOn ℝ 2 Φ U :=
      hΦ.mono (fun q hq => ⟨mem_univ _, hq.2.1.le, hq.2.2.le⟩)
    have hd : DifferentiableAt ℝ Φ (y, t) :=
      (hcU.differentiableOn (by norm_num) _ hyt).differentiableAt (hopen.mem_nhds hyt)
    have hct : ContinuousAt (fun z : X => Φ (z, t)) y :=
      (hd.hasFDerivAt.comp y (hi y t)).continuousAt
    apply variation (v := v) hopen hyt hcU (hv t ht _ (hstay t ht)) ?_ w
    filter_upwards [hct.tendsto (hΩ.mem_nhds (hstay t ht))] with z hz
    exact hode t ht z hz

end CutoffFlow



end Problem
