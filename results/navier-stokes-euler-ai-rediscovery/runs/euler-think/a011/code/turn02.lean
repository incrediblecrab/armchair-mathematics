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

theorem material_loop_circulation
    {u₀ : CircleCascade.X → CircleCascade.X}
    {v : CircleCascade.X → ℝ → CircleCascade.X} {p : CircleCascade.X → ℝ → ℝ}
    (sol : EulerGlobalSol u₀ v p) {T : ℝ} (hT : 0 < T)
    (γ J : ℝ → ℝ → CircleCascade.X)
    (cγ : ContinuousOn (Function.uncurry γ) (Icc (0 : ℝ) 1 ×ˢ Icc 0 T))
    (cJ : ContinuousOn (Function.uncurry J) (Icc (0 : ℝ) 1 ×ˢ Icc 0 T))
    (closed : ∀ t ∈ Icc 0 T, γ 0 t = γ 1 t)
    (tangent : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun a => γ a t) (J s t) s)
    (particle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 T,
      HasDerivAt (γ s) (v (γ s t) t) t)
    (stretch : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 T,
      HasDerivAt (J s) (fderiv ℝ (v · t) (γ s t) (J s t)) t)
    (cwork : ContinuousOn (fun z : ℝ × ℝ =>
      inner ℝ (-gradient (p · z.2) (γ z.1 z.2)) (J z.1 z.2) +
      inner ℝ (v (γ z.1 z.2) z.2)
        (fderiv ℝ (v · z.2) (γ z.1 z.2) (J z.1 z.2)))
      (Icc (0 : ℝ) 1 ×ˢ Icc 0 T)) :
    (∫ s in (0 : ℝ)..1, inner ℝ (v (γ s T) T) (J s T)) =
      ∫ s in (0 : ℝ)..1, inner ℝ (u₀ (γ s 0)) (J s 0) := by
  let R := Icc (0 : ℝ) 1 ×ˢ Icc 0 T
  let W := fun s t => v (γ s t) t
  let L := fun s t => inner ℝ (W s t) (J s t)
  let B := fun s t => inner ℝ (W s t) (W s t) / 2 - p (γ s t) t
  let D := fun s t => inner ℝ (-gradient (p · t) (γ s t)) (J s t) +
    inner ℝ (W s t) (fderiv ℝ (v · t) (γ s t) (J s t))
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have cD : ContinuousOn (Function.uncurry D) R := cwork
  have cW : ContinuousOn (Function.uncurry W) R :=
    sol.v_smooth.continuousOn.comp (cγ.prodMk continuous_snd.continuousOn)
      (fun z hz => ⟨mem_univ _, hz.2.1⟩)
  have cL : ContinuousOn (Function.uncurry L) R :=
    continuous_inner.comp_continuousOn (cW.prodMk cJ)
  have row {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) R)
      {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (fun s => f s t) (Icc 0 1) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, ht⟩)
  have col {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) R)
      {s : ℝ} (hs : s ∈ Icc 0 1) : ContinuousOn (f s) (Icc 0 T) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hs, ht⟩)
  have innerD {f g : ℝ → CircleCascade.X} {df dg : CircleCascade.X} {s : ℝ}
      (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s) :
      HasDerivAt (fun a => inner ℝ (f a) (g a))
        (inner ℝ df (g s) + inner ℝ (f s) dg) s := by
    first
    | simpa only [add_comm, real_inner_comm] using hf.inner ℝ hg
    | simpa only [add_comm, real_inner_comm] using hf.inner hg
  have dt (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (L s) (D s t) t :=
    innerD (CircleCascade.material_acceleration sol ht.1 (particle s hs t ht))
      (stretch s hs t ht)
  have slice {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {g : CircleCascade.X → ℝ → Y}
      (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ Ici 0))
      (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => g x t) := by
    have hm : MapsTo (fun x : CircleCascade.X => (x, t)) univ (univ ×ˢ Ici 0) :=
      fun _ _ => ⟨mem_univ _, ht⟩
    exact contDiffOn_univ.mp (hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn hm)
  have ds (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun a => B a t) (D s t) s := by
    have hv : DifferentiableAt ℝ (v · t) (γ s t) :=
      (slice (g := v) sol.v_smooth t ht.1).differentiable (by simp) _
    have hp : DifferentiableAt ℝ (p · t) (γ s t) :=
      (slice (g := p) sol.p_smooth t ht.1).differentiable (by simp) _
    have hdv : HasFDerivAt (fun y : CircleCascade.X => v y t)
        (fderiv ℝ (fun y : CircleCascade.X => v y t) (γ s t)) (γ s t) :=
      hv.hasFDerivAt
    have hw : HasDerivAt (fun a => W a t)
        (fderiv ℝ (v · t) (γ s t) (J s t)) s := by
      have hh := hdv.comp_hasDerivAt s (tangent s hs t ht)
      simpa only [Function.comp_def, W] using hh
    have hpr : HasDerivAt (fun a => p (γ a t) t)
        (inner ℝ (gradient (p · t) (γ s t)) (J s t)) s := by
      have hh := hp.hasGradientAt.hasFDerivAt.comp_hasDerivAt s (tangent s hs t ht)
      first
      | exact hh
      | simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hh
    convert ((innerD hw hw).div_const 2).sub hpr using 1 <;>
      dsimp [B, D, W] <;> simp only [inner_neg_left, real_inner_comm] <;> ring
  have vertical (s : ℝ) (hs : s ∈ Icc 0 1) :
      (∫ t in 0..T, D s t) = L s T - L s 0 := by
    have hi : IntervalIntegrable (D s) volume 0 T :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hT.le] using col cD hs)
    have hc := col cL hs
    have hd := dt s hs
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hc hd hi
    | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le hc
        (fun t ht => (hd t ht).hasDerivWithinAt) hi
  have horizontal (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in (0 : ℝ)..1, D s t) = 0 := by
    have hi : IntervalIntegrable (fun s => D s t) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le h01] using row cD ht)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun s => B s t) (f' := fun s => D s t)
      (fun s hs => ds s (by simpa only [uIcc_of_le h01] using hs) t ht) hi
    simpa only [B, W, closed t ht, sub_self] using he
  have hcompact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hlarge : IntegrableOn (Function.uncurry D) R (volume.prod volume) := by
    first
    | exact cD.integrableOn_compact hcompact
    | exact hcompact.integrableOn_of_continuousOn cD
  have hsmall : IntegrableOn (Function.uncurry D) (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 T)
      (volume.prod volume) :=
    hlarge.mono_set (fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩)
  have hiD : Integrable (Function.uncurry D)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc 0 T))) := by
    simpa only [IntegrableOn, Measure.prod_restrict, measurableSet_Ioc] using hsmall
  have swap : (∫ s in (0 : ℝ)..1, ∫ t in 0..T, D s t) =
      ∫ t in 0..T, ∫ s in (0 : ℝ)..1, D s t := by
    simp only [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le hT.le]
    exact integral_integral_swap hiD
  have hz : (∫ s in (0 : ℝ)..1, (L s T - L s 0)) = 0 := calc
    _ = ∫ s in (0 : ℝ)..1, ∫ t in 0..T, D s t :=
      intervalIntegral.integral_congr (fun s hs =>
        (vertical s (by simpa only [uIcc_of_le h01] using hs)).symm)
    _ = ∫ t in 0..T, ∫ s in (0 : ℝ)..1, D s t := swap
    _ = ∫ _t in 0..T, (0 : ℝ) :=
      intervalIntegral.integral_congr (fun t ht =>
        horizontal t (by simpa only [uIcc_of_le hT.le] using ht))
    _ = 0 := by simp
  have li (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => L s t) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le h01] using row cL ht)
  rw [intervalIntegral.integral_sub (li T ⟨hT.le, le_rfl⟩) (li 0 ⟨le_rfl, hT.le⟩)] at hz
  simpa only [L, W, sol.init] using sub_eq_zero.mp hz



end Problem
