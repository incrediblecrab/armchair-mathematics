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

open CircleCascade in
/-- A translating ball aimed at a resting particle forces a pressure-gradient
contrast somewhere before the ballistic arrival time. No symmetry or bound on
transverse velocity is needed. For `translating_core_datum 1 (1/4)`, take
`T = 1`, `r = 1/8`, labels initially at `b`, and the target initially at `e₀`.
The openness and avoidance hypotheses concern only the endpoint flow. -/
theorem EulerGlobalSol.translating_ball_pressure_sample
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    {q : X → ℝ → X} {y : ℝ → X}
    (cq : ∀ b ∈ Metric.closedBall (0 : X) r, ContinuousOn (q b) (Icc 0 T))
    (cy : ContinuousOn y (Icc 0 T))
    (hq : ∀ b ∈ Metric.closedBall (0 : X) r, ∀ t ∈ Ioo 0 T,
      HasDerivAt (q b) (v (q b t) t) t)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (v (y t) t) t)
    (ballistic : ∀ b ∈ Metric.closedBall (0 : X) r,
      q b 0 - y 0 + T • (u₀ (q b 0) - u₀ (y 0)) = b)
    (cend : ContinuousOn (fun b => q b T) (Metric.closedBall (0 : X) r))
    (hopen : IsOpen ((fun b => q b T) '' Metric.ball (0 : X) r))
    (avoid : ∀ b ∈ Metric.closedBall (0 : X) r, q b T ≠ y T) :
    ∃ b ∈ Metric.closedBall (0 : X) r, ∃ t ∈ Ioo 0 T,
      r ≤ T ^ 2 * ‖gradient (p · t) (q b t) - gradient (p · t) (y t)‖ := by
  classical
  let B := Metric.closedBall (0 : X) r
  let F : X → X := fun b => q b T
  let D : X → X := fun b => F b - y T - b
  have far : ∃ b ∈ B, r ≤ 2 * ‖D b‖ := by
    by_contra h
    have small (b : X) (hb : b ∈ B) : 2 * ‖D b‖ < r :=
      lt_of_not_ge (fun he => h ⟨b, hb, he⟩)
    have hzero : (0 : X) ∈ B := by simp [B, hr.le]
    have hcenter : 2 * ‖F 0 - y T‖ < r := by simpa [D] using small 0 hzero
    have cd : ContinuousOn (fun b => ‖F b - y T‖) B :=
      (cend.sub continuousOn_const).norm
    obtain ⟨b, hb, hm⟩ := (isCompact_closedBall (0 : X) r).exists_isMinOn
      ⟨0, hzero⟩ cd
    have near (z : X) (hz : z ∈ B) : ‖F b - y T‖ ≤ ‖F z - y T‖ := by
      first | exact hm hz | exact hm z hz | exact (isMinOn_iff.mp hm) z hz
    have hnorm : ‖b‖ ≤ ‖F b - y T‖ + ‖D b‖ := by
      calc
        ‖b‖ = ‖(F b - y T) - D b‖ := congrArg norm (by dsimp only [D]; abel)
        _ ≤ _ := norm_sub_le _ _
    have hbi : b ∈ Metric.ball (0 : X) r := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hnorm, near 0 hzero, hcenter, small b hb]
    -- An interior nearest image point can be moved closer along the ray.
    let d := F b - y T
    let L : ℝ → X := fun s => y T + s • d
    have cL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hL : L 1 = F b := by dsimp only [L, d]; rw [one_smul]; abel
    have ho : IsOpen (F '' Metric.ball (0 : X) r) := hopen
    have hn : L ⁻¹' (F '' Metric.ball (0 : X) r) ∈ nhds (1 : ℝ) := by
      apply (ho.preimage cL).mem_nhds
      change L 1 ∈ _
      rw [hL]
      exact ⟨b, hbi, rfl⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hn
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδε : δ < ε := calc
      δ ≤ ε / 2 := min_le_left _ _
      _ < ε := by linarith
    have hpos : 0 < 1 - δ := by
      have hh : δ ≤ 1 / 2 := min_le_right _ _
      linarith
    have hmem : 1 - δ ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ]
      exact hδε
    have hit : L (1 - δ) ∈ F '' Metric.ball (0 : X) r := hsub hmem
    obtain ⟨z, hz, he⟩ := hit
    have hh := near z (Metric.ball_subset_closedBall hz)
    have hray : L (1 - δ) - y T = (1 - δ) • d := by dsimp only [L]; abel
    rw [he, hray, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hh
    change ‖d‖ ≤ (1 - δ) * ‖d‖ at hh
    have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (avoid b hb))
    nlinarith only [hh, mul_pos hδ hd]
  obtain ⟨b, hb, hbig⟩ := far
  let d := D b
  let Z : ℝ → X := fun t => q b t - y t
  let W : ℝ → X := fun t => v (q b t) t - v (y t) t
  let G : ℝ → X := fun t => gradient (p · t) (q b t) - gradient (p · t) (y t)
  let ell : X →L[ℝ] ℝ := innerSL ℝ d
  change r ≤ 2 * ‖d‖ at hbig
  have hd : 0 < ‖d‖ := by linarith only [hr, hbig]
  have hb' : Z 0 + T • W 0 = b := by
    simpa only [Z, W, hs.init] using ballistic b hb
  have hvec : Z T - (Z 0 + T • W 0) = d := by rw [hb']; rfl
  have hdisp : ell (Z T) - (ell (Z 0) + T * ell (W 0)) = ‖d‖ ^ 2 := calc
    _ = ell (Z T - (Z 0 + T • W 0)) := by simp
    _ = ell d := congrArg ell hvec
    _ = _ := by change inner ℝ d d = _; rw [real_inner_self_eq_norm_sq]
  -- Subtract a quadratic matching the endpoint discrepancy and apply Rolle twice.
  let A := ‖d‖ ^ 2 / T ^ 2
  have hA : A * T ^ 2 = ‖d‖ ^ 2 := by dsimp only [A]; field_simp [hT.ne']
  let f : ℝ → ℝ := fun t => ell (Z t) - ell (Z 0) - t * ell (W 0) - A * t ^ 2
  let w : ℝ → ℝ := fun t => ell (W t) - ell (W 0) - (2 * A) * t
  have cf : ContinuousOn f (Icc 0 T) :=
    (((ell.continuous.comp_continuousOn ((cq b hb).sub cy)).sub continuousOn_const).sub
      (continuousOn_id.mul continuousOn_const)).sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have df (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt f (w t) t := by
    have hz : HasDerivAt Z (W t) t := (hq b hb t ht).sub (hy t ht)
    have hl : HasDerivAt (fun s => ell (Z s)) (ell (W t)) t :=
      ell.hasFDerivAt.comp_hasDerivAt t hz
    convert ((hl.sub_const (ell (Z 0))).sub
      ((hasDerivAt_id t).mul_const (ell (W 0)))).sub
      (((hasDerivAt_id t).pow 2).const_mul A) using 1 <;> dsimp [f, w] <;> ring
  have f0 : f 0 = 0 := by simp [f]
  have fT : f T = 0 := by dsimp only [f]; rw [hA]; linarith only [hdisp]
  obtain ⟨s, hs', hsl⟩ := exists_hasDerivAt_eq_slope f w hT cf df
  have ws : w s = 0 := by simpa only [fT, f0, sub_self, zero_div] using hsl
  have w0 : w 0 = 0 := by simp [w]
  have cv (z : ℝ → X) (cz : ContinuousOn z (Icc 0 T)) :
      ContinuousOn (fun t => v (z t) t) (Icc 0 T) := by
    have cp : ContinuousOn (fun t => (z t, t)) (Icc 0 T) := cz.prodMk continuousOn_id
    have cm : MapsTo (fun t => (z t, t)) (Icc 0 T) (univ ×ˢ Ici 0) :=
      fun t ht => ⟨mem_univ _, ht.1⟩
    exact hs.v_smooth.continuousOn.comp cp cm
  have cw : ContinuousOn w (Icc 0 T) :=
    ((ell.continuous.comp_continuousOn ((cv (q b) (cq b hb)).sub (cv y cy))).sub
      continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
  let acc : ℝ → ℝ := fun t => ell (-G t) - 2 * A
  have dw (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt w (acc t) t := by
    have hi : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hs'.2⟩
    have hw : HasDerivAt W (-G t) t := by
      have hh := (material_acceleration hs hi.1 (hq b hb t hi)).sub
        (material_acceleration hs hi.1 (hy t hi))
      convert hh using 1 <;> dsimp [G, W] <;> abel
    have hl : HasDerivAt (fun s => ell (W s)) (ell (-G t)) t :=
      ell.hasFDerivAt.comp_hasDerivAt t hw
    convert (hl.sub_const (ell (W 0))).sub ((hasDerivAt_id t).const_mul (2 * A))
      using 1 <;> dsimp [w, acc] <;> ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope w acc hs'.1
    (cw.mono (fun z hz => ⟨hz.1, hz.2.trans hs'.2.le⟩)) dw
  have hacc : acc t = 0 := by simpa only [ws, w0, sub_self, zero_div] using he
  have heq : ell (-G t) = 2 * A := sub_eq_zero.mp hacc
  have hcs : ell (-G t) ≤ ‖d‖ * ‖G t‖ := by
    change inner ℝ d (-G t) ≤ _
    simpa only [norm_neg] using real_inner_le_norm d (-G t)
  rw [heq] at hcs
  have hscale := mul_le_mul_of_nonneg_right hcs (sq_nonneg T)
  have hbound : 2 * ‖d‖ ≤ T ^ 2 * ‖G t‖ := by
    by_contra! hlt
    nlinarith only [hscale, hA, mul_lt_mul_of_pos_left hlt hd]
  exact ⟨b, hb, t, ⟨ht.1, ht.2.trans hs'.2⟩, hbig.trans hbound⟩



end Problem
