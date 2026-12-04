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

-- from e09/library/l00
namespace HermiteCover

theorem riccati_weight {e de : ℝ → ℝ} {T β l h : ℝ}
    (hT : 0 < T) (hlh : l < h)
    (ce : ContinuousOn e (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, 0 < e t + h)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt e (de t) t)
    (hr : ∀ t ∈ Ioo 0 T, de t ≤ β * (e t + l) * (e t + h)) :
    (e T + l) / (e T + h) * Real.exp (-(β * (h - l)) * T) ≤
      (e 0 + l) / (e 0 + h) := by
  let c := β * (h - l)
  let F := fun t => (e t + l) / (e t + h) * Real.exp (-c * t)
  let D := fun t => (de t * (h - l) / (e t + h)^2 - c * ((e t + l) / (e t + h))) *
    Real.exp (-c * t)
  have cf : ContinuousOn F (Icc 0 T) :=
    (((ce.add continuousOn_const).div (ce.add continuousOn_const)
      (fun t ht => (hp t ht).ne'))).mul (by fun_prop)
  have df (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (D t) t := by
    have hn := (hp t ⟨ht.1.le, ht.2.le⟩).ne'
    have dq := ((hd t ht).add_const l).div ((hd t ht).add_const h) hn
    have dx : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    convert dq.mul dx.exp using 1 <;>
      first | rfl | (dsimp [D, F]; field_simp [hn] <;> ring)
  have nd (t : ℝ) (ht : t ∈ Ioo 0 T) : D t ≤ 0 := by
    have hn := hp t ⟨ht.1.le, ht.2.le⟩
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (by positivity : 0 < (e t + h)^2)).2
    calc
      de t * (h - l) ≤ (β * (e t + l) * (e t + h)) * (h - l) :=
        mul_le_mul_of_nonneg_right (hr t ht) (sub_nonneg.mpr hlh.le)
      _ = c * ((e t + l) / (e t + h)) * (e t + h)^2 := by
        dsimp [c]
        field_simp [hn.ne'] <;> ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F D hT cf df
  have hn := nd t ht
  rw [he] at hn
  have hs := (div_le_iff₀ (sub_pos.mpr hT)).1 hn
  have hf : F T ≤ F 0 := by linarith only [hs]
  simpa [F, c] using hf

private theorem exp_factor_lower :
    (263/2000 : ℝ) ≤ Real.exp (-(79/1000 * (293/1000 - 37/1000)) * 100) := by
  have h₁ : (46931/50000 : ℝ) ≤ (1 - 79/20000 : ℝ)^16 := by norm_num
  have h₂ : (1 - 79/20000 : ℝ) ≤ Real.exp (-79/20000) := by
    linarith only [Real.add_one_le_exp (-79/20000 : ℝ)]
  calc
    (263/2000 : ℝ) ≤ (46931/50000 : ℝ)^32 := by norm_num
    _ ≤ ((1 - 79/20000 : ℝ)^16)^32 := pow_le_pow_left₀ (by norm_num) h₁ 32
    _ = (1 - 79/20000 : ℝ)^512 := by rw [← pow_mul]
    _ ≤ (Real.exp (-79/20000))^512 := pow_le_pow_left₀ (by norm_num) h₂ 512
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1 <;> norm_num

theorem box_100_bound {e de : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T) (hT : T ≤ 100)
    (ce : ContinuousOn e (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (hi : e 0 ≤ 1/640)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt e (de t) t)
    (hr : ∀ t ∈ Ioo 0 T,
      de t ≤ 79/1000 * (e t + 37/1000) * (e t + 293/1000)) :
    e T ≤ 315699797/5519000 := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    linarith only [hi]
  have pos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < e s + 293/1000 := by
    linarith only [hn s hs]
  have hw := riccati_weight h (by norm_num : (37/1000 : ℝ) < 293/1000) ce pos hd hr
  have hq : (263/2000 : ℝ) ≤ Real.exp (-(79/1000 * (293/1000 - 37/1000)) * T) :=
    exp_factor_lower.trans (Real.exp_le_exp.mpr (by linarith only [hT]))
  have hinit : (e 0 + 37/1000) / (e 0 + 293/1000) ≤
      ((1/640 : ℝ) + 37/1000) / (1/640 + 293/1000) := by
    apply (div_le_iff₀ (pos 0 ⟨le_rfl, h.le⟩)).2
    linarith only [hi]
  have het := hn T ⟨h.le, le_rfl⟩
  have hfrac : 0 ≤ (e T + 37/1000) / (e T + 293/1000) := by positivity
  have hx := (mul_le_mul_of_nonneg_left hq hfrac).trans (hw.trans hinit)
  have hy := (le_div_iff₀ (by norm_num : (0 : ℝ) < 263/2000)).2 hx
  have hz := (div_le_iff₀ (pos T ⟨h.le, le_rfl⟩)).1 hy
  linarith only [hz]

end HermiteCover

-- from e09/library/l01
namespace HermiteTailCover

theorem full_tail_initial {L low tail e : ℝ} (hL : 16 ≤ L)
    (hl : 0 ≤ low) (hbox : low ≤ 16 / L^3) (htail : tail ≤ 1)
    (herr : e ≤ (21/40 + 3*L/20 + L^2/64) * low + ((133/30)/L) * tail) :
    e ≤ 5/L := by
  have hp : 0 < L := by linarith
  have hc : 21/40 + 3*L/20 + L^2/64 ≤ L^2/32 := by
    nlinarith only [sq_nonneg (L - 16), hL]
  calc
    e ≤ _ := herr
    _ ≤ L^2/32 * (16/L^3) + ((133/30)/L) * 1 :=
      add_le_add (mul_le_mul hc hbox hl (by positivity))
        (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = (1/2 + 133/30)/L := by field_simp [hp.ne'] <;> ring
    _ ≤ 5/L := div_le_div_of_nonneg_right (by norm_num) hp.le

theorem full_tail_window {Q T : ℝ} {z dz : ℝ → ℝ} (hQ : 0 < Q)
    (ht : 0 ≤ T) (hT : T ≤ 3*Q/20)
    (cz : ContinuousOn z (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hi : z 0 ≤ 25) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt z (dz t) t)
    (hr : ∀ t ∈ Ioo 0 T, Q * dz t ≤ 5/4 * z t * Real.sqrt (z t)) :
    z T ≤ 775 := by
  rcases ht.eq_or_lt with he | h
  · rw [← he]
    linarith only [hi]
  let F := fun t => Q / (z t + 25) + (1/8 : ℝ) * t
  let D := fun t => 1/8 - (Q * dz t) / (z t + 25)^2
  have hp (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < z s + 25 := by
    linarith only [hn s hs]
  have cf : ContinuousOn F (Icc 0 T) :=
    (continuousOn_const.div (cz.add continuousOn_const) (fun s hs => (hp s hs).ne')).add
      (continuousOn_const.mul continuousOn_id)
  have df (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt F (D s) s := by
    have d := ((hasDerivAt_const s Q).div ((hd s hs).add_const 25)
      (hp s ⟨hs.1.le, hs.2.le⟩).ne').add ((hasDerivAt_id s).const_mul (1/8 : ℝ))
    convert d using 1 <;> first | rfl | (dsimp [D, F]; ring)
  have nd (s : ℝ) (hs : s ∈ Ioo 0 T) : 0 ≤ D s := by
    have hz := hn s ⟨hs.1.le, hs.2.le⟩
    have ha : 10 * Real.sqrt (z s) ≤ z s + 25 := by
      nlinarith only [sq_nonneg (Real.sqrt (z s) - 5), Real.sq_sqrt hz]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (sq_pos_of_pos (hp s ⟨hs.1.le, hs.2.le⟩))).2
    nlinarith only [mul_le_mul_of_nonneg_left ha hz, hr s hs, hz]
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F D h cf df
  have hslope := nd s hs
  rw [he] at hslope
  have hv := (le_div_iff₀ (sub_pos.mpr h)).1 hslope
  have hf : F 0 ≤ F T := by linarith only [hv]
  simp only [F, mul_zero, add_zero] at hf
  have hinit : Q/50 ≤ Q/(z 0 + 25) := by
    apply (le_div_iff₀ (hp 0 ⟨le_rfl, h.le⟩)).2
    nlinarith only [mul_le_mul_of_nonneg_left hi hQ.le]
  have hend : Q/800 ≤ Q/(z T + 25) := by linarith only [hinit, hf, hT]
  have he' := (le_div_iff₀ (hp T ⟨h.le, le_rfl⟩)).1 hend
  by_contra! hbad
  nlinarith only [he', mul_pos hQ (sub_pos.mpr hbad)]

end HermiteTailCover

-- from e10/library/l00
namespace ShellJets

private theorem real_cube (a : ℝ) : ∃ b : ℝ, b ^ 3 = a := by
  have pos (v : ℝ) (hv : 0 < v) : Real.exp (Real.log v / 3) ^ 3 = v := by
    rw [← Real.exp_nat_mul]
    convert Real.exp_log hv using 1 <;> congr 1 <;> push_cast <;> ring
  rcases lt_trichotomy a 0 with h | h | h
  · refine ⟨-Real.exp (Real.log (-a) / 3), ?_⟩
    linear_combination -(pos (-a) (neg_pos.mpr h))
  · exact ⟨0, by simp [h]⟩
  · exact ⟨_, pos a h⟩

private theorem dilation_moments (A B C : ℝ) :
    ∃ x y z : ℝ,
      x^3 / 3^3 + y^3 / 9^3 + z^3 / 27^3 = A ∧
      x^3 / 3^5 + y^3 / 9^5 + z^3 / 27^5 = B ∧
      x^3 / 3^7 + y^3 / 9^7 + z^3 / 27^7 = C := by
  let w := fun i j k : ℝ => (C - (j+k)*B + j*k*A) / ((i-j)*(i-k))
  obtain ⟨x, hx⟩ := real_cube (3^3 * w (1/9) (1/81) (1/729))
  obtain ⟨y, hy⟩ := real_cube (9^3 * w (1/81) (1/9) (1/729))
  obtain ⟨z, hz⟩ := real_cube (27^3 * w (1/729) (1/9) (1/81))
  refine ⟨x, y, z, ?_, ?_, ?_⟩ <;>
    rw [hx, hy, hz] <;> norm_num [w] <;> ring

theorem simultaneous_calibration
    (c₂ t₂ t₄ t₆ s₂ s₄ s₆ J₂ J₄ : ℝ) (c₄ : ℝ → ℝ → ℝ → ℝ)
    (hs₂ : s₂ ≠ 0) (hs₄ : s₄ ≠ 0) (hs₆ : s₆ ≠ 0)
    (hJ₂ : 0 < J₂) (hJ₄ : 0 < J₄) (hc₄ : ∀ x y z, 0 < c₄ x y z) :
    ∃ x y z d e : ℝ,
      c₂ - 16/105 * J₂ * e * (3*d + e) = 0 ∧
      c₄ x y z - 16/231 * J₄ * e^2 = 0 ∧
      t₂ + s₂ * (x^3 / 3^3 + y^3 / 9^3 + z^3 / 27^3) = 0 ∧
      t₄ + s₄ * (x^3 / 3^5 + y^3 / 9^5 + z^3 / 27^5) = 0 ∧
      t₆ + s₆ * (x^3 / 3^7 + y^3 / 9^7 + z^3 / 27^7) = 0 := by
  obtain ⟨x, y, z, hx, hy, hz⟩ :=
    dilation_moments (-t₂/s₂) (-t₄/s₄) (-t₆/s₆)
  let e := Real.sqrt (231 * c₄ x y z / (16*J₄))
  have hp : 0 < 231 * c₄ x y z / (16*J₄) :=
    div_pos (mul_pos (by norm_num) (hc₄ x y z)) (mul_pos (by norm_num) hJ₄)
  have he : 0 < e := Real.sqrt_pos.mpr hp
  have he₂ : e^2 = 231 * c₄ x y z / (16*J₄) := Real.sq_sqrt hp.le
  refine ⟨x, y, z, (105*c₂/(16*J₂*e) - e)/3, e, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hJ₂.ne', he.ne'] <;> ring
  · rw [he₂]
    field_simp [hJ₄.ne'] <;> ring
  · rw [hx]
    field_simp [hs₂] <;> ring
  · rw [hy]
    field_simp [hs₄] <;> ring
  · rw [hz]
    field_simp [hs₆] <;> ring

end ShellJets

-- from e10/library/l01
namespace ShellMellin

noncomputable def op (c : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * deriv f r + c * f r

def CollarRegular (f : ℝ → ℝ) : Prop :=
  (∀ r ∈ uIcc (1 : ℝ) 2, DifferentiableAt ℝ f r) ∧
  ContinuousOn (deriv f) (uIcc (1 : ℝ) 2) ∧ f 1 = 0 ∧ f 2 = 0

theorem moment_step {f : ℝ → ℝ} (hf : CollarRegular f) (c : ℝ) (n : ℕ) :
    (∫ r in (1 : ℝ)..2, op c f r / r ^ n) =
      (c + (n : ℝ) - 1) * (∫ r in (1 : ℝ)..2, f r / r ^ n) := by
  obtain ⟨hd, cd, h₁, h₂⟩ := hf
  have hn (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) 2) : r ≠ 0 := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr
    exact (lt_of_lt_of_le zero_lt_one hr.1).ne'
  have cf : ContinuousOn f (uIcc (1 : ℝ) 2) :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have co : ContinuousOn (op c f) (uIcc (1 : ℝ) 2) :=
    (continuousOn_id.mul cd).add (continuousOn_const.mul cf)
  have cq : ContinuousOn (fun r => f r / r ^ n) (uIcc (1 : ℝ) 2) :=
    cf.div (continuousOn_id.pow n) (fun r hr => pow_ne_zero n (hn r hr))
  have ca : ContinuousOn (fun r => op c f r / r ^ n) (uIcc (1 : ℝ) 2) :=
    co.div (continuousOn_id.pow n) (fun r hr => pow_ne_zero n (hn r hr))
  have cb : ContinuousOn (fun r => (c + (n : ℝ) - 1) * (f r / r ^ n))
      (uIcc (1 : ℝ) 2) := continuousOn_const.mul cq
  have dF (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) 2) :
      HasDerivAt (fun x => x * f x / x ^ n)
        (op c f r / r ^ n - (c + (n : ℝ) - 1) * (f r / r ^ n)) r := by
    have H := ((hasDerivAt_id r).mul (hd r hr).hasDerivAt).div
      ((hasDerivAt_id r).pow n) (show (id r) ^ n ≠ 0 from pow_ne_zero n (hn r hr))
    convert H using 1 <;> first | rfl |
      (dsimp [op]; cases n <;> simp [pow_succ] <;> field_simp [hn r hr] <;> ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt dF
    (ca.intervalIntegrable.sub cb.intervalIntegrable)
  rw [intervalIntegral.integral_sub ca.intervalIntegrable cb.intervalIntegrable,
    intervalIntegral.integral_const_mul] at he
  simpa [h₁, h₂, sub_eq_zero] using he

theorem remote_moments_zero {f : ℝ → ℝ}
    (h₀ : CollarRegular f) (h₁ : CollarRegular (op (-12) f))
    (h₂ : CollarRegular (op (-8) (op (-12) f))) :
    ∀ n ∈ ({0, 9, 13} : Finset ℕ),
      (∫ r in (1 : ℝ)..2, op 1 (op (-8) (op (-12) f)) r / r ^ n) = 0 := by
  intro n hn
  rw [moment_step h₂ 1 n, moment_step h₁ (-8) n, moment_step h₀ (-12) n]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with h | h | h <;> subst n <;> norm_num

end ShellMellin

-- from e10/library/l02
namespace ShellGreen

theorem full_pressure_mode {a b t j : ℝ} {p v F : ℝ → ℝ}
    (ht : t ∈ Icc a b) (cF : ContinuousOn F (Icc a b))
    (dp : ∀ s ∈ Icc a b, HasDerivAt p (v s) s)
    (dv : ∀ s ∈ Icc a b, HasDerivAt v
      (j * (j + 1) * p s - v s - F s) s)
    (regular_inside : v a = j * p a)
    (decaying_outside : v b = -(j + 1) * p b) :
    (2*j + 1) * p t =
      (∫ s in a..t, Real.exp ((j+1)*s) * F s) / Real.exp ((j+1)*t) +
      (∫ s in t..b, Real.exp (-j*s) * F s) / Real.exp (-j*t) := by
  have de (k s : ℝ) :
      HasDerivAt (fun x : ℝ => Real.exp (k*x)) (Real.exp (k*s)*k) s := by
    have dk : HasDerivAt (fun x : ℝ => k*x) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    simpa [mul_comm] using dk.exp
  have left : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have right : uIcc t b ⊆ Icc a b := by
    rw [uIcc_of_le ht.2]
    exact Icc_subset_Icc ht.1 le_rfl
  have ci (k : ℝ) : Continuous (fun x : ℝ => Real.exp (k*x)) := by fun_prop
  have dL (s : ℝ) (hs : s ∈ uIcc a t) :
      HasDerivAt (fun x => Real.exp ((j+1)*x) * (j*p x - v x))
        (Real.exp ((j+1)*s) * F s) s := by
    convert (de (j+1) s).mul (((dp s (left hs)).const_mul j).sub (dv s (left hs)))
      using 1 <;> first | rfl | (simp only [Pi.sub_apply]; ring)
  have dR (s : ℝ) (hs : s ∈ uIcc t b) :
      HasDerivAt (fun x => Real.exp (-j*x) * (-(v x + (j+1)*p x)))
        (Real.exp (-j*s) * F s) s := by
    convert (de (-j) s).mul
      (((dv s (right hs)).add ((dp s (right hs)).const_mul (j+1))).neg)
      using 1 <;> first | rfl | (simp only [Pi.neg_apply, Pi.add_apply]; ring)
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt dL
    (((ci (j+1)).continuousOn.mul (cF.mono left)).intervalIntegrable)
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt dR
    (((ci (-j)).continuousOn.mul (cF.mono right)).intervalIntegrable)
  rw [hL, hR, regular_inside, decaying_outside]
  field_simp [(Real.exp_pos ((j+1)*t)).ne', (Real.exp_pos (-j*t)).ne'] <;> ring

end ShellGreen

section

open CircleCascade (X)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private theorem launch_trace_rank_one (l : X →ₗ[ℝ] ℝ) (w : X) :
    LinearMap.trace ℝ X (l.smulRight w) = l w :=
  LinearMap.trace_smulRight l w

private theorem launch_divR (A : X →L[ℝ] X)
    (hA : LinearMap.trace ℝ X A.toLinearMap = 0)
    {B C : X → ℝ} {x : X}
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C x) :
    divR (fun y => B y • A y - C y • y) x =
      fderiv ℝ B x (A x) - (fderiv ℝ C x x + 3 * C x) := by
  have trId : LinearMap.trace ℝ X (LinearMap.id : X →ₗ[ℝ] X) = 3 := by
    simp [LinearMap.trace_id, CircleCascade.X, finrank_euclideanSpace]
  have ha : HasFDerivAt (fun y : X => A y) A x := A.hasFDerivAt
  have hv := (hB.hasFDerivAt.smul ha).sub
    (hC.hasFDerivAt.smul (hasFDerivAt_id x))
  refine (congrArg (fun M : X →L[ℝ] X => LinearMap.trace ℝ X M.toLinearMap)
    hv.fderiv).trans ?_
  let rB := (fderiv ℝ B x).toLinearMap.smulRight (A x)
  let rC := (fderiv ℝ C x).toLinearMap.smulRight x
  change LinearMap.trace ℝ X
    ((B x • A.toLinearMap + rB) - (C x • LinearMap.id + rC)) = _
  simp only [rB, rC, map_sub, map_add, map_smul, launch_trace_rank_one, hA, trId,
    smul_eq_mul, mul_zero, zero_add]
  change (fderiv ℝ B x) (A x) - (C x * 3 + (fderiv ℝ C x) x) =
    (fderiv ℝ B x) (A x) - ((fderiv ℝ C x) x + 3 * C x)
  ring

private theorem launch_decay {u : X → X} (cu : ContDiff ℝ ∞ u)
    (hu : HasCompactSupport u) (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u x‖ ≤ C / (1 + ‖x‖) ^ K := by
  let f := iteratedFDeriv ℝ m u
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have cf : Continuous f := ContDiff.continuous_iteratedFDeriv hm cu
  have hf : HasCompactSupport f := hu.iteratedFDeriv m
  let weight := fun x : X => ‖f x‖ * (1 + ‖x‖) ^ K
  have cw : Continuous weight := by
    apply cf.norm.mul
    have base : Continuous (fun x : X => 1 + ‖x‖) := continuous_const.add continuous_norm
    exact base.rpow_const (fun x => Or.inl (ne_of_gt (by positivity)))
  obtain ⟨M, hM⟩ := ((show IsCompact (tsupport f) from hf).image cw).bddAbove
  refine ⟨max 0 M, fun x => ?_⟩
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) K)).2
  change weight x ≤ max 0 M
  by_cases hx : x ∈ tsupport f
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · have hz : f x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support f from hn))
    simpa only [weight, hz, norm_zero, zero_mul] using (le_max_left (0 : ℝ) M)

theorem compact_affine_launch
    (A : X →L[ℝ] X) (hA : LinearMap.trace ℝ X A.toLinearMap = 0) :
    let b := fun s : ℝ => Real.smoothTransition (2 - s)
    let d := deriv b
    let S := fun x : X => Inner.inner ℝ x x
    let Q := fun x : X => Inner.inner ℝ x (A x)
    let B := fun x : X => b (S x) + (2 / 3 : ℝ) * S x * d (S x)
    let C := fun x : X => (2 / 3 : ℝ) * Q x * d (S x)
    let u := fun x : X => B x • A x - C x • x
    AdmissibleInit u ∧ (∀ x, ‖x‖ < 1 → u x = A x) ∧
      (∀ x, 2 < ‖x‖ → u x = 0) := by
  intro b d S Q B C u
  have cb : ContDiff ℝ ∞ b := by
    dsimp only [b]
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have cd : ContDiff ℝ ∞ d := by
    dsimp only [d]
    first | exact cb.deriv (by simp) | exact cb.deriv | fun_prop
  have innerSmooth (g : X → X) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun x : X => Inner.inner ℝ x (g x)) := by
    have hi : ContDiff ℝ ∞ (id : X → X) := contDiff_id
    exact ContDiff.inner ℝ hi hg
  have cS : ContDiff ℝ ∞ S := innerSmooth id contDiff_id
  have cQ : ContDiff ℝ ∞ Q := innerSmooth A A.contDiff
  have cB : ContDiff ℝ ∞ B :=
    (cb.comp cS).add ((contDiff_const.mul cS).mul (cd.comp cS))
  have cC : ContDiff ℝ ∞ C := (contDiff_const.mul cQ).mul (cd.comp cS)
  have cu : ContDiff ℝ ∞ u := (cB.smul A.contDiff).sub (cC.smul contDiff_id)
  have flat {s c : ℝ} (h : b =ᶠ[nhds s] fun _ => c) : b s = c ∧ d s = 0 := by
    refine ⟨h.eq_of_nhds, ?_⟩
    simpa only [d, deriv_const] using h.deriv_eq
  have inside (x : X) (hx : ‖x‖ < 1) : u x = A x := by
    have hs : S x < 1 := by
      rw [show S x = ‖x‖ ^ 2 from real_inner_self_eq_norm_sq x]
      nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < 1 + ‖x‖ by positivity)]
    have hb : b =ᶠ[nhds (S x)] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with s h
      exact Real.smoothTransition.one_of_one_le (by linarith only [show s < 1 from h])
    obtain ⟨h₁, h₂⟩ := flat hb
    simp [u, B, C, h₁, h₂]
  have exterior (x : X) (hx : 2 < ‖x‖) : u x = 0 := by
    have hs : 2 < S x := by
      rw [show S x = ‖x‖ ^ 2 from real_inner_self_eq_norm_sq x]
      nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < ‖x‖ + 2 by positivity)]
    have hb : b =ᶠ[nhds (S x)] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with s h
      exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (show 2 < s from h).le)
    obtain ⟨h₁, h₂⟩ := flat hb
    simp [u, B, C, h₁, h₂]
  have compact_u : HasCompactSupport u := by
    change IsCompact (closure (Function.support u))
    apply (isCompact_closedBall (0 : X) 2).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    have h : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, not_le] using hn
    exact hx (exterior x h)
  refine ⟨⟨cu, ?_, launch_decay cu compact_u⟩, inside, exterior⟩
  intro x
  have DB := cB.differentiable (by simp)
  have DC := cC.differentiable (by simp)
  change divR (fun y => B y • A y - C y • y) x = 0
  rw [launch_divR A hA (DB x) (DC x)]
  have path (w : X) : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
  have along (f : X → ℝ) (hf : DifferentiableAt ℝ f x) (w : X) :
      HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f x w) 0 := by
    let k := fun t : ℝ => x + t • w
    have hk : k 0 = x := by simp [k]
    have hfk : HasFDerivAt f (fderiv ℝ f x) (k 0) := by
      rw [hk]
      exact hf.hasFDerivAt
    exact hfk.comp_hasDerivAt 0 (show HasDerivAt k w 0 from path w)
  have ds (w : X) : HasDerivAt (fun t : ℝ => S (x + t • w))
      (2 * Inner.inner ℝ x w) 0 := by
    simpa only [S, zero_smul, add_zero, real_inner_comm w x, two_mul] using
      HasDerivAt.inner ℝ (path w) (path w)
  have dq : HasDerivAt (fun t : ℝ => Q (x + t • x)) (2 * Q x) 0 := by
    have ha : HasDerivAt (fun t : ℝ => A (x + t • x)) (A x) 0 :=
      A.hasFDerivAt.comp_hasDerivAt 0 (path x)
    simpa only [Q, zero_smul, add_zero, two_mul] using HasDerivAt.inner ℝ (path x) ha
  have chain (f : ℝ → ℝ) (hf : Differentiable ℝ f) (w : X) :
      HasDerivAt (fun t : ℝ => f (S (x + t • w)))
        (deriv f (S x) * (2 * Inner.inner ℝ x w)) 0 := by
    let k := fun t : ℝ => S (x + t • w)
    have hk : k 0 = S x := by simp [k]
    have hfk : HasDerivAt f (deriv f (S x)) (k 0) := by
      rw [hk]
      exact (hf (S x)).hasDerivAt
    exact hfk.comp 0 (show HasDerivAt k (2 * Inner.inner ℝ x w) 0 from ds w)
  have db := cb.differentiable (by simp)
  have dd := cd.differentiable (by simp)
  have eb := (along B (DB x) (A x)).unique
    ((chain b db (A x)).add
      (((ds (A x)).const_mul (2 / 3 : ℝ)).mul (chain d dd (A x))))
  have ec := (along C (DC x) x).unique
    ((dq.const_mul (2 / 3 : ℝ)).mul (chain d dd x))
  rw [eb, ec]
  simp only [C, Q, S, d, zero_smul, add_zero]
  ring

theorem compact_spinning_strain_launch :
    ∃ u : X → X, AdmissibleInit u ∧ (∀ x, 2 < ‖x‖ → u x = 0) ∧
      ∀ x, ‖x‖ < 1 →
        u x 0 = -(x 0 / 2) - x 1 ∧ u x 1 = x 0 - x 1 / 2 ∧
        u x 2 = x 2 ∧ CircleCascade.axial x (u x) = (x 0)^2 + (x 1)^2 := by
  let c₀ : X := WithLp.toLp 2 ![-(1/2 : ℝ), 1, 0]
  let c₁ : X := WithLp.toLp 2 ![(-1 : ℝ), -(1/2), 0]
  let c₂ : X := WithLp.toLp 2 ![(0 : ℝ), 0, 1]
  let pr (i : Fin 3) : X →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  let A : X →L[ℝ] X := (pr 0).smulRight c₀ + (pr 1).smulRight c₁ + (pr 2).smulRight c₂
  have tr : LinearMap.trace ℝ X A.toLinearMap = 0 := by
    change LinearMap.trace ℝ X
      ((pr 0).toLinearMap.smulRight c₀ + (pr 1).toLinearMap.smulRight c₁ +
        (pr 2).toLinearMap.smulRight c₂) = 0
    simp only [map_add, launch_trace_rank_one]
    change -(1/2 : ℝ) + -(1/2) + 1 = 0
    norm_num
  have localized : ∃ u : X → X, AdmissibleInit u ∧ (∀ x, 2 < ‖x‖ → u x = 0) ∧
      ∀ x, ‖x‖ < 1 → u x = A x := by
    obtain ⟨hu, core, exterior⟩ := compact_affine_launch A tr
    exact ⟨_, hu, exterior, core⟩
  obtain ⟨u, hu, exterior, core⟩ := localized
  refine ⟨u, hu, exterior, fun x hx => ?_⟩
  rw [core x hx]
  have h₀ : A x 0 = -(x 0 / 2) - x 1 := by
    change x 0 * -(1/2 : ℝ) + x 1 * (-1) + x 2 * 0 = _
    ring
  have h₁ : A x 1 = x 0 - x 1 / 2 := by
    change x 0 * 1 + x 1 * -(1/2 : ℝ) + x 2 * 0 = _
    ring
  have h₂ : A x 2 = x 2 := by
    change x 0 * 0 + x 1 * 0 + x 2 * 1 = _
    ring
  refine ⟨h₀, h₁, h₂, ?_⟩
  unfold CircleCascade.axial
  rw [h₀, h₁]
  ring

theorem spinning_strain_material_work
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X}
    (cx : ContinuousOn x (Icc 0 1))
    (hx : ∀ t ∈ Ioo 0 1, HasDerivAt x (v (x t) t) t)
    (launch₀ : u₀ (x 0) 0 = -(x 0 0 / 2) - x 0 1)
    (launch₁ : u₀ (x 0) 1 = x 0 0 - x 0 1 / 2) (k : ℝ) :
    let w := fun t => v (x t) t
    let a := fun t => -gradient (p · t) (x t)
    let work := fun t : ℝ =>
      2 * (1 - t) * ((w t 0)^2 + (w t 1)^2 + x t 0 * a t 0 + x t 1 * a t 1) -
        2 * k * CircleCascade.axial (x t) (a t)
    IntervalIntegrable work volume 0 1 →
      (∫ t in (0 : ℝ)..1, work t) + k^2 * ((w 1 0)^2 + (w 1 1)^2) =
        2 * k * ((x 0 0)^2 + (x 0 1)^2) +
          (x 1 0 - k * w 1 1)^2 + (x 1 1 + k * w 1 0)^2 := by
  intro w a work hi
  let F := fun t : ℝ =>
    ((x t 0)^2 + (x t 1)^2) + 2 * (1 - t) * (x t 0 * w t 0 + x t 1 * w t 1) -
      2 * k * CircleCascade.axial (x t) (w t)
  let path := fun t : ℝ => (x t, t)
  have cp : ContinuousOn path (Icc 0 1) := cx.prodMk continuousOn_id
  have mp : MapsTo path (Icc 0 1) (univ ×ˢ Ici 0) := fun _ h => ⟨mem_univ _, h.1⟩
  have cw : ContinuousOn w (Icc 0 1) := hs.v_smooth.continuousOn.comp cp mp
  have cc {f : ℝ → X} (cf : ContinuousOn f (Icc 0 1)) (i : Fin 3) :
      ContinuousOn (fun t => f t i) (Icc 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn cf
  have cF : ContinuousOn F (Icc 0 1) := by
    have cq := ((cc cx 0).pow 2).add ((cc cx 1).pow 2)
    have cr := ((cc cx 0).mul (cc cw 0)).add ((cc cx 1).mul (cc cw 1))
    have cL := ((cc cx 0).mul (cc cw 1)).sub ((cc cx 1).mul (cc cw 0))
    have cm : ContinuousOn (fun t : ℝ => 2 * (1 - t)) (Icc 0 1) :=
      continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
    exact (cq.add (cm.mul cr)).sub (continuousOn_const.mul cL)
  have dF (s : ℝ) (ht : s ∈ Ioo 0 1) : HasDerivAt F (work s) s := by
    have hw : HasDerivAt w (a s) s := CircleCascade.material_acceleration hs ht.1 (hx s ht)
    have coord {f : ℝ → X} {z : X} (hd : HasDerivAt f z s) (i : Fin 3) :
        HasDerivAt (fun t => f t i) (z i) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hd
    have dx (i : Fin 3) : HasDerivAt (fun t => x t i) (w s i) s := coord (hx s ht) i
    have dw (i : Fin 3) := coord hw i
    have dq := ((dx 0).pow 2).add ((dx 1).pow 2)
    have dr := ((dx 0).mul (dw 0)).add ((dx 1).mul (dw 1))
    have dl : HasDerivAt (fun t => CircleCascade.axial (x t) (w t))
        (CircleCascade.axial (x s) (a s)) s :=
      CircleCascade.material_angular_momentum hs ht.1 (hx s ht)
    have dc : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) s := by
      convert (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (2 : ℝ))
        using 1 <;> first | rfl | norm_num
    convert (dq.add (dc.mul dr)).sub (dl.const_mul (2 * k)) using 1 <;>
      first | rfl | (dsimp [work] <;> ring)
  have hr (s : ℝ) (ht : s ∈ Ioo 0 1) : HasDerivWithinAt F (work s) (Ioi s) s :=
    (dF s ht).hasDerivWithinAt
  have he : (∫ t in (0 : ℝ)..1, work t) = F 1 - F 0 := by
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one cF hr hi
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cF dF hi
    | apply intervalIntegral.integral_eq_sub_of_hasDeriv_right <;>
        first | exact hi | simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using cF
              | simpa using hr
    | exact?
  have w₀ : w 0 0 = -(x 0 0 / 2) - x 0 1 :=
    (congrArg (fun y : X => y 0) (hs.init (x 0))).trans launch₀
  have w₁ : w 0 1 = x 0 0 - x 0 1 / 2 :=
    (congrArg (fun y : X => y 1) (hs.init (x 0))).trans launch₁
  rw [he]
  simp only [F, CircleCascade.axial, w₀, w₁]
  ring

end



end Problem
