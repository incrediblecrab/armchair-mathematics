REPORT:

Neither `answer_P` nor `answer_notP` is proved. The radius-halving argument does give the proposed obstruction, **without requiring particles to cross at the same time**. For a jointly continuous, volume-preserving material flow on a classical strip \([0,T]\), with zero axial pressure torque and kinetic energy bounded by \(E\), let
\[
H_j(T)=\{a:\exists s\in[0,T],\;2^jR(a,s)\le R(a,0)\},\qquad
M_j(T)=\int_{H_j(T)}|\Gamma_0(a)|\,da,\qquad j\ge1.
\]
Then
\[
\boxed{2\log 2\sum_{j=1}^{\infty} M_j(T)\le ET.}
\]
The flow and torque conditions are hypotheses; no such flow chart was constructed from `AdmissibleInit`.

**Proof.** Fix a label with \(g=\Gamma_0(a)\ne0\). Zero torque conserves \(g=X_1v_2-X_2v_1\), so \(R=\sqrt{X_1^2+X_2^2}>0\). Differentiating gives \(\dot R=(X_1v_1+X_2v_2)/R\). Expanding the squares yields
\[
2|g|\,|\partial_t\log R|
\le \dot R^2+(g/R)^2
= v_1^2+v_2^2\le |v|^2 .
\]
If \(a\in H_j(T)\), integrate up to any witnessing time \(s\). The log-radius drop is at least \(j\log 2\), so the action \(W(a)=\int_0^T |v(X(a,t),t)|^2\,dt\) is at least \(2|g|j\log 2\), even if the radius increased during part of the interval. For a finite cap \(m\), take the largest hit index \(j\le m\). The number of hits under the cap is at most \(j\), so their **total** charge is at most \(W(a)\). No charge is assigned when \(g=0\).

Each hit set is closed: it is the projection of a closed subset of label space times the compact interval \([0,T]\). Thus one can integrate the capped inequality and remove the cap by monotone convergence. Tonelli and volume preservation give \(\int W(a)\,da=\int_0^T\int |v(x,t)|^2\,dx\,dt\le ET\).

The same estimate holds analytically for hits **strictly before** a finite \(T\), if the hypotheses hold on every compact substrip with the same \(E\): along \(T_n\uparrow T\), each hit set increases to its preterminal counterpart, so monotone convergence applies to the weighted volumes and their sum. The Lean attempt at this last extension did **not** compile: turn 7 used the unknown identifier `mul_le_mul_left'` for the step \(E T_n\le E T\) in `ENNReal`. The closed-strip estimate does not depend on that attempt.

**What this excludes.** The sets are nested, so \((j-\lfloor j/2\rfloor)M_j\le\sum_{k=\lfloor j/2\rfloor+1}^{j}M_k\to0\). Thus \(M_j=o(1/j)\), and the labels completing every halving have zero \(|\Gamma_0|\,da\)-measure. This is useful for testing a proposed cascade, but it does not force any crossing from admissible data. A cascade on successively smaller sets with summable weighted volumes is consistent with the estimate, and the estimate gives no velocity-derivative bound for continuation.

**Lean text.** The following are the closed-strip and Euler-kinematics lemmas from turns 5 and 6; both blocks compiled with no `sorry`. `hits r T j` uses index `j+1` in the notation above.

```lean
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
```
