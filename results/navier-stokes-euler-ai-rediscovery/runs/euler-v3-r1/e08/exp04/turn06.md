```lean
namespace HalvingAction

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
