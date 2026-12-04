```lean
/-- If the initial tangent to the powered squared radius reaches zero by `T`,
the pressure falls below the stated threshold while the particle is still
moving inward. No radial crossing or pressure integrability is assumed. -/
theorem EulerGlobalSol.inward_pressure_deficit_before_deadline
    {u₀ : CircleCascade.X → CircleCascade.X}
    {v : CircleCascade.X → ℝ → CircleCascade.X}
    {p : CircleCascade.X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → CircleCascade.X} {T k : ℝ}
    (hT : 0 < T) (hk : 0 < k) (cx : ContinuousOn x (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (v (x t) t) t)
    (hp : ∀ t ∈ Ioo 0 T, CircleCascade.axial (x t) (-gradient (p · t) (x t)) = 0)
    (hg : CircleCascade.axial (x 0) (u₀ (x 0)) ≠ 0) :
    let Q := fun t : ℝ => (x t 0) ^ 2 + (x t 1) ^ 2
    let D := fun t : ℝ => x t 0 * v (x t) t 0 + x t 1 * v (x t) t 1
    let H := fun t : ℝ => Q t *
      (x t 0 * gradient (p · t) (x t) 0 + x t 1 * gradient (p · t) (x t) 1)
    let g := CircleCascade.axial (x 0) (u₀ (x 0))
    Q 0 + 2 * k * T * D 0 ≤ 0 →
      ∃ c ∈ Ioo 0 T, (∀ t ∈ Icc 0 c, D t < 0) ∧
        H c < g ^ 2 + (2 * k - 1) * D c ^ 2 := by
  let w := fun t : ℝ => v (x t) t
  let P' := fun t : ℝ => gradient (p · t) (x t)
  let G := CircleCascade.axial (x 0) (u₀ (x 0))
  let Q : ℝ → ℝ := fun t => (x t 0) ^ 2 + (x t 1) ^ 2
  let D : ℝ → ℝ := fun t => x t 0 * w t 0 + x t 1 * w t 1
  let S : ℝ → ℝ := fun t => x t 0 * P' t 0 + x t 1 * P' t 1
  let B : ℝ → ℝ := fun t => w t 0 ^ 2 + w t 1 ^ 2 - S t
  let F : ℝ → ℝ := fun t => Q t ^ k
  let J : ℝ → ℝ := fun t => 2 * k * (Q t ^ (k - 1) * D t)
  let A : ℝ → ℝ := fun t =>
    2 * k * Q t ^ (k - 2) * (G ^ 2 + (2 * k - 1) * D t ^ 2 - Q t * S t)
  change Q 0 + 2 * k * T * D 0 ≤ 0 →
    ∃ c ∈ Ioo 0 T, (∀ t ∈ Icc 0 c, D t < 0) ∧
      Q c * S c < G ^ 2 + (2 * k - 1) * D c ^ 2
  intro hdeadline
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
  have cw : ContinuousOn w (Icc 0 T) :=
    hs.v_smooth.continuousOn.comp (cx.prodMk continuousOn_id)
      (fun t ht => ⟨mem_univ _, ht.1⟩)
  have cc {f : ℝ → CircleCascade.X} (hf : ContinuousOn f (Icc 0 T)) (i : Fin 3) :
      ContinuousOn (fun s => f s i) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hf
  have cQ : ContinuousOn Q (Icc 0 T) := ((cc cx 0).pow 2).add ((cc cx 1).pow 2)
  have cD : ContinuousOn D (Icc 0 T) :=
    ((cc cx 0).mul (cc cw 0)).add ((cc cx 1).mul (cc cw 1))
  have coord {f : ℝ → CircleCascade.X} {b : CircleCascade.X} {t : ℝ}
      (hf : HasDerivAt f b t) (i : Fin 3) : HasDerivAt (fun s => f s i) (b i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
  have dQ (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt Q (2 * D t) t := by
    convert ((coord (hx t ht) 0).pow 2).add ((coord (hx t ht) 1).pow 2) using 1 <;>
      dsimp [Q, D, w] <;> ring
  have dD (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt D (B t) t := by
    have hw : HasDerivAt w (-P' t) t := CircleCascade.material_acceleration hs ht.1 (hx t ht)
    have dx (i : Fin 3) : HasDerivAt (fun s => x s i) (w t i) t := coord (hx t ht) i
    have dw (i : Fin 3) : HasDerivAt (fun s => w s i) (-(P' t i)) t := coord hw i
    convert ((dx 0).mul (dw 0)).add ((dx 1).mul (dw 1)) using 1 <;>
      dsimp [D, B, S] <;> ring
  have scalarPow (z b : ℝ) (hz : 0 < z) :
      HasDerivAt (fun s : ℝ => s ^ b) (b * z ^ (b - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have cpow (b : ℝ) : ContinuousOn (fun t => Q t ^ b) (Icc 0 T) := by
    intro t ht
    exact (scalarPow (Q t) b (hQ t ht)).continuousAt.comp_continuousWithinAt (cQ t ht)
  have dpow (b t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => Q s ^ b) (b * Q t ^ (b - 1) * (2 * D t)) t := by
    convert (scalarPow (Q t) b (hQ t ⟨ht.1.le, ht.2.le⟩)).comp t (dQ t ht) using 1 <;>
      first | rfl | ring
  have dF (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (J t) t := by
    have d := dpow k t ht
    change HasDerivAt F _ t at d
    convert d using 1
    dsimp only [J]
    ring
  have dJ (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt J (A t) t := by
    have hcc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hbr : G ^ 2 + (2 * k - 1) * D t ^ 2 - Q t * S t =
        2 * (k - 1) * D t ^ 2 + Q t * B t := by
      rw [← hL t hcc]
      dsimp only [CircleCascade.axial, Q, D, B]
      ring
    have shift : Q t ^ (k - 1) = Q t ^ (k - 2) * Q t := by
      simpa only [show k - 2 + 1 = k - 1 by ring, Real.rpow_one] using
        Real.rpow_add (hQ t hcc) (k - 2) 1
    have d := ((dpow (k - 1) t ht).mul (dD t ht)).const_mul (2 * k)
    change HasDerivAt J _ t at d
    convert d using 1
    dsimp only [A]
    rw [hbr, shift, show k - 1 - 1 = k - 2 by ring]
    ring
  have cJ : ContinuousOn J (Icc 0 T) := continuousOn_const.mul ((cpow (k - 1)).mul cD)
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hline : F 0 + T * J 0 ≤ 0 := by
    change Q 0 ^ k + T * (2 * k * (Q 0 ^ (k - 1) * D 0)) ≤ 0
    have shift : Q 0 ^ k = Q 0 ^ (k - 1) * Q 0 := by
      simpa only [sub_add_cancel, Real.rpow_one] using Real.rpow_add (hQ 0 h00) (k - 1) 1
    rw [shift]
    calc
      _ = Q 0 ^ (k - 1) * (Q 0 + 2 * k * T * D 0) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos (hQ 0 h00) _).le hdeadline
  have hj₀ : J 0 < 0 := by
    by_contra! h
    exact hline.not_gt (add_pos_of_pos_of_nonneg
      (Real.rpow_pos_of_pos (hQ 0 h00) k) (mul_nonneg hT.le h))
  obtain ⟨s, hst, hsl⟩ := exists_hasDerivAt_eq_slope F J hT (cpow k) dF
  have hjs : J 0 < J s := by
    rw [hsl, sub_zero, lt_div_iff₀ hT]
    have hFT : 0 < F T := Real.rpow_pos_of_pos (hQ T hTT) k
    nlinarith only [hFT, hline]
  -- Stop at the first time J reaches a level strictly between J(0) and min(0,J(s)).
  let l := (J 0 + min 0 (J s)) / 2
  have hm : J 0 < min 0 (J s) := lt_min hj₀ hjs
  have hl₀ : J 0 < l := by dsimp only [l]; linarith only [hm]
  have hlm : l < min 0 (J s) := by dsimp only [l]; linarith only [hm]
  let E : Set (Icc (0 : ℝ) s) := {q | l ≤ J q.1}
  have cJs : ContinuousOn J (Icc 0 s) :=
    cJ.mono (fun _ hz => ⟨hz.1, hz.2.trans hst.2.le⟩)
  have cJsub : Continuous (fun q : Icc (0 : ℝ) s => J q.1) :=
    continuousOn_iff_continuous_restrict.mp cJs
  have hEc : IsClosed E := isClosed_le continuous_const cJsub
  have hEn : E.Nonempty :=
    ⟨⟨s, hst.1.le, le_rfl⟩, hlm.le.trans (min_le_right _ _)⟩
  obtain ⟨b, hbE, hbmin⟩ := hEc.isCompact.exists_isMinOn hEn
    (continuous_subtype_val.continuousOn : ContinuousOn (fun q : Icc (0 : ℝ) s => q.1) E)
  have hlb : l ≤ J b.1 := hbE
  have hbpos : 0 < b.1 := by
    rcases eq_or_lt_of_le b.property.1 with h | h
    · rw [← h] at hlb
      exact False.elim (hl₀.not_ge hlb)
    · exact h
  have hbT : b.1 ≤ T := b.property.2.trans hst.2.le
  obtain ⟨c, hcb, hsc⟩ := exists_hasDerivAt_eq_slope J A hbpos
    (cJ.mono (fun _ hz => ⟨hz.1, hz.2.trans hbT⟩))
    (fun t ht => dJ t ⟨ht.1, ht.2.trans_le hbT⟩)
  have hcT : c ∈ Ioo 0 T := ⟨hcb.1, hcb.2.trans_le hbT⟩
  have hacc : 0 < A c := by
    rw [hsc, sub_zero]
    exact div_pos (sub_pos.mpr (hl₀.trans_le hlb)) hbpos
  refine ⟨c, hcT, ?_, ?_⟩
  · intro t ht
    have htb : t < b.1 := ht.2.trans_lt hcb.2
    let q : Icc (0 : ℝ) s := ⟨t, ht.1, htb.le.trans b.property.2⟩
    have hlt : J t < l := by
      by_contra! hh
      have hq : q ∈ E := hh
      have hmin : b.1 ≤ q.1 := by
        first
        | exact (isMinOn_iff.mp hbmin) q hq
        | exact hbmin q hq
        | exact hbmin hq
      exact htb.not_ge hmin
    have hjt : J t < 0 := hlt.trans (hlm.trans_le (min_le_left _ _))
    by_contra! hd
    exact hjt.not_ge (mul_nonneg (mul_nonneg (by norm_num) hk.le)
      (mul_nonneg (Real.rpow_pos_of_pos (hQ t ⟨ht.1, htb.le.trans hbT⟩) (k - 1)).le hd))
  · by_contra! hbad
    exact hacc.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) hk.le)
        (Real.rpow_pos_of_pos (hQ c ⟨hcT.1.le, hcT.2.le⟩) (k - 2)).le)
      (sub_nonpos.mpr hbad))
```
