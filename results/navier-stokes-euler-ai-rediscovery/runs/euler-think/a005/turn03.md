```lean
/-- An exact signed pressure budget up to an arbitrary deadline, with no
halving or monotonicity assumption. `Q` is the squared cylindrical radius.
For `0 < k < 1/2` the pressure threshold is below `g²` wherever `D ≠ 0`. -/
theorem EulerGlobalSol.power_radius_pressure_budget
    {u₀ : CircleCascade.X → CircleCascade.X}
    {v : CircleCascade.X → ℝ → CircleCascade.X}
    {p : CircleCascade.X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → CircleCascade.X} {T : ℝ}
    (hT : 0 < T) (cx : ContinuousOn x (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (v (x t) t) t)
    (hp : ∀ t ∈ Ioo 0 T, CircleCascade.axial (x t) (-gradient (p · t) (x t)) = 0)
    (hg : CircleCascade.axial (x 0) (u₀ (x 0)) ≠ 0) (k : ℝ) :
    let Q := fun t : ℝ => (x t 0) ^ 2 + (x t 1) ^ 2
    let D := fun t : ℝ => x t 0 * v (x t) t 0 + x t 1 * v (x t) t 1
    let H := fun t : ℝ => Q t *
      (x t 0 * gradient (p · t) (x t) 0 + x t 1 * gradient (p · t) (x t) 1)
    let g := CircleCascade.axial (x 0) (u₀ (x 0))
    let A := fun t : ℝ =>
      2 * k * Q t ^ (k - 2) * (g ^ 2 + (2 * k - 1) * D t ^ 2 - H t)
    IntervalIntegrable (fun t => (T - t) * A t) volume 0 T →
      (∫ t in 0..T, (T - t) * A t) =
        Q T ^ k - Q 0 ^ k - T * (2 * k * (Q 0 ^ (k - 1) * D 0)) := by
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
  change IntervalIntegrable (fun t => (T - t) * A t) volume 0 T →
    (∫ t in 0..T, (T - t) * A t) = F T - F 0 - T * J 0
  intro hi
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
    have hk : k - 2 + 1 = k - 1 := by ring
    have shift : Q t ^ (k - 1) = Q t ^ (k - 2) * Q t := by
      simpa only [hk, Real.rpow_one] using Real.rpow_add (hQ t hcc) (k - 2) 1
    have d := ((dpow (k - 1) t ht).mul (dD t ht)).const_mul (2 * k)
    change HasDerivAt J _ t at d
    convert d using 1
    dsimp only [A]
    rw [hbr, shift, show k - 1 - 1 = k - 2 by ring]
    ring
  let Y : ℝ → ℝ := fun t => F t + (T - t) * J t
  have cJ : ContinuousOn J (Icc 0 T) := continuousOn_const.mul ((cpow (k - 1)).mul cD)
  have cY : ContinuousOn Y (Icc 0 T) :=
    (cpow k).add ((continuousOn_const.sub continuousOn_id).mul cJ)
  have dY (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt Y ((T - t) * A t) t := by
    have d := (dF t ht).add (((hasDerivAt_const t T).sub (hasDerivAt_id t)).mul (dJ t ht))
    change HasDerivAt Y _ t at d
    convert d using 1 <;> dsimp <;> ring
  have he : (∫ t in 0..T, (T - t) * A t) = Y T - Y 0 := by
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le cY dY hi
    | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le cY
        (fun t ht => (dY t ht).hasDerivWithinAt) hi
  rw [he]
  simp only [Y, sub_self, zero_mul, add_zero, sub_zero]
  ring
```
