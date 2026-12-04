```lean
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
```
