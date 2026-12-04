```lean
namespace CircleCascade

theorem torque_free_inward_pressure_sample
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {T a : ℝ}
    (hT : 0 < T) (ha : 0 < a)
    (cx : ContinuousOn x (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (v (x t) t) t)
    (hp : ∀ t ∈ Ioo 0 T, axial (x t) (-gradient (p · t) (x t)) = 0)
    (hG : axial (x 0) (u₀ (x 0)) ≠ 0)
    (deadline : (x 0 0) ^ 2 + (x 0 1) ^ 2 +
      a * T * (x 0 0 * u₀ (x 0) 0 + x 0 1 * u₀ (x 0) 1) ≤ 0) :
    ∃ t ∈ Ioo 0 T,
      let y := x t
      let w := v y t
      let g := gradient (p · t) y
      let d := y 0 * w 0 + y 1 * w 1
      d < 0 ∧
        (y 0 ^ 2 + y 1 ^ 2) * (y 0 * g 0 + y 1 * g 1) <
          axial (x 0) (u₀ (x 0)) ^ 2 + (a - 1) * d ^ 2 := by
  let w (t : ℝ) := v (x t) t
  let g (t : ℝ) := gradient (p · t) (x t)
  let S (t : ℝ) := (x t 0) ^ 2 + (x t 1) ^ 2
  let D (t : ℝ) := x t 0 * w t 0 + x t 1 * w t 1
  let A (t : ℝ) := (w t 0) ^ 2 + (w t 1) ^ 2 -
    (x t 0 * g t 0 + x t 1 * g t 1)
  have moment (t : ℝ) (ht : t ∈ Icc 0 T) :
      axial (x t) (w t) = axial (x 0) (u₀ (x 0)) := by
    rcases lt_or_eq_of_le ht.1 with h | h
    · apply torque_free_endpoint hs h
      · exact cx.mono (fun s hst => ⟨hst.1, hst.2.trans ht.2⟩)
      · exact fun s hst => hx s ⟨hst.1, hst.2.trans_le ht.2⟩
      · exact fun s hst => hp s ⟨hst.1, hst.2.trans_le ht.2⟩
    · subst t
      simp only [w, hs.init]
  have sPos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < S t := by
    by_cases h : x t 0 = 0
    · have h' : x t 1 ≠ 0 := by
        intro hz
        apply hG
        rw [← moment t ht]
        simp [axial, h, hz]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have cw : ContinuousOn w (Icc 0 T) :=
    hs.v_smooth.continuousOn.comp (cx.prodMk continuousOn_id)
      (fun s h => ⟨mem_univ _, h.1⟩)
  have cc {q : ℝ → X} (cq : ContinuousOn q (Icc 0 T)) (i : Fin 3) :
      ContinuousOn (fun t => q t i) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn cq
  have cS : ContinuousOn S (Icc 0 T) := ((cc cx 0).pow 2).add ((cc cx 1).pow 2)
  have cD : ContinuousOn D (Icc 0 T) :=
    ((cc cx 0).mul (cc cw 0)).add ((cc cx 1).mul (cc cw 1))
  have hd : S 0 + a * T * D 0 ≤ 0 := by
    simpa only [S, D, w, hs.init] using deadline
  have d0 : D 0 < 0 := by
    by_contra! hn
    linarith only [hd, sPos 0 ⟨le_rfl, hT.le⟩, mul_nonneg (mul_pos ha hT).le hn]

  -- Stop at the first non-inward time, or at T if there is none.
  let K : Set (Icc (0 : ℝ) T) := {s | (s : ℝ) = T ∨ 0 ≤ D s}
  have cDr : Continuous (fun s : Icc (0 : ℝ) T => D s) :=
    continuousOn_iff_continuous_restrict.mp cD
  have hK : IsClosed K :=
    (isClosed_eq continuous_subtype_val continuous_const).union
      (isClosed_le continuous_const cDr)
  have hnK : K.Nonempty := ⟨⟨T, hT.le, le_rfl⟩, Or.inl rfl⟩
  obtain ⟨b, hb, hmin⟩ := hK.isCompact.exists_isMinOn hnK
    (continuous_subtype_val.continuousOn :
      ContinuousOn (fun s : Icc (0 : ℝ) T => (s : ℝ)) K)
  have bcase : (b : ℝ) = T ∨ 0 ≤ D b := hb
  have bpos : 0 < (b : ℝ) := by
    by_contra! hn
    have he := le_antisymm hn b.property.1
    rcases bcase with h | h
    · exact hT.ne (he.symm.trans h)
    · rw [he] at h
      exact (not_le_of_gt d0) h
  have inward {t : ℝ} (ht : t ∈ Ioo 0 (b : ℝ)) : D t < 0 := by
    by_contra! hn
    let j : Icc (0 : ℝ) T := ⟨t, ht.1.le, ht.2.le.trans b.property.2⟩
    have hj : j ∈ K := Or.inr hn
    have hbt : (b : ℝ) ≤ (j : ℝ) := by
      first | exact hmin hj | exact hmin j hj | exact hmin.le_of_mem hj
            | exact (isMinOn_iff.mp hmin) j hj
    exact (not_le_of_gt ht.2) hbt

  -- F is the extrapolated tangent value at T for the powered radius S^(a/2).
  let M (t : ℝ) := Real.exp ((a / 2 - 1) * Real.log (S t))
  let F (t : ℝ) := M t * (S t + a * (T - t) * D t)
  let L (t : ℝ) := (a - 2) * (D t) ^ 2 + S t * A t
  have cM : ContinuousOn M (Icc 0 T) :=
    (continuousOn_const.mul (cS.log (fun t ht => (sPos t ht).ne'))).exp
  have cF : ContinuousOn F (Icc 0 T) :=
    cM.mul (cS.add ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul cD))
  have F0 : F 0 ≤ 0 := by
    change M 0 * (S 0 + a * (T - 0) * D 0) ≤ 0
    rw [sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hd
  have Fb : 0 < F b := by
    apply mul_pos (Real.exp_pos _)
    rcases bcase with he | hn
    · have hz : T - (b : ℝ) = 0 := sub_eq_zero.mpr he.symm
      simpa only [hz, mul_zero, zero_mul, add_zero] using sPos _ b.property
    · exact add_pos_of_pos_of_nonneg (sPos _ b.property)
        (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr b.property.2)) hn)
  have coord {q : ℝ → X} {z : X} {t : ℝ} (hq : HasDerivAt q z t) (i : Fin 3) :
      HasDerivAt (fun s => q s i) (z i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hq
  have dF (t : ℝ) (ht : t ∈ Ioo 0 (b : ℝ)) :
      HasDerivAt F (M t * a * (T - t) / S t * L t) t := by
    have hti : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le b.property.2⟩
    have sp := sPos t ⟨hti.1.le, hti.2.le⟩
    have h₁ : HasDerivAt x (w t) t := hx t hti
    have h₂ : HasDerivAt w (-g t) t := material_acceleration hs hti.1 h₁
    have ds : HasDerivAt S (2 * D t) t := by
      convert ((coord h₁ 0).pow 2).add ((coord h₁ 1).pow 2) using 1 <;>
        first | rfl | (dsimp [S, D]; ring)
    have dd : HasDerivAt D (A t) t := by
      convert ((coord h₁ 0).mul (coord h₂ 0)).add
        ((coord h₁ 1).mul (coord h₂ 1)) using 1 <;>
        first | rfl | (dsimp [D, A]; ring)
    have dm := ((ds.log sp.ne').const_mul (a / 2 - 1)).exp
    have dt := (hasDerivAt_const t T).sub (hasDerivAt_id t)
    convert dm.mul (ds.add ((dt.const_mul a).mul dd)) using 1 <;>
      first | rfl | (dsimp only [M, L, id_eq]; field_simp [sp.ne'] <;> ring)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F _ bpos
    (cF.mono (fun s h => ⟨h.1, h.2.trans b.property.2⟩)) dF
  have hti : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le b.property.2⟩
  have hc : 0 < M t * a * (T - t) / S t :=
    div_pos (mul_pos (mul_pos (Real.exp_pos _) ha) (sub_pos.mpr hti.2))
      (sPos t ⟨hti.1.le, hti.2.le⟩)
  have hprod : 0 < M t * a * (T - t) / S t * L t := by
    rw [he]
    exact div_pos (sub_pos.mpr (lt_of_le_of_lt F0 Fb)) (sub_pos.mpr bpos)
  have hL : 0 < L t := by
    by_contra! hn
    exact (not_le_of_gt hprod) (mul_nonpos_of_nonneg_of_nonpos hc.le hn)
  refine ⟨t, hti, inward ht, ?_⟩
  change S t * (x t 0 * g t 0 + x t 1 * g t 1) <
    axial (x 0) (u₀ (x 0)) ^ 2 + (a - 1) * (D t) ^ 2
  rw [← moment t ⟨hti.1.le, hti.2.le⟩]
  have hid : S t * ((w t 0) ^ 2 + (w t 1) ^ 2) =
      (D t) ^ 2 + axial (x t) (w t) ^ 2 := by
    dsimp only [S, D, axial]
    ring
  dsimp only [L, A] at hL
  nlinarith only [hL, hid]

end CircleCascade
```
