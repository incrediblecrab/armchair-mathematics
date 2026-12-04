```lean
namespace HermiteTailCover

-- Take L ≥ 16, k² = L, and U = 0. Split the oscillator spectrum at L.
-- Unlike the thin cap around the Gaussian swirl, this box allows the high
-- tail to use the ENTIRE normalized A³ budget. Only low coefficients shrink.
-- If there are D low coefficients in A³-weighted orthonormal coordinates,
-- half-width 16/(L³√D) in every coordinate gives low ℓ² norm ≤ 16/L³.
--
-- In the turn-3 graph estimate, replace k²-1 by L. On the low part,
-- G(4) ≤ 21/40 + 3L/20 + L²/64; on the high part,
-- G(L) ≤ (4/3 + 2*(21/20) + 1)/L = (133/30)/L.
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

-- e = ‖(L+|ξ|²)² û‖₂, z = L² e², Q = L^(7/4).
-- The self-commutator constant of turn 3 is at most 5/(8 L^(3/4))
-- since (43/5)² < 25π. Thus the squared energy obeys the hypothesis
-- Q*z' ≤ (5/4) z √z. Working with z avoids differentiating a norm at zero.
-- The result gives times tending to infinity, but for shrinking low-mode
-- boxes, NOT for a fixed arbitrary datum.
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
```
