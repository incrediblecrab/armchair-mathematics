```lean
open Set

set_option maxHeartbeats 2000000 in
/-- If enstrophy is unbounded on every tail, the remaining drop of compensated
energy is bounded below by a constant times `sqrt (T - t)`. -/
theorem forced_enstrophy_blowup_requires_energy_drop
    {T c d a b : ℝ} {E Y : ℝ → ℝ}
    (hc : 0 < c) (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 < b)
    (hE : ∀ t ∈ Ico 0 T, 0 ≤ E t) (hY : ∀ t ∈ Ico 0 T, 0 ≤ Y t)
    (hODE : ∀ t ∈ Ico 0 T, ∃ e y : ℝ,
      HasDerivWithinAt E e (Ico 0 T) t ∧
      HasDerivWithinAt Y y (Ico 0 T) t ∧
      e ≤ -d * Y t + a / (1+t)^3 ∧
      y ≤ c * (Y t)^3 + b / (1+t)^6)
    (hblow : ∀ t ∈ Ico 0 T, ∀ B : ℝ, ∃ s ∈ Ico 0 T, t ≤ s ∧ B < Y s) :
    let A := fun s : ℝ => E s + a/2/(1+s)^2 + d*b/20/(1+s)^4
    ∀ t ∈ Ico 0 T,
      let R := A t - sInf (A '' Ico 0 T)
      let Z := Y t + b/5/(1+t)^5
      d ≤ c * R * Z ∧ 2*d^2*(T-t) ≤ c * R^2 := by
  let S := Ico (0 : ℝ) T
  let A := fun t : ℝ => E t + a/2/(1+t)^2 + d*b/20/(1+t)^4
  let L := sInf (A '' S)
  let U := fun t : ℝ => A t - L
  let V := fun t : ℝ => Y t + b/5/(1+t)^5
  change ∀ t ∈ S, d ≤ c * U t * V t ∧ 2*d^2*(T-t) ≤ c * (U t)^2
  have hlower : BddBelow (A '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht.1
    have he := hE t ht
    dsimp [A]
    positivity
  have hU (t : ℝ) (ht : t ∈ S) : 0 ≤ U t :=
    sub_nonneg.mpr (csInf_le hlower ⟨t, ht, rfl⟩)
  have hV (t : ℝ) (ht : t ∈ S) : 0 < V t := by
    have ht0 : 0 ≤ t := ht.1
    have hy := hY t ht
    dsimp [V]
    positivity
  have hYV (t : ℝ) (ht : t ∈ S) : Y t ≤ V t := by
    have ht0 : 0 ≤ t := ht.1
    change Y t ≤ Y t + b/5/(1+t)^5
    exact le_add_of_nonneg_right (by positivity)
  have hUV (t : ℝ) (ht : t ∈ S) : ∃ u v : ℝ,
      HasDerivWithinAt U u S t ∧ HasDerivWithinAt V v S t ∧
      u ≤ -d * V t ∧ v ≤ c * (V t)^3 := by
    obtain ⟨e, y, he, hy, he', hy'⟩ := hODE t ht
    have ht0 : 0 ≤ t := ht.1
    have hn : 1+t ≠ 0 := by linarith
    have hlin := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    change HasDerivAt (fun s : ℝ => 1+s) ((0 : ℝ)+1) t at hlin
    rw [zero_add] at hlin
    have h₂ : HasDerivAt (fun s : ℝ => a/2/(1+s)^2) (-(a/(1+t)^3)) t := by
      convert (hasDerivAt_const t (a/2)).div (hlin.pow 2) (pow_ne_zero 2 hn) using 1 <;>
        first | rfl | (try norm_num [Pi.pow_apply]) <;> field_simp [hn] <;> ring
    have h₄ : HasDerivAt (fun s : ℝ => d*b/20/(1+s)^4) (-(d*(b/5/(1+t)^5))) t := by
      convert (hasDerivAt_const t (d*b/20)).div (hlin.pow 4) (pow_ne_zero 4 hn) using 1 <;>
        first | rfl | (try norm_num [Pi.pow_apply]) <;> field_simp [hn] <;> ring
    have h₅ : HasDerivAt (fun s : ℝ => b/5/(1+s)^5) (-(b/(1+t)^6)) t := by
      convert (hasDerivAt_const t (b/5)).div (hlin.pow 5) (pow_ne_zero 5 hn) using 1 <;>
        first | rfl | (try norm_num [Pi.pow_apply]) <;> field_simp [hn] <;> ring
    refine ⟨_, _, (((he.add h₂.hasDerivWithinAt).add h₄.hasDerivWithinAt).sub
      (hasDerivAt_const t L).hasDerivWithinAt), hy.add h₅.hasDerivWithinAt, ?_, ?_⟩
    · dsimp only [V]
      linarith only [he']
    · have hpow := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hY t ht) (hYV t ht) 3) hc.le
      linarith only [hy', hpow]
  have anti (F : ℝ → ℝ)
      (h : ∀ t ∈ S, ∃ r : ℝ, HasDerivWithinAt F r S t ∧ r ≤ 0) :
      AntitoneOn F S := by
    apply antitoneOn_of_deriv_nonpos (show Convex ℝ S from convex_Ico _ _)
    · intro t ht
      obtain ⟨r, hr, _⟩ := h t ht
      exact hr.continuousWithinAt
    · intro t ht
      obtain ⟨r, hr, _⟩ := h t (interior_subset ht)
      exact (hr.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨r, hr, hr0⟩ := h t (interior_subset ht)
      simpa only [(hr.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv] using hr0
  let Q := fun t : ℝ => c * U t - d / V t
  have hQ : AntitoneOn Q S := by
    apply anti
    intro t ht
    obtain ⟨u, v, hu, hv, hu', hv'⟩ := hUV t ht
    refine ⟨_, ((hasDerivAt_const t c).hasDerivWithinAt.mul hu).sub
      ((hasDerivAt_const t d).hasDerivWithinAt.div hv (hV t ht).ne'), ?_⟩
    simp only [zero_mul, zero_add, zero_sub]
    apply sub_nonpos.mpr
    apply (le_div_iff₀ (sq_pos_of_pos (hV t ht))).mpr
    calc
      c * u * (V t)^2 ≤ (c * (-d * V t)) * (V t)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' hc.le) (sq_nonneg _)
      _ ≤ -(d*v) := by linarith only [mul_le_mul_of_nonneg_left hv' hd.le]
  have hprod (t : ℝ) (ht : t ∈ S) : d ≤ c * U t * V t := by
    have hnon : 0 ≤ Q t := by
      by_contra! hneg
      obtain ⟨s, hs, hts, hlarge⟩ := hblow t ht (d / (-Q t))
      have hlt := (div_lt_iff₀ (neg_pos.mpr hneg)).mp (hlarge.trans_le (hYV s hs))
      have hsmall : d / V s < -Q t :=
        (div_lt_iff₀ (hV s hs)).mpr (by linarith only [hlt])
      have hqs := hQ ht hs hts
      change c * U s - d / V s ≤ Q t at hqs
      linarith only [hsmall, hqs, mul_nonneg hc.le (hU s hs)]
    change 0 ≤ c * U t - d / V t at hnon
    exact (div_le_iff₀ (hV t ht)).mp (sub_nonneg.mp hnon)
  let G := fun t : ℝ => c * (U t)^2 + 2*d^2*t
  have hG : AntitoneOn G S := by
    apply anti
    intro t ht
    obtain ⟨u, v, hu, _, hu', _⟩ := hUV t ht
    have hGder (k : ℝ) : HasDerivWithinAt (fun s : ℝ => c * (U s)^2 + k*s)
        (c * (2 * U t * u) + k) S t := by
      have h := ((hasDerivAt_const t c).hasDerivWithinAt.mul (hu.pow 2)).add
        ((hasDerivAt_const t k).hasDerivWithinAt.mul (hasDerivAt_id t).hasDerivWithinAt)
      convert h using 1 <;> first
        | rfl
        | (simp only [zero_mul, zero_add, add_zero, mul_zero, mul_one, one_mul,
            Nat.cast_ofNat, Nat.reduceSub, pow_one] <;> ring)
    refine ⟨c * (2 * U t * u) + 2*d^2, hGder (2*d^2), ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left hu' (mul_nonneg hc.le (hU t ht))
    have h₂ := mul_le_mul_of_nonneg_left (hprod t ht) hd.le
    linarith only [h₁, h₂]
  intro t ht
  refine ⟨hprod t ht, ?_⟩
  have hd₂ : 0 < 2*d^2 := by positivity
  by_contra! hbad
  have hroom : t + c*(U t)^2/(2*d^2) < T := by
    have hlt : c*(U t)^2/(2*d^2) < T-t :=
      (div_lt_iff₀ hd₂).mpr (by linarith only [hbad])
    linarith only [hlt]
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hroom
  have hts : t ≤ s := by
    have hn : 0 ≤ c*(U t)^2/(2*d^2) := by positivity
    linarith only [hn, hs₁]
  have hs : s ∈ S := ⟨ht.1.trans hts, hs₂⟩
  have hgs := hG ht hs hts
  change c * (U s)^2 + 2*d^2*s ≤ c * (U t)^2 + 2*d^2*t at hgs
  have hlt : c*(U t)^2/(2*d^2) < s-t := by linarith only [hs₁]
  nlinarith only [hgs, (div_lt_iff₀ hd₂).mp hlt, mul_nonneg hc.le (sq_nonneg (U s))]
```
