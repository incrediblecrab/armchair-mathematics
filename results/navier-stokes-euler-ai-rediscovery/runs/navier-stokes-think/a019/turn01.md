```lean
open Set Filter MeasureTheory
open scoped Topology

/-- A necessary collapse rate for a finite-energy singular trial. Here `E` is
the squared L² norm, `D` is the squared L² gradient norm, and `hbal` is the
energy balance with the forcing work bounded by Cauchy–Schwarz.

For a whole-space trial `v(x,t) = r(t)⁻¹ U((x-a(t))/r(t))`, one has
`E = M*r` and `D = K/r`. Thus even if the radius is freely modulated, collapse
requires `r(t)^2 / (T-t) → 4*ν*K/M`. The lemma also allows profiles for which
only the product `E*D` has a limit. -/
theorem necessary_terminal_rate_of_concentrating_energy
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f) {ν T L : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {E D : ℝ → ℝ} (hET : E T = 0)
    (hc : ContinuousWithinAt E (Iic T) T)
    (hn : ∀ t ∈ Ioo 0 T, 0 ≤ E t)
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ E t)
    (hED : Tendsto (fun t => E t * D t) (𝓝[<] T) (𝓝 L))
    (hbal : ∀ t ∈ Ioo 0 T,
      |deriv E t + 2 * ν * D t| ≤
        2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (E t)) :
    Tendsto (fun t => E t ^ 2 / (T - t)) (𝓝[<] T) (𝓝 (4 * ν * L)) := by
  obtain ⟨A, hA, hfA⟩ := force_slice_L2_bound hf
  let B : ℝ → ℝ := fun s =>
    4 * A * E s * Real.sqrt (E s) + 4 * ν * |E s * D s - L|
  have herr (s : ℝ) (hs : s ∈ Ioo 0 T) :
      |2 * E s * deriv E s + 4 * ν * L| ≤ B s := by
    have hs0 := hs.1.le
    have hone : (1 : ℝ) ≤ (1 + s)^3 := by
      simpa using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1)
        (show (1 : ℝ) ≤ 1 + s by linarith) 3
    have hfs : (eLpNorm (fun x => f x s) 2).toReal ≤ A :=
      (hfA s hs0).2.trans (div_le_self hA hone)
    have hw : |deriv E s + 2 * ν * D s| ≤ 2 * A * Real.sqrt (E s) :=
      (hbal s hs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfs (by norm_num)) (Real.sqrt_nonneg _))
    have h2E : 0 ≤ 2 * E s := mul_nonneg (by norm_num) (hn s hs)
    have h4ν : 0 ≤ 4 * ν := mul_nonneg (by norm_num) hν.le
    calc
      |2 * E s * deriv E s + 4 * ν * L| =
          |2 * E s * (deriv E s + 2 * ν * D s) +
            4 * ν * (L - E s * D s)| := by congr 1 <;> ring
      _ ≤ |2 * E s * (deriv E s + 2 * ν * D s)| +
            |4 * ν * (L - E s * D s)| := abs_add_le _ _
      _ = 2 * E s * |deriv E s + 2 * ν * D s| +
            4 * ν * |E s * D s - L| := by
        rw [abs_mul (2 * E s) _, abs_mul (4 * ν) _, abs_of_nonneg h2E,
          abs_of_nonneg h4ν, abs_sub_comm L (E s * D s)]
      _ ≤ 2 * E s * (2 * A * Real.sqrt (E s)) +
            4 * ν * |E s * D s - L| :=
        add_le_add_left (mul_le_mul_of_nonneg_left hw h2E) _ |>.trans_eq (by ring)
      _ = B s := by dsimp [B]; ring
  have hE0 : Tendsto E (𝓝[<] T) (𝓝 0) := by
    simpa only [hET] using
      (hc.mono (show Iio T ⊆ Iic T from fun _ hx => le_of_lt hx)).tendsto
  have kA : Tendsto (fun _ : ℝ => 4 * A) (𝓝[<] T) (𝓝 (4 * A)) :=
    tendsto_const_nhds
  have kν : Tendsto (fun _ : ℝ => 4 * ν) (𝓝[<] T) (𝓝 (4 * ν)) :=
    tendsto_const_nhds
  have kL : Tendsto (fun _ : ℝ => L) (𝓝[<] T) (𝓝 L) := tendsto_const_nhds
  have hB : Tendsto B (𝓝[<] T) (𝓝 0) := by
    simpa [B, Function.comp_def] using
      (((kA.mul hE0).mul ((Real.continuous_sqrt.tendsto 0).comp hE0)).add
        (kν.mul (hED.sub kL).abs))
  rw [Metric.tendsto_nhdsWithin_nhds] at hB ⊢
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := hB ε hε
  refine ⟨min δ T, lt_min hδ hT, ?_⟩
  intro t ht hdist
  have htT : t < T := ht
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htT.le), neg_sub] at hdist
  have ht0 : 0 < t := by linarith [hdist.trans_le (min_le_right δ T)]
  let F : ℝ → ℝ := fun s => E s ^ 2
  have hFc : ContinuousOn F (Icc t T) := by
    intro s hs
    by_cases he : s = T
    · subst s
      exact (hc.pow 2).mono (fun y hy => hy.2)
    · exact (((hd s ⟨ht0.trans_le hs.1, lt_of_le_of_ne hs.2 he⟩).continuousAt).pow
        2).continuousWithinAt
  have hFd : DifferentiableOn ℝ F (Ioo t T) := fun s hs =>
    ((hd s ⟨ht0.trans hs.1, hs.2⟩).pow 2).differentiableWithinAt
  obtain ⟨s, hs, hsec⟩ := exists_deriv_eq_slope F htT hFc hFd
  have hs' : s ∈ Ioo 0 T := ⟨ht0.trans hs.1, hs.2⟩
  have hneg : 2 * E s * deriv E s = -(E t ^ 2 / (T - t)) := calc
    _ = deriv F s := by
      simpa [F, mul_comm, mul_left_comm, mul_assoc] using
        ((hd s hs').hasDerivAt.pow 2).deriv.symm
    _ = (F T - F t) / (T - t) := hsec
    _ = _ := by simp [F, hET, neg_div]
  have hsd : dist s T < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.le), neg_sub]
    linarith [hs.1, hdist.trans_le (min_le_left δ T)]
  have hsmall : dist (B s) 0 < ε := by
    first | exact hnear hs.2 hsd | exact hnear s hs.2 hsd
  rw [Real.dist_eq, sub_zero] at hsmall
  rw [Real.dist_eq]
  calc
    |E t ^ 2 / (T - t) - 4 * ν * L| =
        |-(2 * E s * deriv E s + 4 * ν * L)| := by rw [hneg]; congr 1 <;> ring
    _ = |2 * E s * deriv E s + 4 * ν * L| := abs_neg _
    _ ≤ B s := herr s hs'
    _ ≤ |B s| := le_abs_self _
    _ < ε := hsmall
```
