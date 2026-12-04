```lean
namespace AncientAxis

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem bounded_initial_angular_momentum {u₀ : X → X} (h₀ : AdmissibleInit u₀) :
    ∃ B : ℝ, ∀ x, |CircleCascade.axial x (u₀ x)| ≤ B := by
  obtain ⟨C, hC⟩ := h₀.rapid_decay 0 1
  let D (i : Fin 3) : ℝ := ‖(EuclideanSpace.proj (𝕜 := ℝ) i : X →L[ℝ] ℝ)‖
  have hD (i : Fin 3) : 0 ≤ D i := norm_nonneg _
  have coord (x : X) (i : Fin 3) : |x i| ≤ D i * ‖x‖ := by
    change ‖(EuclideanSpace.proj (𝕜 := ℝ) i) x‖ ≤ _
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).le_opNorm x
  refine ⟨D 0 * D 1 * C + D 1 * D 0 * C, ?_⟩
  intro x
  have hb : ‖u₀ x‖ ≤ C / (1 + ‖x‖) := by
    simpa only [norm_iteratedFDeriv_zero, Real.rpow_one] using hC x
  have hc := (le_div_iff₀ (show 0 < 1 + ‖x‖ by positivity)).mp hb
  have hx : ‖x‖ * ‖u₀ x‖ ≤ C := by nlinarith only [hc, norm_nonneg (u₀ x)]
  have term (i j : Fin 3) : |x i * u₀ x j| ≤ D i * D j * C := by
    rw [abs_mul]
    calc
      _ ≤ (D i * ‖x‖) * (D j * ‖u₀ x‖) :=
        mul_le_mul (coord x i) (coord (u₀ x) j) (abs_nonneg _) (mul_nonneg (hD i) (norm_nonneg _))
      _ = D i * D j * (‖x‖ * ‖u₀ x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (mul_nonneg (hD i) (hD j))
  calc
    |CircleCascade.axial x (u₀ x)| ≤ |x 0 * u₀ x 1| + |x 1 * u₀ x 0| := by
      simpa only [CircleCascade.axial, sub_eq_add_neg, abs_neg] using
        abs_add_le (x 0 * u₀ x 1) (-(x 1 * u₀ x 0))
    _ ≤ _ := add_le_add (term 0 1) (term 1 0)

theorem torque_free_leg {x w a : ℝ → X} {T : ℝ} (hT : 0 < T)
    (cx : ContinuousOn x (Icc 0 T)) (cw : ContinuousOn w (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (w t) t)
    (hw : ∀ t ∈ Ioo 0 T, HasDerivAt w (a t) t)
    (htorque : ∀ t ∈ Ioo 0 T, CircleCascade.axial (x t) (a t) = 0) :
    CircleCascade.axial (x T) (w T) = CircleCascade.axial (x 0) (w 0) := by
  let L := fun t => CircleCascade.axial (x t) (w t)
  have cc {f : ℝ → X} (hf : ContinuousOn f (Icc 0 T)) (i : Fin 3) :
      ContinuousOn (fun s => f s i) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hf
  have cL : ContinuousOn L (Icc 0 T) :=
    ((cc cx 0).mul (cc cw 1)).sub ((cc cx 1).mul (cc cw 0))
  have coord {f : ℝ → X} {v : X} {s : ℝ} (hf : HasDerivAt f v s) (i : Fin 3) :
      HasDerivAt (fun t => f t i) (v i) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hf
  have dL (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt L 0 s := by
    rw [← htorque s hs]
    convert ((coord (hx s hs) 0).mul (coord (hw s hs) 1)).sub
      ((coord (hx s hs) 1).mul (coord (hw s hs) 0)) using 1
    all_goals first | rfl | (dsimp [L, CircleCascade.axial]; ring)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope L hT cL
    (fun s hs => (dL s hs).differentiableAt.differentiableWithinAt)
  rw [(dL c hc).deriv] at he
  have he' := (eq_div_iff (sub_ne_zero.mpr hT.ne')).mp he
  change L T = L 0
  linarith only [he']

theorem rescaled_angular_momentum {l : ℝ} (hl : 0 < l)
    (c y w : X) (hc₀ : c 0 = 0) (hc₁ : c 1 = 0) :
    CircleCascade.axial y (l ^ ((3 : ℝ) / 5) • w) =
      l ^ ((1 : ℝ) / 5) *
        CircleCascade.axial (c + l ^ ((2 : ℝ) / 5) • y) w := by
  have hpow : l ^ ((3 : ℝ) / 5) =
      l ^ ((1 : ℝ) / 5) * l ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hl]
    norm_num
  change y 0 * (l ^ ((3 : ℝ) / 5) * w 1) -
      y 1 * (l ^ ((3 : ℝ) / 5) * w 0) =
    l ^ ((1 : ℝ) / 5) * ((c 0 + l ^ ((2 : ℝ) / 5) * y 0) * w 1 -
      (c 1 + l ^ ((2 : ℝ) / 5) * y 1) * w 0)
  rw [hc₀, hc₁, hpow]
  ring

theorem limit_has_no_swirl_of_transport {u₀ : X → X} (h₀ : AdmissibleInit u₀)
    {y w : X} {wₙ c b : ℕ → X} {l : ℕ → ℝ}
    (hl : ∀ n, 0 < l n) (hl₀ : Filter.Tendsto l Filter.atTop (nhds 0))
    (hc₀ : ∀ n, c n 0 = 0) (hc₁ : ∀ n, c n 1 = 0)
    (hg : ∀ n, CircleCascade.axial (c n + l n ^ ((2 : ℝ) / 5) • y) (wₙ n) =
      CircleCascade.axial (b n) (u₀ (b n)))
    (hw : Filter.Tendsto (fun n => l n ^ ((3 : ℝ) / 5) • wₙ n)
      Filter.atTop (nhds w)) :
    CircleCascade.axial y w = 0 := by
  obtain ⟨B, hB⟩ := bounded_initial_angular_momentum h₀
  have coord (i : Fin 3) :
      Filter.Tendsto (fun n => (l n ^ ((3 : ℝ) / 5) • wₙ n) i)
        Filter.atTop (nhds (w i)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hw
  have ha : Filter.Tendsto
      (fun n => CircleCascade.axial y (l n ^ ((3 : ℝ) / 5) • wₙ n))
      Filter.atTop (nhds (CircleCascade.axial y w)) :=
    (tendsto_const_nhds.mul (coord 1)).sub (tendsto_const_nhds.mul (coord 0))
  have hcont : Continuous (fun z : ℝ => z ^ ((1 : ℝ) / 5)) :=
    Real.continuous_rpow_const (by norm_num)
  have hsmall : Filter.Tendsto (fun n => l n ^ ((1 : ℝ) / 5) * B)
      Filter.atTop (nhds 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 5 ≠ 0)] using
      (hcont.continuousAt.tendsto.comp hl₀).mul (tendsto_const_nhds (x := B))
  have hle : |CircleCascade.axial y w| ≤ 0 := by
    apply le_of_tendsto_of_tendsto' ha.abs hsmall
    intro n
    rw [rescaled_angular_momentum (hl n) _ _ _ (hc₀ n) (hc₁ n), hg n,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hl n) _)]
    exact mul_le_mul_of_nonneg_left (hB (b n)) (Real.rpow_nonneg (hl n).le _)
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

end AncientAxis
```
