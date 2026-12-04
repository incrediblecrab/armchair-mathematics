```lean
theorem EulerGlobalSol.no_incoming_bounded_density
    {u₀ : HalvingAction.X → HalvingAction.X}
    {v : HalvingAction.X → ℝ → HalvingAction.X}
    {p : HalvingAction.X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {T : ℝ} (hT : 0 < T)
    (ρ : HalvingAction.X → ℝ → ℝ)
    (hρ : ∀ x t, t ∈ Icc 0 T → 0 ≤ ρ x t ∧ ρ x t ≤ 1)
    (hzero : ∀ᵐ x, ρ x 0 = 0) :
    let w := fun (R : ℝ) (x : HalvingAction.X) => max (R - ‖x‖) 0
    let M := fun R t : ℝ => ∫ x, ρ x t * w R x ^ 2
    (∀ R : ℝ, 0 < R →
      (∀ t ∈ Icc 0 T, Integrable (fun x => ρ x t * w R x ^ 2)) ∧
      ContinuousOn (M R) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T,
        let j := fun x => 2 * (ρ x t * w R x) * ‖v x t‖
        Integrable j ∧
          ∃ d : ℝ, HasDerivAt (M R) d t ∧ d ≤ ∫ x, j x) →
    ∀ᵐ x, ρ x T = 0 := by
  classical
  let w := fun (R : ℝ) (x : HalvingAction.X) => max (R - ‖x‖) 0
  let M := fun R t : ℝ => ∫ x, ρ x t * w R x ^ 2
  dsimp only
  intro hbal
  obtain ⟨E, hE⟩ := hs.bounded_energy
  have hTi : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩

  -- The action bounds the weighted mass independently of the tent radius.
  have budget (R : ℝ) (hR : 0 < R) : M R T ≤ 2 * T ^ 2 * E := by
    let j := fun (t : ℝ) (x : HalvingAction.X) => 2 * (ρ x t * w R x) * ‖v x t‖
    have hb := hbal R hR
    let G := fun t => M R t / (t + T)
    have cM : ContinuousOn (M R) (Icc 0 T) := hb.2.1
    have cG : ContinuousOn G (Icc 0 T) :=
      cM.div (continuousOn_id.add continuousOn_const)
        (fun t ht => (add_pos_of_nonneg_of_pos ht.1 hT).ne')
    have step (t : ℝ) (ht : t ∈ Ioo 0 T) :
        ∃ g : ℝ, HasDerivAt G g t ∧ g ≤ E := by
      have hti : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hq := add_pos ht.1 hT
      obtain ⟨ij, d, hd, hj⟩ := hb.2.2 t ht
      change HasDerivAt (M R) d t at hd
      change Integrable (j t) at ij
      change d ≤ ∫ x, j t x at hj
      have iM : Integrable (fun x => ρ x t * w R x ^ 2) := hb.1 t hti
      have hv : MemLp (fun x => ‖v x t‖) 2 := hs.square_integrable t ht.1.le
      have iv : Integrable (fun x => ‖v x t‖ ^ 2) :=
        (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).1 hv
      have hi : (∫ x, (t + T) * j t x) ≤
          ∫ x, ρ x t * w R x ^ 2 + (t + T) ^ 2 * ‖v x t‖ ^ 2 := by
        apply integral_mono (ij.const_mul _) (iM.add (iv.const_mul _))
        intro x
        dsimp only [j]
        have hx := hρ x t hti
        nlinarith only [
          mul_nonneg hx.1 (sq_nonneg (w R x - (t + T) * ‖v x t‖)),
          mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg ((t + T) * ‖v x t‖))]
      rw [integral_const_mul, integral_add iM (iv.const_mul _), integral_const_mul] at hi
      change (t + T) * (∫ x, j t x) ≤ M R t + (t + T)^2 * (∫ x, ‖v x t‖^2) at hi
      have h₁ := (mul_le_mul_of_nonneg_left hj hq.le).trans hi
      have h₂ := mul_le_mul_of_nonneg_left (hE t ht.1.le).le (sq_nonneg (t + T))
      refine ⟨_, hd.div ((hasDerivAt_id t).add_const T) hq.ne', ?_⟩
      apply (div_le_iff₀ (sq_pos_of_pos hq)).2
      simp only [id_eq, mul_one]
      linarith only [h₁, h₂]
    obtain ⟨s, hs', hsl⟩ := exists_deriv_eq_slope G hT cG
      (fun t ht => (step t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    obtain ⟨g, hg, hgE⟩ := step s hs'
    rw [hg.deriv] at hsl
    have slope : (G T - G 0) / (T - 0) ≤ E := hsl ▸ hgE
    have mzero : M R 0 = 0 := by
      calc
        M R 0 = ∫ _x : HalvingAction.X, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hzero] with x hx
          simp [hx]
        _ = 0 := by simp
    have h₁ := (div_le_iff₀ (sub_pos.mpr hT)).1 slope
    simp only [G, mzero, zero_div, sub_zero] at h₁
    have h₂ := (div_le_iff₀ (add_pos hT hT)).1 h₁
    linarith only [h₂]

  -- Dilating any one tent would amplify positive terminal mass without limit.
  have vanish (r : ℝ) (hr : 0 < r) : M r T = 0 := by
    apply le_antisymm _ (integral_nonneg (fun x =>
      mul_nonneg (hρ x T hTi).1 (sq_nonneg (w r x))))
    by_contra! hp
    let a := max 1 (2 * T ^ 2 * E / M r T + 1)
    have ha₁ : 1 ≤ a := le_max_left _ _
    have ha : 0 < a := zero_lt_one.trans_le ha₁
    have hbig : 2 * T ^ 2 * E < a * M r T := by
      apply (div_lt_iff₀ hp).1
      exact (lt_add_one _).trans_le (le_max_right _ _)
    have scale (x : HalvingAction.X) : a * w r x ≤ w (a * r) x := by
      by_cases hx : 0 ≤ r - ‖x‖
      · rw [show w r x = r - ‖x‖ from max_eq_left hx]
        apply le_trans _ (le_max_left (a * r - ‖x‖) 0)
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) (norm_nonneg x)]
      · rw [show w r x = 0 from max_eq_right (le_of_lt (lt_of_not_ge hx)), mul_zero]
        exact le_max_right _ _
    have hsmall : a * M r T ≤ M (a * r) T := by
      dsimp only [M]
      rw [← integral_const_mul]
      apply integral_mono (((hbal r hr).1 T hTi).const_mul _)
        ((hbal _ (mul_pos ha hr)).1 T hTi)
      intro x
      have hsq : a * w r x ^ 2 ≤ w (a * r) x ^ 2 := by
        calc
          a * w r x ^ 2 ≤ (a * a) * w r x ^ 2 :=
            mul_le_mul_of_nonneg_right
              (by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha₁)]) (sq_nonneg _)
          _ = (a * w r x) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (mul_nonneg ha.le (le_max_right _ _)) (scale x) 2
      calc
        a * (ρ x T * w r x ^ 2) = ρ x T * (a * w r x ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (hρ x T hTi).1
    exact (not_lt_of_ge (hsmall.trans (budget _ (mul_pos ha hr)))) hbig

  have he (n : ℕ) : ∀ᵐ x, ρ x T * w ((n : ℝ) + 1) x ^ 2 = 0 := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hi := (hbal _ hn).1 T hTi
    exact (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (hρ x T hTi).1 (sq_nonneg (w ((n : ℝ) + 1) x))) hi).1
      (vanish _ hn)
  filter_upwards [ae_all_iff.2 he] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hpos : 0 < w ((n : ℝ) + 1) x :=
    lt_of_lt_of_le (by linarith only [hn] : 0 < (n : ℝ) + 1 - ‖x‖) (le_max_left _ _)
  exact (mul_eq_zero.mp (hx n)).resolve_right (pow_ne_zero 2 hpos.ne')
```
