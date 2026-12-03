```lean
open MeasureTheory Set

theorem calderon_slice_split {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (b : α → ℝ) (hb : Measurable b) (hn : ∀ x, 0 ≤ b x)
    (hi : Integrable (fun x => b x ^ 3) μ) (k : ℕ) :
    let bad := fun x => if b x ≤ 1 then (0 : ℝ) else b x ^ 2
    let good := fun x => if b x ≤ 1 then b x ^ (3+k) else (0 : ℝ)
    Integrable bad μ ∧ Integrable good μ ∧
      (∫ x, bad x ∂μ) ≤ (∫ x, b x ^ 3 ∂μ) ∧
      (∫ x, good x ∂μ) ≤ (∫ x, b x ^ 3 ∂μ) := by
  dsimp only
  have hs : MeasurableSet {x | b x ≤ 1} := measurableSet_le hb measurable_const
  have aux (g : α → ℝ) (hm : Measurable g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ b x ^ 3) :
      Integrable g μ ∧ (∫ x, g x ∂μ) ≤ ∫ x, b x ^ 3 ∂μ := by
    have hg' := hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hg x).1] using (hg x).2)
    exact ⟨hg', integral_mono hg' hi fun x => (hg x).2⟩
  have hbad := aux (fun x => if b x ≤ 1 then (0 : ℝ) else b x ^ 2)
    (Measurable.ite hs measurable_const (hb.pow_const 2)) (fun x => by
      split_ifs with h
      · exact ⟨le_rfl, pow_nonneg (hn x) 3⟩
      · refine ⟨sq_nonneg _, ?_⟩
        nlinarith only [mul_nonneg (sq_nonneg (b x)) (by linarith : 0 ≤ b x - 1)])
  have hgood := aux (fun x => if b x ≤ 1 then b x ^ (3+k) else (0 : ℝ))
    (Measurable.ite hs (hb.pow_const _) measurable_const) (fun x => by
      split_ifs with h
      · refine ⟨pow_nonneg (hn x) _, ?_⟩
        rw [pow_add]
        exact mul_le_of_le_one_right (pow_nonneg (hn x) 3) (pow_le_one₀ (hn x) h)
      · exact ⟨le_rfl, pow_nonneg (hn x) 3⟩)
  exact ⟨hbad.1, hgood.1, hbad.2, hgood.2⟩

theorem calderon_energy_absorption {nu C b d g f rate : ℝ} (hnu : 0 < nu)
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : rate ≤ -2*nu*d^2 + 2*C*Real.sqrt b*Real.sqrt d*d + 2*g*d + 2*f*b) :
    nu^3 * (rate + nu/2*d^2) ≤
      (nu^3 + 2*C^4)*b^2 + 2*nu^2*g^2 + nu^3*f^2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, Real.sqrt b = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, Real.sqrt d = y := ⟨_, rfl⟩
  have hxb : x^2 = b := hx ▸ Real.sq_sqrt hb
  have hyd : y^2 = d := hy ▸ Real.sq_sqrt hd
  rw [hx, hy, ← hxb, ← hyd] at h
  rw [← hxb, ← hyd]
  nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hnu.le 3),
    sq_nonneg (nu^2*y^2 - 2*nu*C*x*y),
    sq_nonneg (nu^2*y^2 - 2*C^2*x^2),
    sq_nonneg (nu^2*y^2 - 2*nu*g),
    mul_nonneg (pow_nonneg hnu.le 3) (sq_nonneg (x^2-f))]
```
