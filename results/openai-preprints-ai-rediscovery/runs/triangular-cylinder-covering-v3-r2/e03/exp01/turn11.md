```lean
open scoped ENNReal

theorem capSlice_measure_domination {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U V W : Ω → ℝ)
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (r A B C l m n w : ℝ) (hw : 0 < w)
    (h₀ : ∀ q, μ {z | U z < q} =
      ENNReal.ofReal (min 1 (max (q-l) 0 / (2*w))))
    (h₁ : ∀ q, μ {z | V z < q} ≤
      ENNReal.ofReal ((5/4) * max (q-m) 0 / (2*w)))
    (h₂ : ∀ q, μ {z | W z < q} ≤
      ENNReal.ofReal ((5/4) * max (q-n) 0 / (2*w)))
    (hloss : r ≤ l+2*w →
      max (r*A-l) 0 + (5/4)*(max (r*B-m) 0 + max (r*C-n) 0) ≤
        max (r-l) 0) :
    μ {z | r ≤ U z} ≤ μ {z | r*A ≤ U z ∧ r*B ≤ V z ∧ r*C ≤ W z} := by
  let S : Set Ω := {z | U z < r*A}
  let T : Set Ω := {z | V z < r*B}
  let Q : Set Ω := {z | W z < r*C}
  let D : Set Ω := {z | U z < r}
  have hw' : 0 < 2*w := by positivity
  have hbad : μ (S ∪ (T ∪ Q)) ≤ μ D := by
    change _ ≤ μ {z | U z < r}
    rw [h₀]
    by_cases hr : r ≤ l+2*w
    · have hfrac : max (r-l) 0 / (2*w) ≤ 1 := by
        apply (div_le_one hw').mpr
        exact max_le (by linarith) hw'.le
      rw [min_eq_right hfrac]
      have hsum : max (r*A-l) 0 / (2*w) +
          ((5/4)*max (r*B-m) 0 / (2*w) + (5/4)*max (r*C-n) 0 / (2*w)) ≤
          max (r-l) 0 / (2*w) := by
        rw [← add_div, ← add_div]
        apply div_le_div_of_nonneg_right _ hw'.le
        linarith only [hloss hr]
      calc
        μ (S ∪ (T ∪ Q)) ≤ μ S + μ (T ∪ Q) := measure_union_le _ _
        _ ≤ μ S + (μ T + μ Q) := add_le_add le_rfl (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (max (r*A-l) 0 / (2*w)) +
            (ENNReal.ofReal ((5/4)*max (r*B-m) 0 / (2*w)) +
              ENNReal.ofReal ((5/4)*max (r*C-n) 0 / (2*w))) := by
          apply add_le_add _ (add_le_add (h₁ _) (h₂ _))
          exact (h₀ _).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (5/4)*max (r*B-m) 0 / (2*w))
                (by positivity),
              ← ENNReal.ofReal_add (by positivity : 0 ≤ max (r*A-l) 0 / (2*w))
                (by positivity)]
          exact ENNReal.ofReal_le_ofReal hsum
    · have hfrac : 1 ≤ max (r-l) 0 / (2*w) := by
        apply (one_le_div hw').mpr
        exact le_trans (by linarith) (le_max_left _ _)
      rw [min_eq_left hfrac, ENNReal.ofReal_one]
      exact prob_le_one
  have hD : MeasurableSet D := measurableSet_lt hU measurable_const
  have hbadm : MeasurableSet (S ∪ (T ∪ Q)) :=
    (measurableSet_lt hU measurable_const).union
      ((measurableSet_lt hV measurable_const).union (measurableSet_lt hW measurable_const))
  have hc : μ Dᶜ ≤ μ (S ∪ (T ∪ Q))ᶜ := by
    rw [measure_compl hD (measure_ne_top _ _), measure_compl hbadm (measure_ne_top _ _)]
    exact tsub_le_tsub_left hbad _
  simpa only [D, S, T, Q, Set.compl_union, ← Set.ofPred_and, Set.compl_ofPred,
    not_lt] using hc

-- On the support of the certificate, the two outward caps cannot overlap.
theorem capDisk_no_overlap (e x y t : ℝ) (he : 0 ≤ e) (he' : e ≤ 1/32)
    (hd : (x-e/4)^2 + (y-e/4)^2 ≤ (1/2+e/4)^2) (hx : 1-t ≤ x) :
    y < t := by
  by_contra! hy
  have hR : (1/2+e/4)^2 ≤ (65/128 : ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
  nlinarith only [sq_nonneg (x-e/4-1/2), sq_nonneg (y-e/4-1/2),
    hd, hR, hx, hy, he']
```
