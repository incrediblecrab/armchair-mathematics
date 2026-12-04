```lean
open scoped ENNReal

/-- A repair-sensitive bound for an actual cylinder cover. The reference configuration
only needs to be priced once. After seeing the repair set `R`, one may choose, separately
at each sample, the configuration with the most surviving points. The permutation need
not be the same for different cylinder axes.

For two rails one can use the two diagonals of a sampled rectangle. For more axes one
can use the even and odd vertices of a sampled parallelotope: flipping a generator
parallel to a given axis preserves the projection along that axis. -/
theorem switching_completion_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m n t : ℕ} (c : Fin m → Cylinder) {K R : Set Space}
    (hc : Covers (K \ R) c)
    (z : Fin t → Fin n → Ω → Space) (ref : Fin t)
    (hz : ∀ j k, Measurable (z j k))
    (hK : ∀ j k ω, z j k ω ∈ K)
    (hswitch : ∀ (i : Fin m) (j : Fin t) (ω : Ω),
      ∃ σ : Equiv.Perm (Fin n), ∀ k,
        projection (c i).axis (z j k ω) =
          projection (c i).axis (z ref (σ k) ω))
    (hprice : ∀ (i : Fin m) (B : Set Space), MeasurableSet B →
      (∑ k : Fin n, μ ((fun ω => projection (c i).axis (z ref k ω)) ⁻¹' B)) ≤
        Measure.euclideanHausdorffMeasure 2 B) :
    (∫⁻ ω, (⨆ j : Fin t, ∑ k : Fin n,
      Rᶜ.indicator (fun _ : Space => (1 : ℝ≥0∞)) (z j k ω)) ∂μ) ≤
      ENNReal.ofReal (totalArea c) := by
  classical
  let hit (i : Fin m) : Space → ℝ≥0∞ :=
    (c i).base.indicator (fun _ => 1)
  let load (i : Fin m) (j : Fin t) (k : Fin n) (ω : Ω) : ℝ≥0∞ :=
    hit i (projection (c i).axis (z j k ω))
  have projMeas (i : Fin m) : Measurable (projection (c i).axis) := by
    unfold projection
    fun_prop
  have hm (i : Fin m) (j : Fin t) (k : Fin n) : Measurable (load i j k) := by
    have hh : Measurable (hit i) := measurable_const.indicator (c i).measurable
    exact hh.comp ((projMeas i).comp (hz j k))
  have point (j : Fin t) (k : Fin n) (ω : Ω) :
      Rᶜ.indicator (fun _ : Space => (1 : ℝ≥0∞)) (z j k ω) ≤
        ∑ i, load i j k ω := by
    by_cases hr : z j k ω ∈ R
    · simp [hr]
    · obtain ⟨i, hi⟩ := hc (z j k ω) ⟨hK j k ω, hr⟩
      have hb : projection (c i).axis (z j k ω) ∈ (c i).base := by
        rwa [quarterGrid_carrier_eq_preimage] at hi
      calc
        _ = load i j k ω := by simp [load, hit, hb, hr]
        _ ≤ _ := Finset.single_le_sum (f := fun i => load i j k ω)
          (fun _ _ => zero_le _) (Finset.mem_univ i)
  have same (i : Fin m) (j : Fin t) (ω : Ω) :
      (∑ k, load i j k ω) = ∑ k, load i ref k ω := by
    obtain ⟨σ, hσ⟩ := hswitch i j ω
    calc
      _ = ∑ k, load i ref (σ k) ω :=
        Finset.sum_congr rfl fun k _ => congrArg (hit i) (hσ k)
      _ = _ := Equiv.sum_comp σ (fun k => load i ref k ω)
  have lint {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
      (hf : ∀ i, Measurable (f i)) :
      (∫⁻ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [lintegral_add_left (hf i), ih]
  have entry (i : Fin m) (k : Fin n) :
      (∫⁻ ω, load i ref k ω ∂μ) =
        μ ((fun ω => projection (c i).axis (z ref k ω)) ⁻¹' (c i).base) := by
    let E : Set Ω := (fun ω => projection (c i).axis (z ref k ω)) ⁻¹' (c i).base
    have hE : MeasurableSet E :=
      ((projMeas i).comp (hz ref k)) (c i).measurable
    have heq : load i ref k = E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) := by
      funext ω
      by_cases hb : projection (c i).axis (z ref k ω) ∈ (c i).base
      · have hw : ω ∈ E := hb
        simp [load, hit, hb, hw]
      · have hw : ω ∉ E := hb
        simp [load, hit, hb, hw]
    change (∫⁻ ω, load i ref k ω ∂μ) = μ E
    rw [heq]
    simp [lintegral_indicator, hE]
  have row (i : Fin m) :
      (∫⁻ ω, ∑ k, load i ref k ω ∂μ) ≤ Measure.euclideanHausdorffMeasure 2 (c i).base := by
    calc
      _ = ∑ k, ∫⁻ ω, load i ref k ω ∂μ := lint Finset.univ _ (hm i ref)
      _ = _ := Finset.sum_congr rfl fun k _ => entry i k
      _ ≤ _ := hprice i (c i).base (c i).measurable
  have rowMeas (i : Fin m) : Measurable (fun ω => ∑ k, load i ref k ω) := by
    first
    | exact Finset.measurable_sum _ (fun k _ => hm i ref k)
    | exact Finset.measurable_fun_sum _ (fun k _ => hm i ref k)
    | fun_prop
  calc
    _ ≤ ∫⁻ ω, ∑ i, ∑ k, load i ref k ω ∂μ := by
      apply lintegral_mono
      intro ω
      refine iSup_le fun j => ?_
      calc
        _ ≤ ∑ k, ∑ i, load i j k ω := Finset.sum_le_sum fun k _ => point j k ω
        _ = ∑ i, ∑ k, load i j k ω := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => same i j ω
    _ = ∑ i, ∫⁻ ω, ∑ k, load i ref k ω ∂μ := lint Finset.univ _ rowMeas
    _ ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base :=
      Finset.sum_le_sum fun i _ => row i
    _ = ENNReal.ofReal (totalArea c) := by
      unfold totalArea
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl fun i _ =>
          (ENNReal.ofReal_toReal (c i).finite_area).symm
      · exact fun i _ => ENNReal.toReal_nonneg
```
