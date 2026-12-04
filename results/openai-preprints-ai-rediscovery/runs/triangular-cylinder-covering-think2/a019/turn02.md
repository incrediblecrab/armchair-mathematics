```lean
open scoped ENNReal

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
          (fun _ _ => zero_le) (Finset.mem_univ i)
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

set_option maxHeartbeats 2000000 in
/-- For a sampled rectangle, the first unit of rail savings requires a repair
on *both* diagonals; the second requires repairs at all four corners. Only the
main diagonal has to satisfy the Hausdorff pricing condition. -/
theorem rectangle_repair_pair_charge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (c : Fin m → Cylinder) {K R : Set Space}
    (hc : Covers (K \ R) c) (hR : MeasurableSet R)
    (z : Fin 2 → Fin 2 → Ω → Space)
    (hz : ∀ a b, Measurable (z a b))
    (hK : ∀ a b ω, z a b ω ∈ K)
    (hsides : ∀ i, (∀ a ω, ∃ r : ℝ, z a 1 ω = z a 0 ω + r • (c i).axis) ∨
      (∀ b ω, ∃ r : ℝ, z 1 b ω = z 0 b ω + r • (c i).axis))
    (hprice : ∀ (i : Fin m) (B : Set Space), MeasurableSet B →
      μ ((fun ω => projection (c i).axis (z 0 0 ω)) ⁻¹' B) +
      μ ((fun ω => projection (c i).axis (z 1 1 ω)) ⁻¹' B) ≤
        Measure.euclideanHausdorffMeasure 2 B) :
    let E := fun a b => z a b ⁻¹' R
    let D := (E 0 0 ∪ E 1 1) ∩ (E 0 1 ∪ E 1 0)
    let F := (E 0 0 ∩ E 1 1) ∩ (E 0 1 ∩ E 1 0)
    2 * μ Set.univ ≤ ENNReal.ofReal (totalArea c) + μ D + μ F := by
  classical
  intro E D F
  let flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let col (j k : Fin 2) := if j = 0 then k else flip k
  let Z (j k : Fin 2) := z k (col j k)
  have projStep (i : Fin m) {v w : Space}
      (h : ∃ r : ℝ, v = w + r • (c i).axis) :
      projection (c i).axis v = projection (c i).axis w := by
    obtain ⟨r, rfl⟩ := h
    simp [projection, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (c i).unit_axis, add_smul] <;> abel
  have sw (i : Fin m) (j : Fin 2) (ω : Ω) :
      ∃ σ : Equiv.Perm (Fin 2), ∀ k,
        projection (c i).axis (Z j k ω) = projection (c i).axis (Z 0 (σ k) ω) := by
    by_cases hj : j = 0
    · subst j
      exact ⟨Equiv.refl _, fun _ => rfl⟩
    · rcases hsides i with h | h
      · refine ⟨Equiv.refl _, ?_⟩
        intro k
        fin_cases k
        · simpa [Z, col, flip, hj] using projStep i (h 0 ω)
        · simpa [Z, col, flip, hj] using (projStep i (h 1 ω)).symm
      · refine ⟨flip, ?_⟩
        intro k
        fin_cases k
        · simpa [Z, col, flip, hj] using (projStep i (h 1 ω)).symm
        · simpa [Z, col, flip, hj] using projStep i (h 0 ω)
  let good (j : Fin 2) (ω : Ω) : ℝ≥0∞ :=
    ∑ k : Fin 2, Rᶜ.indicator (fun _ : Space => (1 : ℝ≥0∞)) (Z j k ω)
  have main : (∫⁻ ω, ⨆ j, good j ω ∂μ) ≤ ENNReal.ofReal (totalArea c) := by
    apply switching_completion_bound μ c hc Z 0 (fun j k => hz k (col j k))
      (fun j k => hK k (col j k)) sw
    intro i B hB
    simpa [Z, col, Fin.sum_univ_succ] using hprice i B hB
  let I (S : Set Ω) := S.indicator (fun _ : Ω => (1 : ℝ≥0∞))
  have hE (a b : Fin 2) : MeasurableSet (E a b) := hz a b hR
  have hD : MeasurableSet D := ((hE 0 0).union (hE 1 1)).inter ((hE 0 1).union (hE 1 0))
  have hF : MeasurableSet F := ((hE 0 0).inter (hE 1 1)).inter ((hE 0 1).inter (hE 1 0))
  have im (S : Set Ω) (hS : MeasurableSet S) : Measurable (I S) :=
    measurable_const.indicator hS
  have ii (S : Set Ω) (hS : MeasurableSet S) : (∫⁻ ω, I S ω ∂μ) = μ S := by
    simp [I, lintegral_indicator, hS]
  have audit (ω : Ω) : ∃ j, (2 : ℝ≥0∞) ≤ good j ω + I D ω + I F ω := by
    by_cases ha : z 0 0 ω ∈ R <;> by_cases hb : z 1 1 ω ∈ R <;>
      by_cases hu : z 0 1 ω ∈ R <;> by_cases hv : z 1 0 ω ∈ R
    all_goals
      first
      | refine ⟨0, ?_⟩
        norm_num [good, Z, col, flip, I, D, F, E, Set.indicator, Fin.sum_univ_succ, ha, hb, hu, hv]
        done
      | refine ⟨1, ?_⟩
        norm_num [good, Z, col, flip, I, D, F, E, Set.indicator, Fin.sum_univ_succ, ha, hb, hu, hv]
  calc
    _ = ∫⁻ _ : Ω, (2 : ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ ω, (⨆ j, good j ω) + I D ω + I F ω ∂μ := by
      apply lintegral_mono
      intro ω
      obtain ⟨j, hj⟩ := audit ω
      exact hj.trans (add_le_add (add_le_add (le_iSup (fun l => good l ω) j) le_rfl) le_rfl)
    _ = (∫⁻ ω, ⨆ j, good j ω ∂μ) + μ D + μ F := by
      rw [lintegral_add_right _ (im F hF), lintegral_add_right _ (im D hD), ii D hD, ii F hF]
    _ ≤ _ := add_le_add (add_le_add main le_rfl) le_rfl
```
