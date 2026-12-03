```lean
-- Four caps cut from the radius √2 r ball can be priced against the four
-- sides of a square: the reference caps are disjoint, even if the actual
-- caps overlap. For the regular tetrahedron with vertices (±1,±1,±1) of
-- sign product +1, r = 1/√3, so the resulting certificate targets 4/3.
set_option maxHeartbeats 800000 in
theorem fourFacet_square_bound_of_disk_certificate
    (r : ℝ) (hr : 0 ≤ r) (μ : Measure Space) [IsFiniteMeasure μ]
    (e f : Space) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hcap : ∀ u : Space, ‖u‖ = 1 →
      μ {x : Space | r < inner ℝ u x} = μ {x : Space | r < inner ℝ e x})
    (hpair : Measure.map (fun x : Space => (inner ℝ e x, inner ℝ f x)) μ =
      (volume : Measure (ℝ × ℝ)).restrict {p | p.1^2 + p.2^2 ≤ 2*r^2})
    {K : Set Space} (n : Fin 4 → Space) (hn : ∀ i, ‖n i‖ = 1)
    (hK : {x : Space | ∀ i, inner ℝ (n i) x ≤ r} ⊆ K)
    {m : ℕ} {c : Fin m → Cylinder} (hc : Covers K c)
    (hd : ∀ i, Measure.map (projection (c i).axis) μ ≤
      Measure.euclideanHausdorffMeasure 2) :
    4*r^2 ≤ totalArea c := by
  classical
  let F : Space → ℝ × ℝ := fun x => (inner ℝ e x, inner ℝ f x)
  let D : Set (ℝ × ℝ) := {p | p.1^2 + p.2^2 ≤ 2*r^2}
  let Q : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r
  let T := F ⁻¹' D
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have hD : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hLaw : Measure.map F μ = volume.restrict D := hpair
  have hnull : μ Tᶜ = 0 := by
    change μ (F ⁻¹' Dᶜ) = 0
    rw [← Measure.map_apply hF hD.compl, hLaw, Measure.restrict_apply hD.compl]
    simp
  have hrest : μ.restrict T = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
  let d : Fin 4 → Space := ![e, -e, f, -f]
  have hdu (i : Fin 4) : ‖d i‖ = 1 := by
    fin_cases i <;> simp [d, he, hf]
  let cap (u : Space) := {x : Space | r < inner ℝ u x}
  have hcm (u : Space) : MeasurableSet (cap u) :=
    measurableSet_lt measurable_const (by fun_prop)
  let A (i : Fin 4) := cap (n i)
  let B (i : Fin 4) := cap (d i) ∩ T
  have hBm (i : Fin 4) : MeasurableSet (B i) :=
    (hcm _).inter (hD.preimage hF)
  have heq (i : Fin 4) : μ (A i) = μ (B i) := by
    calc
      _ = μ (cap (d i)) := (hcap _ (hn i)).trans (hcap _ (hdu i)).symm
      _ = μ.restrict T (cap (d i)) := by rw [hrest]
      _ = _ := Measure.restrict_apply (hcm _)
  have hdis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi : r < inner ℝ (d i) x := hxi.1
    have hj : r < inner ℝ (d j) x := hxj.1
    have ht : (inner ℝ e x)^2 + (inner ℝ f x)^2 ≤ 2*r^2 := hxi.2
    have hxy : |inner ℝ e x| ≤ r ∨ |inner ℝ f x| ≤ r := by
      by_contra! H
      have h₁ := mul_pos (sub_pos.mpr H.1)
        (show 0 < |inner ℝ e x| + r by linarith [H.1])
      have h₂ := mul_pos (sub_pos.mpr H.2)
        (show 0 < |inner ℝ f x| + r by linarith [H.2])
      nlinarith only [ht, h₁, h₂, sq_abs (inner ℝ e x), sq_abs (inner ℝ f x)]
    rcases hxy with hh | hh <;> obtain ⟨hl, hu⟩ := abs_le.mp hh <;>
      fin_cases i <;> fin_cases j <;>
      first
      | exact hij rfl
      | (norm_num [d, inner_neg_left] at hi hj <;> linarith only [hi, hj, hl, hu, hr])
  have hbad : μ (⋃ i, A i) ≤ μ (⋃ i, B i) := by
    calc
      _ ≤ ∑' i, μ (A i) := measure_iUnion_le _
      _ = ∑' i, μ (B i) := by simp_rw [heq]
      _ = _ := (measure_iUnion hdis hBm).symm
  have hQD : Q ⊆ D := by
    rintro ⟨x,y⟩ h
    have hx : -r ≤ x ∧ x ≤ r := h.1
    have hy : -r ≤ y ∧ y ≤ r := h.2
    change x^2 + y^2 ≤ 2*r^2
    nlinarith only [
      mul_nonneg (show 0 ≤ r+x by linarith [hx.1]) (sub_nonneg.mpr hx.2),
      mul_nonneg (show 0 ≤ r+y by linarith [hy.1]) (sub_nonneg.mpr hy.2)]
  have hmass : μ (F ⁻¹' Q) = ENNReal.ofReal (4*r^2) := by
    rw [← Measure.map_apply hF hQ, hLaw, Measure.restrict_apply hQ,
      Set.inter_eq_left.mpr hQD]
    change ((volume : Measure ℝ).prod volume) (Icc (-r) r ×ˢ Icc (-r) r) = _
    simp only [Measure.prod_prod, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (show 0 ≤ r - -r by linarith)]
    congr 1 <;> ring
  have hμ : ENNReal.ofReal (4*r^2) ≤ ENNReal.ofReal (totalArea c) := by
    calc
      _ = μ (F ⁻¹' Q) := hmass.symm
      _ ≤ μ ((⋃ i, B i)ᶜ) := by
        apply measure_mono
        intro x hx hxb
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxb
        have h₁ : -r ≤ inner ℝ e x ∧ inner ℝ e x ≤ r := hx.1
        have h₂ : -r ≤ inner ℝ f x ∧ inner ℝ f x ≤ r := hx.2
        have H : r < inner ℝ (d i) x := hi.1
        fin_cases i <;> norm_num [d, inner_neg_left] at H <;>
          linarith only [H, h₁.1, h₁.2, h₂.1, h₂.2]
      _ = μ univ - μ (⋃ i, B i) :=
        measure_compl (MeasurableSet.iUnion hBm) (measure_ne_top μ _)
      _ ≤ μ univ - μ (⋃ i, A i) := tsub_le_tsub_left hbad _
      _ = μ ((⋃ i, A i)ᶜ) :=
        (measure_compl (MeasurableSet.iUnion fun i => hcm (n i)) (measure_ne_top μ _)).symm
      _ ≤ μ K := by
        apply measure_mono
        intro x hx
        apply hK
        intro i
        exact le_of_not_gt fun H => hx (Set.mem_iUnion.mpr ⟨i, H⟩)
      _ ≤ _ := cover_bound_of_dominated_projections hc μ hd
  have hta : 0 ≤ totalArea c := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ 4*r^2 by positivity),
    ENNReal.toReal_ofReal hta] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
```
