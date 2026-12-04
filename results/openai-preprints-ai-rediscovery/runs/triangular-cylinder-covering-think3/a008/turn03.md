```lean
open scoped ENNReal

private theorem lattice_tile_lintegral
    {E I : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Countable I]
    (μ : Measure E)
    (htrans : ∀ a : E, MeasurePreserving (fun t : E => a + t) μ μ)
    (l : I → E) (D : Set E) (hD : MeasurableSet D)
    (hrep : ∀ p : E, ∃! k : I, p - l k ∈ D)
    (f : E → ℝ≥0∞) (hf : Measurable f) (x : E) :
    (∫⁻ t in D, ∑' k : I, f (x + t + l k) ∂μ) = ∫⁻ p, f p ∂μ := by
  classical
  let V (k : I) := {p : E | p - (x + l k) ∈ D}
  have hV (k : I) : MeasurableSet (V k) :=
    (continuous_id.sub continuous_const).measurable hD
  have row (k : I) :
      (∫⁻ t in D, f (x + t + l k) ∂μ) = ∫⁻ p, (V k).indicator f p ∂μ := by
    have hm (t : E) : (x + l k) + t ∈ V k ↔ t ∈ D := by
      change (x + l k) + t - (x + l k) ∈ D ↔ _
      simp
    calc
      _ = ∫⁻ t, (V k).indicator f ((x + l k) + t) ∂μ := by
        rw [← lintegral_indicator hD]
        apply lintegral_congr
        intro t
        by_cases ht : t ∈ D
        · rw [indicator_of_mem ht, indicator_of_mem ((hm t).2 ht), add_right_comm x t (l k)]
        · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht ((hm t).1 h))]
      _ = ∫⁻ p, (V k).indicator f p ∂Measure.map (fun t : E => (x + l k) + t) μ :=
        (lintegral_map (hf.indicator (hV k)) (htrans (x + l k)).measurable).symm
      _ = _ := by rw [(htrans (x + l k)).map_eq]
  have pieces (p : E) : (∑' k : I, (V k).indicator f p) = f p := by
    have hm (k : I) : p ∈ V k ↔ p - x - l k ∈ D := by
      change p - (x + l k) ∈ D ↔ _
      rw [show p - (x + l k) = p - x - l k by abel]
    obtain ⟨j, hj, hu⟩ := hrep (p - x)
    rw [tsum_eq_single j, indicator_of_mem ((hm j).2 hj)]
    intro k hk
    exact indicator_of_notMem (fun h => hk (hu k ((hm k).1 h))) _
  calc
    _ = ∑' k : I, ∫⁻ t in D, f (x + t + l k) ∂μ := by
      apply lintegral_tsum
      intro k
      exact (hf.comp (by fun_prop : Measurable (fun t : E => x + t + l k))).aemeasurable
    _ = ∑' k : I, ∫⁻ p, (V k).indicator f p ∂μ := tsum_congr row
    _ = ∫⁻ p, ∑' k : I, (V k).indicator f p ∂μ :=
      (lintegral_tsum (fun k => (hf.indicator (hV k)).aemeasurable)).symm
    _ = _ := by simp_rw [pieces]

theorem uniform_cube_projected_lattice_counts
    (q : (Fin 3 → ℝ) →L[ℝ] (ℝ × ℝ))
    (r : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hqr : ∀ y, q (r y) = y)
    (hint : ∀ k : Fin 3 → ℤ, ∃ j : ℤ × ℤ,
      q (fun a => (k a : ℝ)) = ((j.1 : ℝ), (j.2 : ℝ)))
    (x : ℝ × ℝ) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∫⁻ t in {v : Fin 3 → ℝ | ∀ a, v a ∈ Ico (0 : ℝ) 1},
      ∑' k : ℤ × ℤ, B.indicator (fun _ => (1 : ℝ≥0∞))
        (x + q t + ((k.1 : ℝ), (k.2 : ℝ)))) = volume B := by
  classical
  let C := {v : Fin 3 → ℝ | ∀ a, v a ∈ Ico (0 : ℝ) 1}
  let U := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  let L (k : Fin 3 → ℤ) : Fin 3 → ℝ := fun a => (k a : ℝ)
  let Z (k : ℤ × ℤ) : ℝ × ℝ := ((k.1 : ℝ), (k.2 : ℝ))
  have floorCell (a : ℝ) (k : ℤ) :
      a - (k : ℝ) ∈ Ico (0 : ℝ) 1 ↔ ⌊a⌋ = k := by
    rw [Int.floor_eq_iff]
    change (0 ≤ a - (k : ℝ) ∧ a - (k : ℝ) < 1) ↔ _
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hC : MeasurableSet C := by
    have he : C = ⋂ a : Fin 3, (fun v : Fin 3 → ℝ => v a) ⁻¹' Ico (0 : ℝ) 1 := by
      ext v
      simp [C]
    rw [he]
    exact MeasurableSet.iInter fun a => (measurable_pi_apply a) measurableSet_Ico
  have hCvol : volume C = 1 := by
    have he : C = Set.pi univ (fun _ : Fin 3 => Ico (0 : ℝ) 1) := by
      ext v
      simp [C, Set.mem_pi]
    rw [he]
    change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) _ = 1
    simp [Measure.pi_pi, Real.volume_Ico]
  have hU : MeasurableSet U := measurableSet_Ico.prod measurableSet_Ico
  have hUvol : volume U = 1 := by
    change (volume.prod volume) (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = 1
    simp [Measure.prod_prod, Real.volume_Ico]
  have repC (t : Fin 3 → ℝ) : ∃! k : Fin 3 → ℤ, t - L k ∈ C := by
    refine ⟨fun a => ⌊t a⌋, ?_, ?_⟩
    · intro a
      exact (floorCell (t a) _).2 rfl
    · intro k hk
      funext a
      exact ((floorCell (t a) (k a)).1 (hk a)).symm
  have repU (y : ℝ × ℝ) : ∃! k : ℤ × ℤ, y - Z k ∈ U := by
    refine ⟨(⌊y.1⌋, ⌊y.2⌋), ⟨(floorCell _ _).2 rfl, (floorCell _ _).2 rfl⟩, ?_⟩
    intro k hk
    exact Prod.ext ((floorCell y.1 k.1).1 hk.1).symm ((floorCell y.2 k.2).1 hk.2).symm
  let f := B.indicator (fun _ => (1 : ℝ≥0∞))
  let N (y : ℝ × ℝ) := ∑' k : ℤ × ℤ, f (y + Z k)
  have hf : Measurable f := measurable_const.indicator hB
  have hN : Measurable N := Measurable.tsum fun k =>
    hf.comp (show Measurable (fun y : ℝ × ℝ => y + Z k) from
      measurable_id.add measurable_const)
  have plane (y : ℝ × ℝ) : (∫⁻ s in U, N (y + s)) = volume B := by
    calc
      _ = ∫⁻ p, f p := lattice_tile_lintegral volume (measurePreserving_add_left volume)
        Z U hU repU f hf y
      _ = _ := by simp [f, lintegral_indicator hB]
  have shiftN (y : ℝ × ℝ) (j : ℤ × ℤ) : N (y + Z j) = N y := by
    let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
      { toFun := fun k => j + k
        invFun := fun k => -j + k
        left_inv := fun k => by simp
        right_inv := fun k => by simp }
    have he (k : ℤ × ℤ) : Z (e k) = Z j + Z k := by
      exact Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)
    calc
      _ = ∑' k : ℤ × ℤ, f (y + Z (e k)) := by
        apply tsum_congr
        intro k
        rw [he, add_assoc]
      _ = N y := e.tsum_eq (fun k => f (y + Z k))
  let G (t : Fin 3 → ℝ) := N (x + q t)
  have hG : Measurable G := hN.comp (measurable_const.add q.continuous.measurable)
  have per (t : Fin 3 → ℝ) (k : Fin 3 → ℤ) : G (t + L k) = G t := by
    obtain ⟨j, hj⟩ := hint k
    change N (x + q (t + L k)) = N (x + q t)
    rw [map_add, show q (L k) = Z j from hj, ← add_assoc, shiftN]
  have unwrap (t : Fin 3 → ℝ) :
      (∑' k : Fin 3 → ℤ, C.indicator G (t + L k)) = G t := by
    obtain ⟨j, hj, hu⟩ := repC t
    have hn (k : Fin 3 → ℤ) : t + L (-k) = t - L k := by
      funext a
      simp [L, sub_eq_add_neg]
    have hj' : t + L (-j) ∈ C := by rwa [hn]
    rw [tsum_eq_single (-j), indicator_of_mem hj', per]
    intro k hk
    apply indicator_of_notMem
    intro hh
    have hh' : t - L (-k) ∈ C := by rwa [← hn, neg_neg]
    exact hk (by simpa using congrArg (fun w : Fin 3 → ℤ => -w) (hu (-k) hh'))
  have translate (v : Fin 3 → ℝ) : (∫⁻ t in C, G (v + t)) = ∫⁻ t in C, G t := by
    have H := lattice_tile_lintegral volume (measurePreserving_add_left volume)
      L C hC repC (C.indicator G) (hG.indicator hC) v
    simpa only [unwrap, lintegral_indicator hC] using H
  let μ := (volume : Measure (Fin 3 → ℝ)).restrict C
  let η := (volume : Measure (ℝ × ℝ)).restrict U
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, hCvol]⟩
  letI : IsProbabilityMeasure η := ⟨by simp [η, hUvol]⟩
  let H (p : (Fin 3 → ℝ) × (ℝ × ℝ)) := G (r p.2 + p.1)
  have hm : Measurable H := hG.comp ((r.continuous.measurable.comp measurable_snd).add measurable_fst)
  have innerCube (s : ℝ × ℝ) : (∫⁻ t, H (t, s) ∂μ) = ∫⁻ t, G t ∂μ := translate (r s)
  have innerPlane (t : Fin 3 → ℝ) : (∫⁻ s, H (t, s) ∂η) = volume B := by
    change (∫⁻ s in U, N (x + q (r s + t))) = _
    simpa only [map_add, hqr, add_assoc, add_left_comm, add_comm] using plane (x + q t)
  change (∫⁻ t, G t ∂μ) = volume B
  calc
    _ = ∫⁻ p, H p ∂μ.prod η := by
      rw [lintegral_prod_symm _ hm.aemeasurable]
      simp_rw [innerCube]
      simp
    _ = _ := by
      rw [lintegral_prod _ hm.aemeasurable]
      simp_rw [innerPlane]
      simp
```
