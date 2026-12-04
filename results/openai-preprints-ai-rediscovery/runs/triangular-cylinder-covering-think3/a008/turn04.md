```lean
open scoped ENNReal

namespace GridCover

theorem complementary_offset_thresholds (x : Fin 4 → ℝ) (z : Fin 4 → ℤ)
    (hz : ∑ j, z j = 0) :
    (256 : ℤ) ≤ (128 + 8 * ((∑ j, ⌊x j⌋) + 2)) +
      (128 + 8 * ((∑ j, ⌊(z j : ℝ) - x j⌋) + 2)) := by
  have row (j : Fin 4) : z j - 1 ≤ ⌊x j⌋ + ⌊(z j : ℝ) - x j⌋ := by
    have h : (z j : ℝ) < (⌊x j⌋ : ℝ) + (⌊(z j : ℝ) - x j⌋ : ℝ) + 2 := by
      linarith only [Int.lt_floor_add_one (x j), Int.lt_floor_add_one ((z j : ℝ) - x j)]
    have hi : z j < ⌊x j⌋ + ⌊(z j : ℝ) - x j⌋ + 2 := by exact_mod_cast h
    omega
  have h : (-4 : ℤ) ≤ (∑ j, ⌊x j⌋) + ∑ j, ⌊(z j : ℝ) - x j⌋ := by
    simpa [Finset.sum_sub_distrib, Finset.sum_add_distrib, hz] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => row j)
  omega

private theorem tile_integral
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

private theorem cube_count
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
      _ = ∫⁻ p, f p := tile_integral volume (measurePreserving_add_left volume)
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
    have H := tile_integral volume (measurePreserving_add_left volume)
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

theorem antithetic_finite_grid_cover_rounding
    {m : ℕ}
    (q : Fin m → (Fin 3 → ℝ) →L[ℝ] (ℝ × ℝ))
    (r : Fin m → (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hqr : ∀ i y, q i (r i y) = y)
    (Q : Fin m → (Fin 3 → ℤ) → ℤ × ℤ)
    (hQ : ∀ i k, q i (fun a => (k a : ℝ)) =
      (((Q i k).1 : ℝ), ((Q i k).2 : ℝ)))
    (F : Finset (Fin 3 → ℤ)) (K : Set (Fin 3 → ℝ))
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (hc : ∀ p ∈ K, ∃ i, q i p ∈ B i) (w : Fin m → ℕ)
    (T : Set (Fin 3 → ℝ))
    (hT : ∀ᵐ t ∂(volume.restrict {v : Fin 3 → ℝ | ∀ a, v a ∈ Ico (0 : ℝ) 1}), t ∈ T) :
    ∃ t : Fin 3 → ℝ, (∀ a, t a ∈ Ico (0 : ℝ) 1) ∧ t ∈ T ∧
      ∃ A D : Fin m → Finset (ℤ × ℤ),
        (∀ k ∈ F, t + (fun a => (k a : ℝ)) ∈ K → ∃ i, Q i k ∈ A i) ∧
        (∀ k ∈ F, (1 - t) + (fun a => (k a : ℝ)) ∈ K → ∃ i, Q i k ∈ D i) ∧
        (((∑ i, w i * (A i).card) + (∑ i, w i * (D i).card) : ℕ) : ℝ≥0∞) ≤
          2 * ∑ i, (w i : ℝ≥0∞) * volume (B i) := by
  classical
  let C := {v : Fin 3 → ℝ | ∀ a, v a ∈ Ico (0 : ℝ) 1}
  let μ := (volume : Measure (Fin 3 → ℝ)).restrict C
  have he : C = Set.pi univ (fun _ : Fin 3 => Ico (0 : ℝ) 1) := by
    ext v
    simp [C, Set.mem_pi]
  have hCvol : volume C = 1 := by
    rw [he]
    change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) _ = 1
    simp [Measure.pi_pi, Real.volume_Ico]
  have hC : MeasurableSet C := by
    have e : C = ⋂ a : Fin 3, (fun v : Fin 3 → ℝ => v a) ⁻¹' Ico (0 : ℝ) 1 := by
      ext v
      simp [C]
    rw [e]
    exact MeasurableSet.iInter fun a => (measurable_pi_apply a) measurableSet_Ico
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, hCvol]⟩
  have hgood : ∀ᵐ t ∂μ, t ∈ C ∩ T := (ae_restrict_mem hC).and hT
  let Z (k : ℤ × ℤ) : ℝ × ℝ := ((k.1 : ℝ), (k.2 : ℝ))
  let A (t : Fin 3 → ℝ) (i : Fin m) :=
    (F.image (Q i)).filter (fun k => q i t + Z k ∈ B i)
  have hits (t : Fin 3 → ℝ) (k) (hk : k ∈ F)
      (hp : t + (fun a => (k a : ℝ)) ∈ K) : ∃ i, Q i k ∈ A t i := by
    obtain ⟨i, hi⟩ := hc _ hp
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk, ?_⟩⟩
    simpa only [map_add, hQ, Z] using hi
  let N (i : Fin m) (y : ℝ × ℝ) :=
    ∑' k : ℤ × ℤ, (B i).indicator (fun _ => (1 : ℝ≥0∞)) (y + Z k)
  have hN (i : Fin m) : Measurable (N i) := Measurable.tsum fun k =>
    (measurable_const.indicator (hB i)).comp
      (show Measurable (fun y : ℝ × ℝ => y + Z k) from measurable_id.add measurable_const)
  have one (t : Fin 3 → ℝ) (i : Fin m) : ((A t i).card : ℝ≥0∞) ≤ N i (q i t) := by
    calc
      _ = ∑ k ∈ A t i, (B i).indicator (fun _ => (1 : ℝ≥0∞)) (q i t + Z k) := by
        symm
        calc
          _ = ∑ _k ∈ A t i, (1 : ℝ≥0∞) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk' : q i t + Z k ∈ B i := (Finset.mem_filter.mp hk).2
            exact indicator_of_mem hk' _
          _ = _ := by simp
      _ ≤ _ := by
        unfold N
        first
        | exact ENNReal.sum_le_tsum _ _
        | exact ENNReal.sum_le_tsum _
        | exact ENNReal.summable.sum_le_tsum _ (fun _ _ => zero_le _)
        | exact?
  let M (t : Fin 3 → ℝ) := ∑ i, w i * (A t i).card
  let d (t : Fin 3 → ℝ) := ∑ i, (w i : ℝ≥0∞) * N i (q i t)
  have hMd (t : Fin 3 → ℝ) : (M t : ℝ≥0∞) ≤ d t := by
    dsimp only [M, d]
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_left' (one t i) _
  have md : Measurable d := by
    have aux (s : Finset (Fin m)) :
        Measurable (fun t => ∑ i ∈ s, (w i : ℝ≥0∞) * N i (q i t)) := by
      induction s using Finset.induction_on with
      | empty => simpa using (measurable_const : Measurable (fun _ : Fin 3 → ℝ => (0 : ℝ≥0∞)))
      | insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using
          ((measurable_const (a := (w i : ℝ≥0∞))).mul
            ((hN i).comp (q i).continuous.measurable)).add ih
    exact aux Finset.univ
  have agg (g : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hg : Measurable g)
      (rows : ∀ i, (∫⁻ t, N i (q i (g t)) ∂μ) = volume (B i)) :
      (∫⁻ t, d (g t) ∂μ) = ∑ i, (w i : ℝ≥0∞) * volume (B i) := by
    have hh (i : Fin m) : Measurable (fun t => N i (q i (g t))) :=
      (hN i).comp ((q i).continuous.measurable.comp hg)
    have aux (s : Finset (Fin m)) :
        (∫⁻ t, ∑ i ∈ s, (w i : ℝ≥0∞) * N i (q i (g t)) ∂μ) =
          ∑ i ∈ s, (w i : ℝ≥0∞) * volume (B i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        rw [lintegral_add_left (measurable_const.mul (hh i)), ih,
          lintegral_const_mul _ (hh i), rows]
    exact aux Finset.univ
  have plus : (∫⁻ t, d t ∂μ) = ∑ i, (w i : ℝ≥0∞) * volume (B i) := by
    apply agg id measurable_id
    intro i
    simpa only [id_eq, μ, C, N, Z, zero_add] using
      cube_count (q i) (r i) (hqr i) (fun k => ⟨Q i k, hQ i k⟩) 0 (B i) (hB i)
  have minus : (∫⁻ t, d (1 - t) ∂μ) = ∑ i, (w i : ℝ≥0∞) * volume (B i) := by
    apply agg (fun t => 1 - t) (measurable_const.sub measurable_id)
    intro i
    have hr : ∀ y, (-q i) ((-r i) y) = y := by
      intro y
      change -(q i (-(r i y))) = y
      rw [map_neg, neg_neg, hqr]
    have hneg (k : Fin 3 → ℤ) : ∃ j : ℤ × ℤ,
        (-q i) (fun a => (k a : ℝ)) = ((j.1 : ℝ), (j.2 : ℝ)) := by
      refine ⟨(-((Q i k).1), -((Q i k).2)), ?_⟩
      change -(q i (fun a => (k a : ℝ))) = _
      rw [hQ]
      simp
    simpa only [μ, C, N, Z, map_sub, sub_eq_add_neg, ContinuousLinearMap.neg_apply] using
      cube_count (-q i) (-r i) hr hneg (q i 1) (B i) (hB i)
  let score (t : Fin 3 → ℝ) := M t + M (1 - t)
  have hex : ∃ n : ℕ, ∃ t ∈ C ∩ T, score t = n := by
    obtain ⟨t, ht⟩ := hgood.exists
    exact ⟨score t, t, ht, rfl⟩
  let n := Nat.find hex
  obtain ⟨t, ht, het⟩ : ∃ t ∈ C ∩ T, score t = n := Nat.find_spec hex
  refine ⟨t, ht.1, ht.2, A t, A (1 - t), hits t, hits (1 - t), ?_⟩
  change (score t : ℝ≥0∞) ≤ _
  rw [het, two_mul]
  calc
    (n : ℝ≥0∞) = ∫⁻ _ : Fin 3 → ℝ, (n : ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ y, d y + d (1 - y) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hgood] with y hy
      have hn : n ≤ score y := Nat.find_min' hex ⟨y, hy, rfl⟩
      calc
        (n : ℝ≥0∞) ≤ (score y : ℝ≥0∞) := by exact_mod_cast hn
        _ = (M y : ℝ≥0∞) + (M (1 - y) : ℝ≥0∞) := Nat.cast_add _ _
        _ ≤ _ := add_le_add (hMd y) (hMd (1 - y))
    _ = _ := by rw [lintegral_add_left md, plus, minus]

end GridCover
```
