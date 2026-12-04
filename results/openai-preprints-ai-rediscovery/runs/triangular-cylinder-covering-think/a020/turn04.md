```lean
namespace ConeSweep

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem translate_preimage (S : Set Plane) (hS : MeasurableSet S) (z : Plane) :
    volume ((fun y : Plane => y + z) ⁻¹' S) = volume S := by
  have h := measurePreserving_add_right (volume : Measure Plane) z
  rw [← Measure.map_apply h.measurable hS, h.map_eq]

private theorem residual {ι : Type*} [Fintype ι]
    (K Q : Set Plane) (hK : MeasurableSet K) (v : ι → Plane) (b : ι → ℝ)
    (hv : ∀ i, v i ≠ 0)
    (hfit : ∀ x ∈ Q, ∀ s : Finset ι, x + (∑ j ∈ s, v j) ∈ K) :
    volume Q ≤ volume (K \ ⋃ i, {y : Plane | |2 * (inner ℝ y (v i) - b i)| < ‖v i‖ ^ 2}) := by
  classical
  let w (s : Finset ι) : Plane := ∑ j ∈ s, v j
  let C (s : Finset ι) : Set Plane := K ∩ ⋂ i,
    if i ∈ s then {y : Plane | ‖v i‖ ^ 2 ≤ 2 * (inner ℝ y (v i) - b i)}
    else {y : Plane | 2 * (inner ℝ y (v i) - b i) ≤ -(‖v i‖ ^ 2)}
  have hm (s : Finset ι) : MeasurableSet (C s) := by
    apply hK.inter
    apply MeasurableSet.iInter
    intro i
    split_ifs <;> apply measurableSet_le <;> fun_prop
  have hsign (s : Finset ι) (y : Plane) (hy : y ∈ C s) (i : ι) :
      (i ∈ s → ‖v i‖ ^ 2 ≤ 2 * (inner ℝ y (v i) - b i)) ∧
      (i ∉ s → 2 * (inner ℝ y (v i) - b i) ≤ -(‖v i‖ ^ 2)) := by
    have H := Set.mem_iInter.mp hy.2 i
    constructor
    · intro hi
      simpa only [if_pos hi, Set.mem_setOf_eq] using H
    · intro hi
      simpa only [if_neg hi, Set.mem_setOf_eq] using H
  have hd : Pairwise (fun s t : Finset ι => Disjoint (C s) (C t)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro y hs ht
    apply hst
    ext i
    have H := hsign s y hs i
    have J := hsign t y ht i
    have hp := pow_pos (norm_pos_iff.mpr (hv i)) 2
    constructor
    · intro hi
      by_contra hn
      linarith only [H.1 hi, J.2 hn, hp]
    · intro hi
      by_contra hn
      linarith only [J.1 hi, H.2 hn, hp]
  have hcov : Q ⊆ ⋃ s : Finset ι, (fun x : Plane => x + w s) ⁻¹' C s := by
    intro x hx
    let energy (s : Finset ι) := ‖x + w s‖ ^ 2 - 2 * (∑ j ∈ s, b j)
    obtain ⟨s, _, hs⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Finset ι)) energy Finset.univ_nonempty
    apply Set.mem_iUnion.mpr
    refine ⟨s, hfit x hx s, Set.mem_iInter.mpr ?_⟩
    intro i
    by_cases hi : i ∈ s
    · rw [if_pos hi]
      change ‖v i‖ ^ 2 ≤ 2 * (inner ℝ (x + w s) (v i) - b i)
      have he : x + w (s.erase i) = (x + w s) - v i := by
        apply eq_sub_iff_add_eq.mpr
        simpa only [w, add_assoc] using
          congrArg (fun z : Plane => x + z) (Finset.sum_erase_add s v hi)
      have H := hs (s.erase i) (Finset.mem_univ _)
      dsimp only [energy] at H
      rw [he, norm_sub_sq_real] at H
      linarith only [H, Finset.sum_erase_add s b hi]
    · rw [if_neg hi]
      change 2 * (inner ℝ (x + w s) (v i) - b i) ≤ -(‖v i‖ ^ 2)
      have he : x + w (insert i s) = (x + w s) + v i := by
        simp only [w, Finset.sum_insert hi]
        abel
      have H := hs (insert i s) (Finset.mem_univ _)
      dsimp only [energy] at H
      rw [he, norm_add_sq_real, Finset.sum_insert hi] at H
      linarith only [H]
  have hsafe : (⋃ s : Finset ι, C s) ⊆
      K \ ⋃ i, {y : Plane | |2 * (inner ℝ y (v i) - b i)| < ‖v i‖ ^ 2} := by
    intro y hy
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hy
    refine ⟨hs.1, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    change |2 * (inner ℝ y (v i) - b i)| < ‖v i‖ ^ 2 at hi
    obtain ⟨hl, hu⟩ := abs_lt.mp hi
    by_cases hmem : i ∈ s
    · exact (not_lt_of_ge ((hsign s y hs i).1 hmem)) hu
    · exact (not_lt_of_ge ((hsign s y hs i).2 hmem)) hl
  calc
    volume Q ≤ volume (⋃ s : Finset ι, (fun x : Plane => x + w s) ⁻¹' C s) := measure_mono hcov
    _ ≤ ∑' s : Finset ι, volume ((fun x : Plane => x + w s) ⁻¹' C s) := measure_iUnion_le _
    _ = ∑' s : Finset ι, volume (C s) := tsum_congr fun s => translate_preimage _ (hm s) _
    _ = volume (⋃ s : Finset ι, C s) := (measure_iUnion hd hm).symm
    _ ≤ _ := measure_mono hsafe

private theorem scale_area (t : ℝ) (S : Set Plane) :
    volume ((fun x : Plane => t • x) '' S) = ENNReal.ofReal (t ^ 2) * volume S := by
  let L : Plane →ₗ[ℝ] Plane := t • LinearMap.id
  change volume (L '' S) = _
  rw [Measure.addHaar_image_linearMap]
  simp [L, LinearMap.det_smul, Plane, abs_of_nonneg (sq_nonneg t)]

private theorem translate_image (S : Set Plane) (hS : MeasurableSet S) (z : Plane) :
    volume ((fun y : Plane => y + z) '' S) = volume S := by
  have he : (fun y : Plane => y + z) '' S = (fun y : Plane => y + (-z)) ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change x + z + -z ∈ S
      simpa using hx
    · intro hy
      exact ⟨y + -z, hy, by simp⟩
  rw [he, translate_preimage _ hS]

theorem cone_layer_cut {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Set Plane) (hQ : IsCompact Q) (hc : Convex ℝ Q)
    (harea : 0 < (volume Q).toReal) (t : ℝ) (ht : 0 < t)
    (v : ι → Plane) (b a : ι → ℝ) (hv : ∀ i, v i ≠ 0) (ha : ∀ i, 0 ≤ a i)
    (hchord : ∀ i, ∃ p ∈ Q, ∃ q ∈ Q, v i = a i • (q - p))
    (B : κ → Set Plane) (z : κ → Plane)
    (hB : ∀ j, MeasurableSet (B j)) (hf : ∀ j, volume (B j) ≠ ⊤)
    (cover : ∀ x ∈ Q, (∃ i, |2 * (inner ℝ x (v i) - b i)| < ‖v i‖ ^ 2) ∨
      ∃ j, t • x + z j ∈ B j) :
    t * (1 - ∑ i, a i) ≤ Real.sqrt ((∑ j, (volume (B j)).toReal) / (volume Q).toReal) := by
  classical
  let δ := 1 - ∑ i, a i
  change t * δ ≤ _
  by_cases hδ : 0 < δ
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hδ)).trans (Real.sqrt_nonneg _)
  choose p hp q hq he using hchord
  let d := ∑ i, a i • p i
  let core := (fun x : Plane => δ • x + d) '' Q
  let rest := Q \ ⋃ i, {x : Plane | |2 * (inner ℝ x (v i) - b i)| < ‖v i‖ ^ 2}
  have hres : volume core ≤ volume rest := by
    apply residual Q core hQ.measurableSet v b hv
    rintro _ ⟨x,hx,rfl⟩ s
    let Z (i : ι) : Plane := if i ∈ s then q i else p i
    let W : Option ι → ℝ
      | none => δ
      | some i => a i
    let Y : Option ι → Plane
      | none => x
      | some i => Z i
    have hW : ∀ j ∈ (Finset.univ : Finset (Option ι)), 0 ≤ W j := by
      intro j _
      cases j with
      | none => exact hδ.le
      | some i => exact ha i
    have hsum : (∑ j, W j) = 1 := by simp [Fintype.sum_option, W, δ]
    have hY : ∀ j ∈ (Finset.univ : Finset (Option ι)), Y j ∈ Q := by
      intro j _
      cases j with
      | none => exact hx
      | some i =>
        by_cases hi : i ∈ s
        · simpa [Y, Z, hi] using hq i
        · simpa [Y, Z, hi] using hp i
    have H : (∑ j, W j • Y j) ∈ Q := hc.sum_mem hW hsum hY
    rw [Fintype.sum_option] at H
    change δ • x + ∑ i, a i • Z i ∈ Q at H
    have hz : (∑ i, a i • Z i) = d + ∑ i ∈ s, v i := by
      calc
        _ = ∑ i, (a i • p i + (if i ∈ s then v i else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ s
          · simp only [Z, if_pos hi, he i, smul_sub]
            abel
          · simp [Z, hi]
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp [d]
    rw [hz, ← add_assoc] at H
    exact H
  have hcore : volume core = ENNReal.ofReal (δ ^ 2) * volume Q := by
    have hcomp : core = (fun y : Plane => y + d) '' ((fun x : Plane => δ • x) '' Q) := by
      simp only [core, Set.image_image]
    have hmeas : MeasurableSet ((fun x : Plane => δ • x) '' Q) :=
      (hQ.image (by fun_prop)).measurableSet
    rw [hcomp, translate_image _ hmeas, scale_area]
  have hsub : (fun x : Plane => t • x) '' rest ⊆
      ⋃ j, (fun y : Plane => y + z j) ⁻¹' B j := by
    rintro _ ⟨x,hx,rfl⟩
    rcases cover x hx.1 with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact False.elim (hx.2 (Set.mem_iUnion.mpr ⟨i,hi⟩))
    · exact Set.mem_iUnion.mpr ⟨j,hj⟩
  have H : ENNReal.ofReal (t ^ 2) * (ENNReal.ofReal (δ ^ 2) * volume Q) ≤
      ENNReal.ofReal (∑ j, (volume (B j)).toReal) := by
    calc
      _ ≤ ENNReal.ofReal (t ^ 2) * volume rest :=
        mul_le_mul_of_nonneg_left (hcore ▸ hres) (by exact bot_le)
      _ = volume ((fun x : Plane => t • x) '' rest) := (scale_area t rest).symm
      _ ≤ volume (⋃ j, (fun y : Plane => y + z j) ⁻¹' B j) := measure_mono hsub
      _ ≤ ∑' j, volume ((fun y : Plane => y + z j) ⁻¹' B j) := measure_iUnion_le _
      _ = ∑ j, volume (B j) := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun j _ => translate_preimage _ (hB j) _
      _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_toReal (hf j)).symm
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  have hn : 0 ≤ ∑ j, (volume (B j)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t),
    ENNReal.toReal_ofReal (sq_nonneg δ), ENNReal.toReal_ofReal hn] at H'
  have hs : (t * δ)^2 ≤ (∑ j, (volume (B j)).toReal) / (volume Q).toReal := by
    apply (le_div_iff₀ harea).mpr
    nlinarith only [H']
  simpa only [Real.sqrt_sq (mul_nonneg ht.le hδ.le)] using Real.sqrt_le_sqrt hs

/-- With distinct prices `α, β` for the two parts of the cover, only layers
above the balancing height `θ = α / (α + β)` need to be tested. -/
theorem cone_mixed_weighted {κ : Type*} [Fintype κ]
    (Q : Set Plane) (hQ : IsCompact Q) (hc : Convex ℝ Q)
    (harea : 0 < (volume Q).toReal) (D : ℝ) (hD : 0 < D)
    (B : κ → Set Plane) (z : ℝ → κ → Plane)
    (hB : ∀ j, MeasurableSet (B j)) (hf : ∀ j, volume (B j) ≠ ⊤)
    (α β θ : ℝ) (hα : 0 < α) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hbal : α * (1 - θ) = β * θ)
    (W : ℝ → ℝ) (hw : ∀ t ∈ Icc 0 θ, 0 ≤ W t)
    (hi₁ : IntervalIntegrable W volume 0 θ)
    (hi₂ : IntervalIntegrable W volume θ 1)
    (layers : ∀ t ∈ Icc θ 1,
      ∃ (n : ℕ) (v : Fin n → Plane) (b : Fin n → ℝ),
        (∀ i, v i ≠ 0) ∧
        (∀ i, ∃ p ∈ Q, ∃ q ∈ Q, v i = (‖v i‖ / D) • (q - p)) ∧
        t * (∑ i, ‖v i‖ / D) ≤ W t ∧
        ∀ x ∈ Q, (∃ i, |2 * (inner ℝ x (v i) - b i)| < ‖v i‖ ^ 2) ∨
          ∃ j, t • x + z t j ∈ B j) :
    let R := (∑ j, (volume (B j)).toReal) / (volume Q).toReal
    α * (1 - θ) + β * (Real.sqrt R - θ)^2 ≤
      2 * α * (∫ t in (0 : ℝ)..1, W t) + β * R := by
  intro R
  have hR : 0 ≤ R := div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) harea.le
  have hline (t : ℝ) (ht : t ∈ Icc θ 1) : t - Real.sqrt R ≤ W t := by
    obtain ⟨n,v,b,hv,hch,hw',hcov⟩ := layers t ht
    have H := cone_layer_cut Q hQ hc harea t (hθ.trans_le ht.1) v b
      (fun i => ‖v i‖ / D) hv (fun i => div_nonneg (norm_nonneg _) hD.le)
      hch B (z t) hB hf hcov
    change t * (1 - ∑ i, ‖v i‖ / D) ≤ Real.sqrt R at H
    linarith only [H,hw']
  have hn : 0 ≤ ∫ t in (0 : ℝ)..θ, W t :=
    intervalIntegral.integral_nonneg hθ.le hw
  have hid : IntervalIntegrable (fun t : ℝ => t) volume θ 1 :=
    continuous_id.intervalIntegrable _ _
  have hconst : IntervalIntegrable (fun _ : ℝ => Real.sqrt R) volume θ 1 :=
    continuous_const.intervalIntegrable _ _
  have hm : (∫ t : ℝ in θ..1, t - Real.sqrt R) ≤ ∫ t in θ..1, W t :=
    intervalIntegral.integral_mono_on hθ₁ (hid.sub hconst) hi₂ hline
  have hmoment : (∫ t : ℝ in θ..1, t) = (1 - θ^2)/2 := by
    calc
      _ = ∫ t : ℝ in θ..1, t^1 := by simp
      _ = _ := by rw [integral_pow] <;> norm_num <;> ring
  have he : (∫ t : ℝ in θ..1, t - Real.sqrt R) =
      (1 - θ^2)/2 - (1 - θ) * Real.sqrt R := by
    simp only [intervalIntegral.integral_sub hid hconst, intervalIntegral.integral_const,
      hmoment, smul_eq_mul]
  rw [he] at hm
  have hI : (1 - θ^2)/2 - (1 - θ) * Real.sqrt R ≤ ∫ t in (0 : ℝ)..1, W t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    linarith only [hn, hm]
  calc
    _ = 2 * α * ((1 - θ^2)/2 - (1 - θ) * Real.sqrt R) + β * R := by
      linear_combination (2 * Real.sqrt R - θ) * hbal + β * (Real.sq_sqrt hR)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hI (by positivity)) le_rfl

theorem cone_mixed_half {κ : Type*} [Fintype κ]
    (Q : Set Plane) (hQ : IsCompact Q) (hc : Convex ℝ Q)
    (harea : 0 < (volume Q).toReal) (D : ℝ) (hD : 0 < D)
    (B : κ → Set Plane) (z : ℝ → κ → Plane)
    (hB : ∀ j, MeasurableSet (B j)) (hf : ∀ j, volume (B j) ≠ ⊤)
    (W : ℝ → ℝ) (hw : ∀ t ∈ Icc (0:ℝ) (1/2), 0 ≤ W t)
    (hi₁ : IntervalIntegrable W volume 0 (1/2))
    (hi₂ : IntervalIntegrable W volume (1/2) 1)
    (layers : ∀ t ∈ Icc (1/2 : ℝ) 1,
      ∃ (n : ℕ) (v : Fin n → Plane) (b : Fin n → ℝ),
        (∀ i, v i ≠ 0) ∧
        (∀ i, ∃ p ∈ Q, ∃ q ∈ Q, v i = (‖v i‖ / D) • (q - p)) ∧
        t * (∑ i, ‖v i‖ / D) ≤ W t ∧
        ∀ x ∈ Q, (∃ i, |2 * (inner ℝ x (v i) - b i)| < ‖v i‖ ^ 2) ∨
          ∃ j, t • x + z t j ∈ B j) :
    let R := (∑ j, (volume (B j)).toReal) / (volume Q).toReal
    1/2 + (Real.sqrt R - 1/2)^2 ≤ 2 * (∫ t in (0 : ℝ)..1, W t) + R := by
  simpa only [one_mul, mul_one, show 1 - (1/2 : ℝ) = 1/2 by norm_num] using
    (cone_mixed_weighted Q hQ hc harea D hD B z hB hf 1 1 (1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) W hw hi₁ hi₂ layers)

end ConeSweep
```
