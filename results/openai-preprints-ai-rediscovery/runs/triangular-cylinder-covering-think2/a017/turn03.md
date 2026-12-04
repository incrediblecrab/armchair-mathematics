```lean
namespace ConeSlice

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem residual
    (μ : Measure Plane)
    (htrans : ∀ (v : Plane) (S : Set Plane), μ ((fun x : Plane => x + v) ⁻¹' S) = μ S)
    {K E : Set Plane} (hK : Convex ℝ K) (hE : MeasurableSet E)
    {m : ℕ} (u p q : Fin m → Plane) (c r L : Fin m → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i) (hL : ∀ i, 0 < L i)
    (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ K)
    (hchord : ∀ i, q i - p i = L i • u i)
    (hs : (∑ i, 2 * r i / L i) ≤ 1)
    (hcover : ∀ y ∈ K, y ∈ E ∨ ∃ i, |inner ℝ (u i) y - c i| < r i) :
    μ ((fun x : Plane => (1 - ∑ i, 2 * r i / L i) • x) '' K) ≤ μ E := by
  classical
  let w (i : Fin m) := 2 * r i / L i
  let R (x : Plane) := (1 - ∑ i, w i) • x
  let b (t : Finset (Fin m)) (i : Fin m) := if i ∈ t then q i else p i
  let d (t : Finset (Fin m)) := ∑ i, w i • b t i
  have hw (i : Fin m) : 0 ≤ w i :=
    div_nonneg (mul_nonneg (by norm_num) (hr i).le) (hL i).le
  have hstay (x : Plane) (hx : x ∈ K) (t : Finset (Fin m)) : R x + d t ∈ K := by
    let a : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ i, w i) w
    let v : Fin (m + 1) → Plane := Fin.cons x (b t)
    have h : (∑ j : Fin (m + 1), a j • v j) ∈ K := by
      apply hK.sum_mem
      · intro j _
        refine Fin.cases (motive := fun k => 0 ≤ a k) ?_ ?_ j
        · simpa [a, w] using sub_nonneg.mpr hs
        · intro i
          simpa [a] using hw i
      · simp [a, Fin.sum_univ_succ]
      · intro j _
        refine Fin.cases (motive := fun k => v k ∈ K) ?_ ?_ j
        · simpa [v] using hx
        · intro i
          by_cases hi : i ∈ t
          · simpa [v, b, hi] using hq i
          · simpa [v, b, hi] using hp i
    simpa [a, v, R, d, Fin.sum_univ_succ] using h
  have hstep (t : Finset (Fin m)) (i : Fin m) (hi : i ∉ t) :
      d (insert i t) = d t + (2 * r i) • u i := by
    have hsplit (s : Finset (Fin m)) :
        d s = (∑ j ∈ Finset.univ.erase i, w j • b s j) + w i • b s i :=
      (Finset.sum_erase_add Finset.univ (fun j => w j • b s j)
        (Finset.mem_univ i)).symm
    have he : (∑ j ∈ Finset.univ.erase i, w j • b (insert i t) j) =
        ∑ j ∈ Finset.univ.erase i, w j • b t j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [b, hji]
    have hv : q i = p i + L i • u i := by rw [← hchord i]; abel
    have hinc : w i • q i = w i • p i + (2 * r i) • u i := by
      rw [hv, smul_add, smul_smul]
      simp only [w, div_mul_cancel₀ _ (hL i).ne']
    rw [hsplit (insert i t), hsplit t, he]
    simp [b, hi, hinc]
    abel
  let side (t : Finset (Fin m)) (i : Fin m) : Set Plane :=
    if i ∈ t then {y | c i + r i ≤ inner ℝ (u i) y}
    else {y | inner ℝ (u i) y ≤ c i - r i}
  have escape (z : Plane) : ∃ t : Finset (Fin m), z + d t ∈ ⋂ i, side t i := by
    let F (t : Finset (Fin m)) := ‖z + d t‖ ^ 2 - ∑ i ∈ t, 4 * r i * c i
    have diff (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) :
        F (insert i s) - F s =
          4 * r i * (inner ℝ (u i) (z + d s) + r i - c i) := by
      have hc : inner ℝ (z + d s) (u i) = inner ℝ (u i) (z + d s) :=
        real_inner_comm _ _
      have hn : 0 ≤ 2 * r i := by linarith [hr i]
      simp only [F, hstep s i hi, Finset.sum_insert hi]
      rw [← add_assoc z (d s), norm_add_sq_real (z + d s) ((2 * r i) • u i)]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, hu i,
        real_inner_smul_right, hc]
      ring
    obtain ⟨t, _, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Finset (Fin m))) F Finset.univ_nonempty
    refine ⟨t, Set.mem_iInter.mpr fun i => ?_⟩
    have hpos : 0 < 4 * r i := mul_pos (by norm_num) (hr i)
    by_cases hi : i ∈ t
    · let s := t.erase i
      have hn : i ∉ s := by simp [s]
      have he : insert i s = t := Finset.insert_erase hi
      have hd := diff s i hn
      have hv := hstep s i hn
      rw [he] at hd hv
      have hm := hmax s (Finset.mem_univ s)
      have ha : 0 ≤ inner ℝ (u i) (z + d s) + r i - c i := by
        by_contra! hneg
        linarith only [mul_neg_of_pos_of_neg hpos hneg, hd, hm]
      simp only [side, hi, ite_true, Set.mem_ofPred_eq]
      rw [hv, ← add_assoc z (d s), inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu i]
      linarith only [ha]
    · have hd := diff t i hi
      have hm := hmax (insert i t) (Finset.mem_univ _)
      simp only [side, hi, ite_false, Set.mem_ofPred_eq]
      by_contra! hbad
      have ha : 0 < inner ℝ (u i) (z + d t) + r i - c i := by linarith only [hbad]
      linarith only [mul_pos hpos ha, hd, hm]
  let M (t : Finset (Fin m)) := E ∩ ⋂ i, side t i
  have hmeas (t : Finset (Fin m)) : MeasurableSet (M t) := by
    apply hE.inter
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ t
    · simp only [side, hi, ite_true]
      exact measurableSet_le measurable_const (by fun_prop)
    · simp only [side, hi, ite_false]
      exact measurableSet_le (by fun_prop) measurable_const
  have htag (t : Finset (Fin m)) {y : Plane} (hy : y ∈ M t) (i : Fin m) :
      i ∈ t ↔ c i ≤ inner ℝ (u i) y := by
    have h := Set.mem_iInter.mp hy.2 i
    by_cases hi : i ∈ t
    · simp only [side, hi, ite_true, Set.mem_ofPred_eq] at h
      exact ⟨fun _ => by linarith [hr i], fun _ => hi⟩
    · simp only [side, hi, ite_false, Set.mem_ofPred_eq] at h
      exact ⟨fun h' => (hi h').elim, fun h' => False.elim (by linarith [hr i])⟩
  have hdis : Pairwise (fun t s => Disjoint (M t) (M s)) := by
    intro t s hts
    apply Set.disjoint_left.mpr
    intro y hyt hys
    apply hts
    ext i
    exact (htag t hyt i).trans (htag s hys i).symm
  have hsub : R '' K ⊆ ⋃ t, (fun z : Plane => z + d t) ⁻¹' M t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := escape (R x)
    refine Set.mem_iUnion.mpr ⟨t, ?_⟩
    refine ⟨?_, ht⟩
    rcases hcover _ (hstay x hx t) with hy | ⟨i, hi⟩
    · exact hy
    · have h := Set.mem_iInter.mp ht i
      obtain ⟨hl, hh⟩ := abs_lt.mp hi
      by_cases hit : i ∈ t
      · simp only [side, hit, ite_true, Set.mem_ofPred_eq] at h
        linarith only [h, hh]
      · simp only [side, hit, ite_false, Set.mem_ofPred_eq] at h
        linarith only [h, hl]
  change μ (R '' K) ≤ μ E
  calc
    μ (R '' K) ≤ μ (⋃ t, (fun z : Plane => z + d t) ⁻¹' M t) := measure_mono hsub
    _ ≤ ∑ t : Finset (Fin m), μ ((fun z : Plane => z + d t) ⁻¹' M t) := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := μ) (fun t => (fun z : Plane => z + d t) ⁻¹' M t))
    _ = ∑ t : Finset (Fin m), μ (M t) :=
      Finset.sum_congr rfl fun t _ => htrans _ _
    _ = μ (⋃ t, M t) := by rw [measure_iUnion hdis hmeas, tsum_fintype]
    _ ≤ μ E := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

open scoped Pointwise

private theorem scale_area (Q : Set Plane) (a : ℝ) (ha : 0 ≤ a) :
    volume ((fun x : Plane => a • x) '' Q) = ENNReal.ofReal (a ^ 2) * volume Q := by
  change volume (a • Q) = _
  rw [Measure.addHaar_smul]
  simp [Plane, abs_of_nonneg ha, ENNReal.ofReal_pow ha]

private theorem translate_area (v : Plane) (S : Set Plane) :
    volume ((fun x : Plane => x + v) ⁻¹' S) = volume S := by
  first
  | exact measure_preimage_add_right volume v S
  | exact measure_preimage_add_right v S
  | simpa
  | exact?

theorem mixed_cone_half
    (Q : Set Plane) (hQ : Convex ℝ Q) (hA : 0 < (volume Q).toReal)
    {m n : ℕ} (u p q : Fin m → Plane) (L : Fin m → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hL : ∀ i, 0 < L i)
    (hp : ∀ i, p i ∈ Q) (hq : ∀ i, q i ∈ Q)
    (hchord : ∀ i, q i - p i = L i • u i)
    (c r : Fin m → ℝ → ℝ) (B : Fin n → Set Plane) (shift : Fin n → ℝ → Plane)
    (hB : ∀ j, MeasurableSet (B j)) (hfin : ∀ j, volume (B j) ≠ ⊤)
    (hr : ∀ t ∈ Icc (1/2 : ℝ) 1, ∀ i, 0 < r i t)
    (hInt : IntervalIntegrable (fun t => ∑ i, 2 * r i t / L i) volume (1/2) 1)
    (hcover : ∀ t ∈ Icc (1/2 : ℝ) 1, ∀ x ∈ Q,
      (∃ i, |inner ℝ (u i) (t • x) - c i t| < r i t) ∨
      ∃ j, t • x + shift j t ∈ B j) :
    1/2 ≤ 2 * (∫ t : ℝ in (1/2)..1, ∑ i, 2 * r i t / L i) +
      (∑ j, (volume (B j)).toReal) / (volume Q).toReal := by
  classical
  let W (t : ℝ) := ∑ i, 2 * r i t / L i
  let cost := ∑ j, (volume (B j)).toReal
  let R := cost / (volume Q).toReal
  have hc0 : 0 ≤ cost := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hR : 0 ≤ R := div_nonneg hc0 hA.le
  have hcost : ∑ j, volume (B j) = ENNReal.ofReal cost := by
    dsimp only [cost]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_toReal (hfin j)).symm
  have point (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) 1) : t - 1/4 ≤ W t + R := by
    have ht0 : 0 < t := by linarith [ht.1]
    by_cases hwt : W t ≤ t
    · let S := (fun x : Plane => t • x) '' Q
      have hS : Convex ℝ S := by
        intro x hx y hy a b ha hb hab
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        refine ⟨_, hQ hx' hy' ha hb hab, ?_⟩
        change t • (a • x' + b • y') = a • (t • x') + b • (t • y')
        module
      let E := ⋃ j, (fun x : Plane => x + shift j t) ⁻¹' B j
      have hE : MeasurableSet E :=
        MeasurableSet.iUnion fun j => (hB j).preimage (measurable_id.add measurable_const)
      have hprice : volume E ≤ ENNReal.ofReal cost := by
        calc
          _ ≤ ∑ j, volume ((fun x : Plane => x + shift j t) ⁻¹' B j) := by
            simpa only [tsum_fintype] using (measure_iUnion_le (μ := volume)
              (fun j => (fun x : Plane => x + shift j t) ⁻¹' B j))
          _ = ∑ j, volume (B j) := Finset.sum_congr rfl fun j _ => translate_area _ _
          _ = _ := hcost
      have hn : (∑ i, 2 * r i t / (t * L i)) = W t / t := by
        dsimp only [W]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [ht0.ne', (hL i).ne'] <;> ring
      have hs : (∑ i, 2 * r i t / (t * L i)) ≤ 1 := by
        rwa [hn, div_le_one ht0]
      have hch (i : Fin m) : t • q i - t • p i = (t * L i) • u i := by
        rw [← smul_sub, hchord i, smul_smul]
      have H := residual volume translate_area hS hE u
        (fun i => t • p i) (fun i => t • q i) (fun i => c i t)
        (fun i => r i t) (fun i => t * L i) hu (hr t ht) (fun i => mul_pos ht0 (hL i))
        (fun i => ⟨_, hp i, rfl⟩) (fun i => ⟨_, hq i, rfl⟩) hch hs (by
          rintro _ ⟨x,hx,rfl⟩
          rcases hcover t ht x hx with hi | ⟨j,hj⟩
          · exact Or.inr hi
          · exact Or.inl (Set.mem_iUnion.mpr ⟨j,hj⟩))
      have him : (fun x : Plane => (1 - W t / t) • x) '' S =
          (fun x : Plane => (t - W t) • x) '' Q := by
        have ha : (1 - W t / t) * t = t - W t := by field_simp
        dsimp only [S]
        rw [Set.image_image]
        simp only [smul_smul, ha]
      rw [hn, him, scale_area Q _ (sub_nonneg.mpr hwt)] at H
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (H.trans hprice)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal hc0] at hreal
      have hsq : (t - W t)^2 ≤ R := (le_div_iff₀ hA).mpr hreal
      nlinarith only [hsq, sq_nonneg (t - W t - 1/2)]
    · linarith only [not_le.mp hwt, hR]
  have hI : IntervalIntegrable W volume (1/2 : ℝ) 1 := hInt
  have hf : IntervalIntegrable (fun t : ℝ => t - 1/4) volume (1/2) 1 :=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun t : ℝ => W t + R) volume (1/2) 1 :=
    hI.add (continuous_const.intervalIntegrable _ _)
  have H := intervalIntegral.integral_mono_on (by norm_num : (1/2 : ℝ) ≤ 1) hf hg point
  have heval : (∫ t : ℝ in (1/2)..1, t - 1/4) = 1/4 := by
    calc
      _ = (∫ t : ℝ in (1/2)..1, t^1 - 1/4) := by simp only [pow_one]
      _ = _ := by
        rw [intervalIntegral.integral_sub ((continuous_pow 1).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), integral_pow, intervalIntegral.integral_const]
        norm_num [smul_eq_mul]
  rw [heval, intervalIntegral.integral_add hI (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at H
  change 1/2 ≤ 2 * (∫ t : ℝ in (1/2)..1, W t) + R
  linarith only [H]

end ConeSlice
```
