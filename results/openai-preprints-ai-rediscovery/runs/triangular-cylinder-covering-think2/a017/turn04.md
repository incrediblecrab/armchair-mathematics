```lean
namespace MovingSlice

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem reserve_price
    (Q E Z : Set Plane) (hQ : Convex ℝ Q) (o : Plane) (ho : o ∈ Q)
    (hE : MeasurableSet E) {m : ℕ} (u p q : Fin m → Plane) (c r L : Fin m → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i) (hL : ∀ i, 0 < L i)
    (hp : ∀ i, p i ∈ Q) (hq : ∀ i, q i ∈ Q)
    (hchord : ∀ i, q i - p i = L i • u i)
    (hs : (∑ i, 2 * r i / L i) ≤ 1)
    (hcover : ∀ x ∈ Z, ∀ y ∈ Q, x + y ∈ E ∨
      ∃ i, |inner ℝ (u i) (x + y) - c i| < r i) :
    volume Z ≤ volume E := by
  classical
  let w (i : Fin m) := 2 * r i / L i
  let b (s : Finset (Fin m)) (i : Fin m) := if i ∈ s then q i else p i
  let d (s : Finset (Fin m)) := ∑ i, w i • b s i
  let D (s : Finset (Fin m)) := (1 - ∑ i, w i) • o + d s
  have hw (i : Fin m) : 0 ≤ w i :=
    div_nonneg (mul_nonneg (by norm_num) (hr i).le) (hL i).le
  have hstay (s : Finset (Fin m)) : D s ∈ Q := by
    let a : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ i, w i) w
    let v : Fin (m + 1) → Plane := Fin.cons o (b s)
    have h : (∑ j : Fin (m + 1), a j • v j) ∈ Q := by
      apply hQ.sum_mem
      · intro j _
        refine Fin.cases (motive := fun k => 0 ≤ a k) ?_ ?_ j
        · simpa [a, w] using sub_nonneg.mpr hs
        · intro i
          simpa [a] using hw i
      · simp [a, Fin.sum_univ_succ]
      · intro j _
        refine Fin.cases (motive := fun k => v k ∈ Q) ?_ ?_ j
        · simpa [v] using ho
        · intro i
          by_cases hi : i ∈ s
          · simpa [v, b, hi] using hq i
          · simpa [v, b, hi] using hp i
    simpa [a, v, D, d, Fin.sum_univ_succ] using h
  have hstep (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) :
      D (insert i s) = D s + (2 * r i) • u i := by
    have hsplit (t : Finset (Fin m)) :
        d t = (∑ j ∈ Finset.univ.erase i, w j • b t j) + w i • b t i :=
      (Finset.sum_erase_add Finset.univ (fun j => w j • b t j)
        (Finset.mem_univ i)).symm
    have he : (∑ j ∈ Finset.univ.erase i, w j • b (insert i s) j) =
        ∑ j ∈ Finset.univ.erase i, w j • b s j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [b, hji]
    have hv : q i = p i + L i • u i := by rw [← hchord i]; abel
    have hinc : w i • q i = w i • p i + (2 * r i) • u i := by
      rw [hv, smul_add, smul_smul]
      simp only [w, div_mul_cancel₀ _ (hL i).ne']
    have hd : d (insert i s) = d s + (2 * r i) • u i := by
      rw [hsplit (insert i s), hsplit s, he]
      simp [b, hi, hinc]
      abel
    simp only [D, hd, add_assoc]
  let side (t : Finset (Fin m)) (i : Fin m) : Set Plane :=
    if i ∈ t then {y | c i + r i ≤ inner ℝ (u i) y}
    else {y | inner ℝ (u i) y ≤ c i - r i}
  have escape (z : Plane) : ∃ t : Finset (Fin m), z + D t ∈ ⋂ i, side t i := by
    let F (t : Finset (Fin m)) := ‖z + D t‖ ^ 2 - ∑ i ∈ t, 4 * r i * c i
    have diff (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) :
        F (insert i s) - F s =
          4 * r i * (inner ℝ (u i) (z + D s) + r i - c i) := by
      have hc : inner ℝ (z + D s) (u i) = inner ℝ (u i) (z + D s) :=
        real_inner_comm _ _
      have hn : 0 ≤ 2 * r i := by linarith [hr i]
      simp only [F, hstep s i hi, Finset.sum_insert hi]
      rw [← add_assoc z (D s), norm_add_sq_real (z + D s) ((2 * r i) • u i)]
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
      have ha : 0 ≤ inner ℝ (u i) (z + D s) + r i - c i := by
        by_contra! hneg
        linarith only [mul_neg_of_pos_of_neg hpos hneg, hd, hm]
      simp only [side, hi, ite_true, Set.mem_ofPred_eq]
      rw [hv, ← add_assoc z (D s), inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu i]
      linarith only [ha]
    · have hd := diff t i hi
      have hm := hmax (insert i t) (Finset.mem_univ _)
      simp only [side, hi, ite_false, Set.mem_ofPred_eq]
      by_contra! hbad
      have ha : 0 < inner ℝ (u i) (z + D t) + r i - c i := by linarith only [hbad]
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
  have hsub : Z ⊆ ⋃ t, (fun z : Plane => z + D t) ⁻¹' M t := by
    intro x hx
    obtain ⟨t, ht⟩ := escape x
    refine Set.mem_iUnion.mpr ⟨t, ?_⟩
    refine ⟨?_, ht⟩
    rcases hcover x hx _ (hstay t) with hy | ⟨i, hi⟩
    · exact hy
    · have h := Set.mem_iInter.mp ht i
      obtain ⟨hl, hh⟩ := abs_lt.mp hi
      by_cases hit : i ∈ t
      · simp only [side, hit, ite_true, Set.mem_ofPred_eq] at h
        linarith only [h, hh]
      · simp only [side, hit, ite_false, Set.mem_ofPred_eq] at h
        linarith only [h, hl]
  calc
    volume Z ≤ volume (⋃ t, (fun z : Plane => z + D t) ⁻¹' M t) := measure_mono hsub
    _ ≤ ∑ t : Finset (Fin m), volume ((fun z : Plane => z + D t) ⁻¹' M t) := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := volume) (fun t => (fun z : Plane => z + D t) ⁻¹' M t))
    _ = ∑ t : Finset (Fin m), volume (M t) :=
      Finset.sum_congr rfl fun t _ => measure_preimage_add_right volume (D t) (M t)
    _ = volume (⋃ t, M t) := by rw [measure_iUnion hdis hmeas, tsum_fintype]
    _ ≤ volume E := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

open scoped Pointwise

private theorem scale_area (Q : Set Plane) (a : ℝ) (ha : 0 ≤ a) :
    volume ((fun x : Plane => a • x) '' Q) = ENNReal.ofReal (a ^ 2) * volume Q := by
  change volume (a • Q) = _
  rw [Measure.addHaar_smul]
  simp [Plane, abs_of_nonneg ha, ENNReal.ofReal_pow ha]

/-- `D` records available normal chord lengths at each height. If the transverse
footprints cannot pay for an `a`-scaled copy of one section, the horizontal
strips must pay for a `(1-a)`-scaled copy of the entire chord profile. -/
theorem convex_slice_width_reserve
    (K : Set (ℝ × Plane)) (hK : Convex ℝ K)
    {m n : ℕ} (u : Fin m → Plane) (hu : ∀ i, ‖u i‖ = 1)
    (c r : Fin m → ℝ → ℝ) (hr : ∀ i t, 0 < r i t)
    (B : Fin n → Set Plane) (shift : Fin n → ℝ → Plane)
    (hB : ∀ j, MeasurableSet (B j))
    (hcover : ∀ (t : ℝ) (x : Plane), (t, x) ∈ K →
      (∃ i, |inner ℝ (u i) x - c i t| < r i t) ∨ ∃ j, x + shift j t ∈ B j)
    (D : Set (ℝ × ℝ))
    (hD : ∀ s ∈ D, 0 ≤ s.2 ∧ (∃ o : Plane, (s.1, o) ∈ K) ∧
      ∀ i, ∃ p : Plane, (s.1, p) ∈ K ∧ (s.1, p + s.2 • u i) ∈ K)
    (z₀ a : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hex : (∑ j, volume (B j)) <
      ENNReal.ofReal (a ^ 2) * volume {x : Plane | (z₀, x) ∈ K}) :
    ENNReal.ofReal ((1-a)^2) * volume D ≤
      volume {v : ℝ × ℝ |
        v.1 ∈ (fun s : ℝ × ℝ => a*z₀ + (1-a)*s.1) '' D ∧
        0 ≤ v.2 ∧ v.2 ≤ ∑ i, 2 * r i v.1} := by
  classical
  let b := 1-a
  have hb : 0 < b := sub_pos.mpr ha'
  have hab : a + b = 1 := by dsimp [b]; ring
  have width (s : ℝ × ℝ) (hs : s ∈ D) :
      b*s.2 ≤ ∑ i, 2 * r i (a*z₀ + b*s.1) := by
    obtain ⟨hd, ⟨o, ho⟩, hch⟩ := hD s hs
    let t := a*z₀ + b*s.1
    change b*s.2 ≤ ∑ i, 2 * r i t
    by_cases hz : s.2 = 0
    · rw [hz, mul_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hr i t).le
    have hL : 0 < b*s.2 := mul_pos hb (lt_of_le_of_ne hd (Ne.symm hz))
    by_contra! hbad
    choose p hp hq using hch
    let Q : Set Plane := {y | ∃ x : Plane, (s.1, x) ∈ K ∧ y = b • x}
    have hQ : Convex ℝ Q := by
      intro y hy z hz' l k hl hk hlk
      obtain ⟨y', hy', rfl⟩ := hy
      obtain ⟨z', hz'', rfl⟩ := hz'
      refine ⟨l • y' + k • z', ?_, ?_⟩
      · have H := hK hy' hz'' hl hk hlk
        change (l*s.1 + k*s.1, l • y' + k • z') ∈ K at H
        rwa [← add_mul, hlk, one_mul] at H
      · module
    let Z := (fun x : Plane => a • x) '' {x : Plane | (z₀, x) ∈ K}
    let E := ⋃ j, (fun x : Plane => x + shift j t) ⁻¹' B j
    have hE : MeasurableSet E :=
      MeasurableSet.iUnion fun j => (hB j).preimage (measurable_id.add measurable_const)
    have hprice : volume E ≤ ∑ j, volume (B j) := by
      calc
        _ ≤ ∑ j, volume ((fun x : Plane => x + shift j t) ⁻¹' B j) := by
          simpa only [tsum_fintype] using (measure_iUnion_le (μ := volume)
            (fun j => (fun x : Plane => x + shift j t) ⁻¹' B j))
        _ = _ := Finset.sum_congr rfl fun j _ =>
          measure_preimage_add_right volume (shift j t) (B j)
    have hsum : (∑ i, 2 * r i t / (b*s.2)) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hL]
      exact hbad.le
    have H := reserve_price Q E Z hQ (b • o) ⟨o, ho, rfl⟩ hE u
      (fun i => b • p i) (fun i => b • (p i + s.2 • u i))
      (fun i => c i t) (fun i => r i t) (fun _ => b*s.2)
      hu (fun i => hr i t) (fun _ => hL)
      (fun i => ⟨_, hp i, rfl⟩) (fun i => ⟨_, hq i, rfl⟩)
      (fun i => by simp only [smul_add, smul_smul]; abel) hsum (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have hxy := hK (show (z₀, x) ∈ K from hx) hy ha.le hb.le hab
        change (t, a • x + b • y) ∈ K at hxy
        rcases hcover t _ hxy with hi | ⟨j, hj⟩
        · exact Or.inr hi
        · exact Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩))
    change volume ((fun x : Plane => a • x) '' {x : Plane | (z₀, x) ∈ K}) ≤ volume E at H
    rw [scale_area _ a ha.le] at H
    exact (not_le_of_gt hex) (H.trans hprice)
  let v₀ : ℝ × ℝ := (a*z₀, 0)
  let U := (fun z : ℝ × ℝ => b • z) '' D
  have he : (fun z : ℝ × ℝ => z + v₀) '' U = (fun z => z + -v₀) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change x + v₀ + -v₀ ∈ U
      simpa using hx
    · intro hz
      exact ⟨z + -v₀, hz, by abel⟩
  have hvol : volume U = ENNReal.ofReal (b^2) * volume D := by
    change volume (b • D) = _
    rw [Measure.addHaar_smul]
    have hf : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    simp [hf, abs_of_nonneg hb.le, ENNReal.ofReal_pow hb.le]
  calc
    _ = volume U := hvol.symm
    _ = volume ((fun z : ℝ × ℝ => z + v₀) '' U) := by
      rw [he, measure_preimage_add_right]
    _ ≤ _ := by
      apply measure_mono
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      change b*s.1 + a*z₀ ∈ (fun s : ℝ × ℝ => a*z₀ + b*s.1) '' D ∧
        0 ≤ b*s.2 + 0 ∧ b*s.2 + 0 ≤ ∑ i, 2 * r i (b*s.1 + a*z₀)
      rw [add_comm (b*s.1) (a*z₀), add_zero]
      exact ⟨⟨s, hs, rfl⟩, mul_nonneg hb.le (hD s hs).1, width s hs⟩

end MovingSlice
```
