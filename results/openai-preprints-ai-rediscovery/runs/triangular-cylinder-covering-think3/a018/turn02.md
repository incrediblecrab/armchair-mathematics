```lean
open scoped ENNReal

private noncomputable abbrev crossVol : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod volume

private def crossTri : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

private theorem crossTri_meas : MeasurableSet crossTri := by
  have hx : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
    measurableSet_lt (show Measurable (fun _ : ℝ × ℝ => (0 : ℝ)) from measurable_const)
      measurable_fst
  have hy : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt (show Measurable (fun _ : ℝ × ℝ => (0 : ℝ)) from measurable_const)
      measurable_snd
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 < 1} :=
    measurableSet_lt
      (show Measurable (fun p : ℝ × ℝ => p.1 + p.2) from measurable_fst.add measurable_snd)
      (show Measurable (fun _ : ℝ × ℝ => (1 : ℝ)) from measurable_const)
  exact hx.inter (hy.inter hs)

private theorem cross_reflect_mp (a : ℝ) :
    MeasurePreserving (fun y : ℝ => a - y) volume volume := by
  have hn : MeasurePreserving (fun y : ℝ => -y) volume volume :=
    Measure.measurePreserving_neg _
  have ht : MeasurePreserving (fun y : ℝ => a + y) volume volume :=
    measurePreserving_add_left volume a
  simpa only [Function.comp_def, sub_eq_add_neg] using ht.comp hn

private theorem cross_pre {f : ℝ × ℝ → ℝ × ℝ}
    (hf : MeasurePreserving f crossVol crossVol) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) : crossVol (f ⁻¹' E) = crossVol E := by
  rw [← Measure.map_apply hf.measurable hE, hf.map_eq]

private def crossSh (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 1 - p.1 - p.2)

private theorem crossSh_mp : MeasurePreserving crossSh crossVol crossVol := by
  have hm : Measurable crossSh := by unfold crossSh; fun_prop
  refine ⟨hm, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hm hE]
  unfold crossVol
  rw [Measure.prod_apply (hE.preimage hm), Measure.prod_apply hE]
  apply lintegral_congr
  intro x
  have he : MeasurableSet (Prod.mk x ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  change volume ((fun y : ℝ => 1 - x - y) ⁻¹' (Prod.mk x ⁻¹' E)) = _
  rw [← Measure.map_apply (cross_reflect_mp (1-x)).measurable he,
    (cross_reflect_mp (1-x)).map_eq]

private theorem crossTri_half : (1 : ℝ≥0∞) ≤ crossVol crossTri + crossVol crossTri := by
  let R := Prod.map (fun x : ℝ => 1-x) (fun x : ℝ => 1-x)
  have hR : MeasurePreserving R crossVol crossVol := by
    first
    | exact (cross_reflect_mp 1).prod (cross_reflect_mp 1)
    | exact (cross_reflect_mp 1).prodMap (cross_reflect_mp 1)
  let L : Set (ℝ × ℝ) := {p | p.1 + p.2 = 1}
  have hL : MeasurableSet L :=
    (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hzero : crossVol L = 0 := by
    unfold crossVol
    rw [Measure.prod_apply hL]
    have he (x : ℝ) : Prod.mk x ⁻¹' L = {1-x} := by
      ext y
      change x+y=1 ↔ y=1-x
      constructor <;> intro h <;> linarith
    simp [he]
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆
      (crossTri ∪ (R ⁻¹' crossTri)) ∪ L := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    rcases lt_trichotomy (x+y) 1 with h | h | h
    · exact Or.inl (Or.inl ⟨hx,hy,h⟩)
    · exact Or.inr h
    · left; right
      change 0 < 1-x ∧ 0 < 1-y ∧ (1-x)+(1-y)<1
      exact ⟨by linarith, by linarith, by linarith⟩
  calc
    (1 : ℝ≥0∞) = crossVol (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      simp [crossVol, Measure.prod_prod, Real.volume_Ioo]
    _ ≤ crossVol ((crossTri ∪ (R ⁻¹' crossTri)) ∪ L) := measure_mono hsub
    _ ≤ (crossVol crossTri + crossVol (R ⁻¹' crossTri)) + crossVol L :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = _ := by rw [cross_pre hR crossTri_meas, hzero, add_zero]

private def crossSign (i : Bool) (x : ℝ) : ℝ := if i then -x else x

private def crossSide (i : Bool) : Set ℝ := if i then Iio 0 else Ioi 0

private theorem crossSign_mp (i : Bool) :
    MeasurePreserving (crossSign i) volume volume := by
  cases i
  · exact MeasurePreserving.id _
  · change MeasurePreserving (fun x : ℝ => -x) volume volume
    exact Measure.measurePreserving_neg _

private theorem crossSign_mem (i : Bool) {x : ℝ} (hx : 0 < x) :
    crossSign i x ∈ crossSide i := by
  cases i <;> simp [crossSign, crossSide, hx]

private theorem crossSign_abs (i : Bool) {x : ℝ} (hx : 0 < x) :
    |crossSign i x| = x := by
  cases i <;> simp [crossSign, abs_of_pos hx]

private theorem crossSide_meas (i : Bool) : MeasurableSet (crossSide i) := by
  cases i
  · exact measurableSet_Ioi
  · exact measurableSet_Iio

private def crossPart (S : Set (ℝ × ℝ)) (i j : Bool) : Set (ℝ × ℝ) :=
  S ∩ (crossSide i ×ˢ crossSide j)

private theorem crossPart_meas {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (i j : Bool) :
    MeasurableSet (crossPart S i j) :=
  hS.inter ((crossSide_meas i).prod (crossSide_meas j))

private noncomputable def crossSum (S : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  (crossVol (crossPart S false false) + crossVol (crossPart S false true)) +
  (crossVol (crossPart S true false) + crossVol (crossPart S true true))

private theorem crossSum_le {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    crossSum S ≤ crossVol S := by
  let row (i : Bool) := S ∩ (crossSide i ×ˢ (univ : Set ℝ))
  have hr (i : Bool) :
      crossVol (crossPart S i false) + crossVol (crossPart S i true) ≤
        crossVol (row i) := by
    have hd : Disjoint (crossPart S i false) (crossPart S i true) :=
      Set.disjoint_left.mpr fun p hp hq =>
        lt_asymm (show 0 < p.2 from hp.2.2) (show p.2 < 0 from hq.2.2)
    rw [← measure_union hd (crossPart_meas hS i true)]
    apply measure_mono
    rintro p (hp | hp) <;> exact ⟨hp.1, hp.2.1, Set.mem_univ _⟩
  have hd : Disjoint (row false) (row true) :=
    Set.disjoint_left.mpr fun p hp hq =>
      lt_asymm (show 0 < p.1 from hp.2.1) (show p.1 < 0 from hq.2.1)
  have hm : MeasurableSet (row true) :=
    hS.inter ((crossSide_meas true).prod measurableSet_univ)
  calc
    crossSum S ≤ crossVol (row false) + crossVol (row true) := add_le_add (hr false) (hr true)
    _ = crossVol (row false ∪ row true) := (measure_union hd hm).symm
    _ ≤ crossVol S := measure_mono (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))

theorem threeAxis_alternating_octahedron_faces
    (A B C : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C)
    (hc : ∀ x y z : ℝ, |x| + |y| + |z| = 1 → 0 ≤ x*y*z →
      (x,y) ∈ A ∨ (y,z) ∈ B ∨ (x,z) ∈ C) :
    (2 : ℝ≥0∞) ≤ ((volume : Measure ℝ).prod volume) A +
      ((volume : Measure ℝ).prod volume) B + ((volume : Measure ℝ).prod volume) C := by
  let F (i j : Bool) := Prod.map (crossSign i) (crossSign j)
  have hF (i j : Bool) : MeasurePreserving (F i j) crossVol crossVol := by
    first
    | exact (crossSign_mp i).prod (crossSign_mp j)
    | exact (crossSign_mp i).prodMap (crossSign_mp j)
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) crossVol crossVol := by
    unfold crossVol
    first | exact Measure.measurePreserving_swap | exact Measure.measurePreserving_swap _ _ | exact?
  have cell (i j : Bool) :
      crossVol crossTri ≤ crossVol (crossPart A i j) +
        crossVol (crossPart B j (Bool.xor i j)) + crossVol (crossPart C i (Bool.xor i j)) := by
    let k := Bool.xor i j
    let V := F j k ∘ (crossSh ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ))
    let W := F i k ∘ crossSh
    have hV : MeasurePreserving V crossVol crossVol := (hF j k).comp (crossSh_mp.comp hs)
    have hW : MeasurePreserving W crossVol crossVol := (hF i k).comp crossSh_mp
    have hsub : crossTri ⊆
        ((F i j ⁻¹' crossPart A i j) ∪ (V ⁻¹' crossPart B j k)) ∪
          (W ⁻¹' crossPart C i k) := by
      intro p hp
      obtain ⟨hx,hy,hxy⟩ := hp
      let z := 1-p.1-p.2
      have hz : 0 < z := by dsimp [z]; linarith
      have hsum : |crossSign i p.1| + |crossSign j p.2| + |crossSign k z| = 1 := by
        rw [crossSign_abs i hx, crossSign_abs j hy, crossSign_abs k hz]
        dsimp [z]; ring
      have hsg : 0 ≤ crossSign i p.1 * crossSign j p.2 * crossSign k z := by
        cases i <;> cases j <;> simp [k, crossSign] <;> positivity
      rcases hc _ _ _ hsum hsg with h | h | h
      · exact Or.inl (Or.inl ⟨h,crossSign_mem i hx,crossSign_mem j hy⟩)
      · left; right
        change (crossSign j p.2, crossSign k (1-p.2-p.1)) ∈ crossPart B j k
        have he : 1-p.2-p.1 = z := by dsimp [z]; ring
        rw [he]
        exact ⟨h,crossSign_mem j hy,crossSign_mem k hz⟩
      · exact Or.inr ⟨h,crossSign_mem i hx,crossSign_mem k hz⟩
    refine (measure_mono (μ := crossVol) hsub).trans ?_
    calc
      _ ≤ (crossVol (F i j ⁻¹' crossPart A i j) + crossVol (V ⁻¹' crossPart B j k)) +
          crossVol (W ⁻¹' crossPart C i k) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ = _ := by
        rw [cross_pre (hF i j) (crossPart_meas hA i j),
          cross_pre hV (crossPart_meas hB j k), cross_pre hW (crossPart_meas hC i k)]
  have hh := add_le_add (add_le_add (cell false false) (cell false true))
    (add_le_add (cell true false) (cell true true))
  simp only [show Bool.xor false false = false from rfl,
    show Bool.xor false true = true from rfl, show Bool.xor true false = true from rfl,
    show Bool.xor true true = false from rfl] at hh
  have htwo : (2 : ℝ≥0∞) ≤ (crossVol crossTri + crossVol crossTri) +
      (crossVol crossTri + crossVol crossTri) := by
    simpa only [one_add_one_eq_two] using add_le_add crossTri_half crossTri_half
  refine htwo.trans (hh.trans ?_)
  calc
    _ = crossSum A + crossSum B + crossSum C := by
      unfold crossSum
      ac_rfl
    _ ≤ _ := add_le_add (add_le_add (crossSum_le hA) (crossSum_le hB)) (crossSum_le hC)
```
