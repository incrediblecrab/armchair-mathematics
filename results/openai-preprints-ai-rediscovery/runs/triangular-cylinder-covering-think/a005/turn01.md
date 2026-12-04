```lean
open scoped ENNReal

/-- In coordinates along three independent cylinder axes, the first two axes
are parallel to opposite edges of this tetrahedron. The third base is
arbitrary, as are the first two. Reflecting the first two coordinates allows
both offsets `a,b` to be nonnegative. -/
theorem opposite_edge_pair_third_axis_price
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (X Y Z : Set (Fin 2 → ℝ))
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    (hc : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 →
      |x - a*t| ≤ 1-t → |y - b*t| ≤ t →
      ![x,t] ∈ X ∨ ![y,t] ∈ Y ∨ ![x,y] ∈ Z) :
    (1 : ℝ≥0∞) ≤ 2 * (volume X + volume Y +
      ENNReal.ofReal ((2+a+b)⁻¹) * volume Z) := by
  classical
  let E := Fin 2 → ℝ
  let pre (M : Matrix (Fin 2) (Fin 2) ℝ) (q : E) (B : Set E) :=
    (fun z : E => M.mulVec z + q) ⁻¹' B
  have linmeas (M : Matrix (Fin 2) (Fin 2) ℝ) (q : E) :
      Measurable (fun z : E => M.mulVec z + q) := by
    change Measurable (fun z : E => M.toLin' z + q)
    exact M.toLin'.continuous_of_finiteDimensional.measurable.add measurable_const
  have price (M : Matrix (Fin 2) (Fin 2) ℝ) (q : E) (B : Set E)
      (hm : MeasurableSet B) (hd : M.det ≠ 0) :
      volume (pre M q B) = ENNReal.ofReal |M.det⁻¹| * volume B := by
    let f := M.toLin'
    have hdet : LinearMap.det f = M.det := by simp [f]
    have hf : LinearMap.det f ≠ 0 := hdet.trans_ne hd
    let S := (fun z : E => z + q) ⁻¹' B
    have hs : MeasurableSet S := hm.preimage (measurable_id.add measurable_const)
    have ht : MeasurePreserving (fun z : E => z + q) volume volume := by exact?
    have hS : volume S = volume B := by
      first | exact ht.measure_preimage hm.nullMeasurableSet | exact ht.measure_preimage hm
    change volume (f ⁻¹' S) = _
    rw [← hdet, ← hS]
    first
    | exact?
    | rw [abs_inv]; exact?
    | rw [← Measure.map_apply f.continuous_of_finiteDimensional.measurable hs]
      have hmap : Measure.map f volume =
          ENNReal.ofReal |(LinearMap.det f)⁻¹| • (volume : Measure E) := by
        first | exact? | rw [abs_inv]; exact?
      rw [hmap]
      rfl
  -- The sheet joins (-1,0,0), (a,b+1,1), and the midpoint of the
  -- remaining edge. Its three pair projections have these linear parts.
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![a+1, (a+3)/2; 1, 1/2]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![b+1, (b-1)/2; 1, 1/2]
  let M₃ : Matrix (Fin 2) (Fin 2) ℝ := !![a+1, (a+3)/2; b+1, (b-1)/2]
  let q : E := ![-1,0]
  have d₁ : M₁.det = -1 := by simp [M₁, Matrix.det_fin_two]; ring
  have d₂ : M₂.det = 1 := by simp [M₂, Matrix.det_fin_two]; ring
  have d₃ : M₃.det = -(2+a+b) := by simp [M₃, Matrix.det_fin_two]; ring
  have hp : 0 < 2+a+b := by linarith
  let V := (pre M₁ q X ∪ pre M₂ 0 Y) ∪ pre M₃ q Z
  have hV : MeasurableSet V :=
    ((hX.preimage (linmeas M₁ q)).union (hY.preimage (linmeas M₂ 0))).union
      (hZ.preimage (linmeas M₃ q))
  have hu : volume V ≤ volume X + volume Y +
      ENNReal.ofReal ((2+a+b)⁻¹) * volume Z := by
    calc
      _ ≤ volume (pre M₁ q X ∪ pre M₂ 0 Y) + volume (pre M₃ q Z) :=
        measure_union_le _ _
      _ ≤ (volume (pre M₁ q X) + volume (pre M₂ 0 Y)) + volume (pre M₃ q Z) :=
        add_le_add_right (measure_union_le _ _) _
      _ = _ := by
        rw [price M₁ q X hX (by rw [d₁]; norm_num),
          price M₂ 0 Y hY (by rw [d₂]; norm_num),
          price M₃ q Z hZ (by rw [d₃]; exact neg_ne_zero.mpr hp.ne'),
          d₁, d₂, d₃]
        simp [abs_inv, abs_of_pos hp]
  have sheet (z : E) (hs : 0 ≤ z 0) (hr : 0 ≤ z 1) (hsr : z 0 + z 1 ≤ 1) :
      z ∈ V := by
    let x := -1 + (a+1)*z 0 + ((a+3)/2)*z 1
    let y := (b+1)*z 0 + ((b-1)/2)*z 1
    let t := z 0 + z 1/2
    have H := hc x y t (by dsimp [t]; linarith) (by dsimp [t]; linarith)
      (by rw [abs_le]; dsimp [x,t]; constructor <;> linarith only [hs,hr,hsr])
      (by rw [abs_le]; dsimp [y,t]; constructor <;> linarith only [hs,hr,hsr])
    have e₁ : M₁.mulVec z + q = ![x,t] := by
      ext k
      fin_cases k <;> norm_num [M₁,q,x,t,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
    have e₂ : M₂.mulVec z + 0 = ![y,t] := by
      ext k
      fin_cases k <;> norm_num [M₂,y,t,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
    have e₃ : M₃.mulVec z + q = ![x,y] := by
      ext k
      fin_cases k <;> norm_num [M₃,q,x,y,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
    change (M₁.mulVec z + q ∈ X ∨ M₂.mulVec z + 0 ∈ Y) ∨ M₃.mulVec z + q ∈ Z
    rw [e₁,e₂,e₃]
    tauto
  let flip (z : E) : E := 1-z
  have hflip : MeasurePreserving flip volume volume := by
    dsimp only [flip]
    first
    | exact?
    | have hneg : MeasurePreserving (fun z : E => -z) volume volume := by exact?
      have hadd : MeasurePreserving (fun z : E => 1+z) volume volume := by exact?
      simpa [Function.comp_def, sub_eq_add_neg] using hadd.comp hneg
  have hfV : volume (flip ⁻¹' V) = volume V := by
    first | exact hflip.measure_preimage hV.nullMeasurableSet | exact hflip.measure_preimage hV
  let Sq : Set E := Set.univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1)
  have hSq : volume Sq = 1 := by
    change (volume : Measure (Fin 2 → ℝ)) (Set.univ.pi (fun _ => Icc (0 : ℝ) 1)) = 1
    simp [volume_pi, Measure.pi_pi, Real.volume_Icc]
  have hfold : Sq ⊆ V ∪ flip ⁻¹' V := by
    intro z hz
    have h₀ : z 0 ∈ Icc (0 : ℝ) 1 := hz 0 (by simp)
    have h₁ : z 1 ∈ Icc (0 : ℝ) 1 := hz 1 (by simp)
    by_cases h : z 0 + z 1 ≤ 1
    · exact Or.inl (sheet z h₀.1 h₁.1 h)
    · apply Or.inr
      apply sheet (flip z)
      · exact sub_nonneg.mpr h₀.2
      · exact sub_nonneg.mpr h₁.2
      · change (1-z 0) + (1-z 1) ≤ 1
        linarith
  calc
    (1 : ℝ≥0∞) = volume Sq := hSq.symm
    _ ≤ volume (V ∪ flip ⁻¹' V) := measure_mono hfold
    _ ≤ volume V + volume (flip ⁻¹' V) := measure_union_le _ _
    _ = volume V + volume V := by rw [hfV]
    _ ≤ _ := by simpa only [two_mul] using add_le_add hu hu
```
