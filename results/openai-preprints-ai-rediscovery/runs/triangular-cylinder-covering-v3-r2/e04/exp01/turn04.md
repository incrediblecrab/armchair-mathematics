```lean
open scoped ENNReal
open Set MeasureTheory

abbrev MedianE := EuclideanSpace ℝ (Fin 2)

theorem median_chart_exists (u : Space) (hu : ‖u‖ = 1) :
    ∃ e : MedianE →ₗᵢ[ℝ] Space, Set.range e = {z | inner ℝ u z = 0} := by
  let W := (ℝ ∙ u)ᗮ
  haveI : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hd : Module.finrank ℝ W = 2 := Submodule.finrank_orthogonal_span_singleton hn
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hd)
  let e : MedianE →ₗᵢ[ℝ] Space := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨e, ?_⟩
  ext z
  change (∃ x : MedianE, ((b.repr.symm x : W) : Space) = z) ↔ inner ℝ u z = 0
  constructor
  · rintro ⟨x, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm x).property
  · intro h
    let w : W := ⟨z, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h⟩
    exact ⟨b.repr w, by simp [w]⟩

theorem median_chart_area (e : MedianE →ₗᵢ[ℝ] Space)
    (F : MedianE →ₗ[ℝ] MedianE) (a : MedianE) (S : Set MedianE) :
    Measure.euclideanHausdorffMeasure 2 ((fun p => e (a + F p)) '' S) =
      ENNReal.ofReal |LinearMap.det F| * volume S := by
  have hi : Isometry (fun p : MedianE => e (a+p)) := e.isometry.comp (isometry_add_left a)
  change Measure.euclideanHausdorffMeasure 2 (((fun p => e (a+p)) ∘ F) '' S) = _
  rw [Set.image_comp, hi.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.addHaar_image_linearMap]

theorem median_cover_transfer {m : ℕ} (c : Fin m → Cylinder)
    (K : Set Space) (hcov : Covers K c) (S : Set MedianE)
    (sheet : MedianE → Space) (hS : ∀ p ∈ S, sheet p ∈ K)
    (e : Fin m → MedianE →ₗᵢ[ℝ] Space) (F : Fin m → MedianE →ₗ[ℝ] MedianE)
    (a : Fin m → MedianE)
    (hproj : ∀ i p, projection (c i).axis (sheet p) = e i (a i + F i p))
    (L : ℝ≥0∞) (hL : ∀ i, L ≤ ENNReal.ofReal |LinearMap.det (F i)|) :
    L * volume S ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := by
  let U := fun i : Fin m => {p ∈ S | sheet p ∈ (c i).carrier}
  have hs : S ⊆ ⋃ i, U i := by
    intro p hp
    obtain ⟨i, hi⟩ := hcov _ (hS p hp)
    exact Set.mem_iUnion.mpr ⟨i, hp, hi⟩
  have hi (i : Fin m) : (fun p => e i (a i + F i p)) '' U i ⊆ (c i).base := by
    rintro z ⟨p, hp, rfl⟩
    obtain ⟨b, hb, r, hr⟩ := hp.2
    change e i (a i + F i p) ∈ (c i).base
    rw [← hproj i p, projection, hr]
    simpa [inner_add_right, inner_smul_right, (c i).perpendicular b hb,
      real_inner_self_eq_norm_sq, (c i).unit_axis] using hb
  calc
    _ ≤ L * (∑ i, volume (U i)) := by
      have hh : volume S ≤ ∑ i, volume (U i) :=
        (measure_mono hs).trans (measure_iUnion_fintype_le volume U)
      gcongr
    _ = ∑ i, L * volume (U i) := Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ENNReal.ofReal |LinearMap.det (F i)| * volume (U i) := by
          gcongr
          exact hL i
        _ = _ := (median_chart_area (e i) (F i) (a i) (U i)).symm
        _ ≤ _ := measure_mono (hi i)

theorem median_signs (x y t : ℝ) :
    ∃ s q : ℝ, (s = 1 ∨ s = -1) ∧ (q = 2 ∨ q = -2) ∧
      |x - s*y - q*t| = |x| + |y| + 2*|t| := by
  rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 t with ht | ht <;>
        first
        | exact ⟨1, 2, Or.inl rfl, Or.inl rfl, by
            simp only [abs_eq_max_neg, max_def]; split_ifs <;> linarith⟩
        | exact ⟨1, -2, Or.inl rfl, Or.inr rfl, by
            simp only [abs_eq_max_neg, max_def]; split_ifs <;> linarith⟩
        | exact ⟨-1, 2, Or.inr rfl, Or.inl rfl, by
            simp only [abs_eq_max_neg, max_def]; split_ifs <;> linarith⟩
        | exact ⟨-1, -2, Or.inr rfl, Or.inr rfl, by
            simp only [abs_eq_max_neg, max_def]; split_ifs <;> linarith⟩

theorem median_diameter_bound (X Y H : Space) (x y t D : ℝ)
    (hX : ‖X‖ ≤ D/2) (hY : ‖Y‖ ≤ D/2) (hH : ‖H‖ ≤ D)
    (hu : ‖x • X + y • Y + t • H‖ = 1) :
    1 ≤ D/2 * (|x| + |y| + 2*|t|) := by
  calc
    1 = _ := hu.symm
    _ ≤ (‖x • X‖ + ‖y • Y‖) + ‖t • H‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = |x|*‖X‖ + |y|*‖Y‖ + |t|*‖H‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |x|*(D/2) + |y|*(D/2) + |t|*D := by gcongr
    _ = _ := by ring

#check LinearMap.det_conj
#check LinearEquiv.det_conj
#check LinearMap.det_conj_by
#check LinearIsometry.inner_map_map
#check LinearIsometry.map_inner
#check LinearMap.toMatrix_apply
#check EuclideanSpace.basisFun_apply
#check EuclideanSpace.single_apply
#check Matrix.transpose_mul_self
#check Matrix.det_transpose
#check MeasurePreserving.measure_preimage_emb
```
