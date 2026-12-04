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

noncomputable def medDet (u v w : Space) : ℝ :=
  Matrix.det (fun i : Fin 3 => ((![u,v,w] : Fin 3 → Space) i).ofLp)

theorem median_det_expand (u v w : Space) :
    medDet u v w =
      u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
      u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 :=
  Matrix.det_fin_three (fun i : Fin 3 => ((![u,v,w] : Fin 3 → Space) i).ofLp)

theorem median_chart_det (u : Space) (hu : ‖u‖ = 1)
    (e : MedianE →ₗᵢ[ℝ] Space) (a b : MedianE)
    (ha : inner ℝ u (e a) = 0) (hb : inner ℝ u (e b) = 0) :
    |medDet u (e a) (e b)| = |a 0 * b 1 - a 1 * b 0| := by
  let r : Fin 3 → Space := ![u,e a,e b]
  let R : Matrix (Fin 3) (Fin 3) ℝ := fun i => (r i).ofLp
  have gram (i j : Fin 3) : (R * R.transpose) i j = inner ℝ (r j) (r i) := by
    rw [Matrix.mul_apply]
    change (∑ k : Fin 3, (r i) k * (r j) k) = _
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h := Matrix.det_mul R R.transpose
  rw [Matrix.det_transpose, Matrix.det_fin_three (R * R.transpose)] at h
  simp only [gram] at h
  simp [r, ha, hb, e.inner_map_map, hu] at h
  have ns (z : MedianE) : ‖z‖^2 = z 0 * z 0 + z 1 * z 1 := by
    calc
      _ = inner ℝ z z := (real_inner_self_eq_norm_sq z).symm
      _ = _ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two]
  rw [ns a, ns b] at h
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h
  have hsq : R.det ^ 2 = (a 0 * b 1 - a 1 * b 0)^2 := by nlinarith only [h]
  change |R.det| = _
  simpa only [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq

theorem median_project_det (u v w : Space) :
    medDet u (projection u v) (projection u w) = medDet u v w := by
  simp only [median_det_expand, projection, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem median_parameter_volume (S : Set VoxelPlane) :
    volume (WithLp.toLp 2 '' S : Set MedianE) = volume S := by
  have he : (WithLp.toLp 2 '' S : Set MedianE) = WithLp.ofLp ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨x.ofLp,hx,rfl⟩
  rw [he]
  exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_emb
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.measurableEmbedding S

theorem median_projected_sheet_area (u o v w : Space) (hu : ‖u‖ = 1)
    (S : Set VoxelPlane) :
    Measure.euclideanHausdorffMeasure 2
      ((fun p : VoxelPlane => projection u (o + p 0 • v + p 1 • w)) '' S) =
      ENNReal.ofReal |medDet u v w| * volume S := by
  obtain ⟨e,he⟩ := median_chart_exists u hu
  have hp (z : Space) : inner ℝ u (projection u z) = 0 := by
    simp [projection, inner_sub_right, inner_smul_right, hu]
  have lift (z : Space) : ∃ a, e a = projection u z := by
    change projection u z ∈ Set.range e
    rw [he]
    exact hp z
  obtain ⟨c,hc⟩ := lift o
  obtain ⟨a,ha⟩ := lift v
  obtain ⟨b,hb⟩ := lift w
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a 0,b 0;a 1,b 1]
  have hlin (p : VoxelPlane) : WithLp.toLp 2 (M.toLin' p) = p 0 • a + p 1 • b := by
    ext i
    fin_cases i <;>
      simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        PiLp.add_apply, PiLp.smul_apply] <;> ring
  let g : MedianE → Space := fun x => e (c + x)
  have hg : Isometry g := e.isometry.comp (isometry_add_left c)
  have hfun : (fun p : VoxelPlane => projection u (o + p 0 • v + p 1 • w)) =
      g ∘ WithLp.toLp 2 ∘ M.toLin' := by
    funext p
    change _ = e (c + WithLp.toLp 2 (M.toLin' p))
    rw [hlin, map_add, map_add, map_smul, map_smul, hc, ha, hb]
    simp [projection, inner_add_right, inner_smul_right, add_smul, mul_smul] <;> module
  have hd := median_chart_det u hu e a b (ha ▸ hp v) (hb ▸ hp w)
  rw [ha,hb,median_project_det] at hd
  rw [hfun, Set.image_comp, Set.image_comp, hg.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, median_parameter_volume,
    Measure.addHaar_image_linearMap, ← LinearMap.det_toMatrix']
  simp [M, Matrix.det_fin_two, hd, mul_comm]

def medianSorted : Set VoxelPlane := {p | 0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ 1}

theorem median_sorted_size : (1 : ℝ≥0∞) ≤ 2 * volume medianSorted := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
  have hM (p : VoxelPlane) : M.toLin' p = ![p 1,p 0] := by
    funext j
    fin_cases j <;> simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd : LinearMap.det M.toLin' = -1 := by
    rw [← LinearMap.det_toMatrix']; norm_num [M,Matrix.det_fin_two]
  have hu : Icc (0 : VoxelPlane) 1 ⊆ medianSorted ∪ (M.toLin' ⁻¹' medianSorted) := by
    intro p hp
    rcases le_total (p 0) (p 1) with h | h
    · exact Or.inl ⟨hp.1 0,h,hp.2 1⟩
    · right
      change M.toLin' p ∈ medianSorted
      rw [hM]
      exact ⟨hp.1 1,h,hp.2 0⟩
  calc
    (1 : ℝ≥0∞) = volume (Icc (0 : VoxelPlane) 1) := by simp [Real.volume_Icc_pi]
    _ ≤ _ := measure_mono hu
    _ ≤ _ := measure_union_le _ _
    _ = _ := by
      rw [Measure.addHaar_preimage_linearMap volume (by norm_num [hd]), hd]
      norm_num [two_mul]

theorem median_triangle_cover {m : ℕ} (c : Fin m → Cylinder)
    (K : Set Space) (hcov : Covers K c) (o v w : Space)
    (hs : ∀ p ∈ medianSorted, o + p 0 • v + p 1 • w ∈ K) (L : ℝ) (hpos : 0 ≤ L)
    (hL : ∀ i, L ≤ |medDet (c i).axis v w|) : L / 2 ≤ totalArea c := by
  let f := fun p : VoxelPlane => o + p 0 • v + p 1 • w
  let U := fun i : Fin m => {p ∈ medianSorted | f p ∈ (c i).carrier}
  have hU : medianSorted ⊆ ⋃ i, U i := by
    intro p hp
    obtain ⟨i,hi⟩ := hcov _ (hs p hp)
    exact Set.mem_iUnion.mpr ⟨i,hp,hi⟩
  have hi (i : Fin m) : (fun p => projection (c i).axis (f p)) '' U i ⊆ (c i).base := by
    rintro z ⟨p,hp,rfl⟩
    obtain ⟨b,hb,r,hr⟩ := hp.2
    change projection (c i).axis (f p) ∈ (c i).base
    rw [projection,hr]
    simpa [inner_add_right,inner_smul_right,(c i).perpendicular b hb,
      real_inner_self_eq_norm_sq,(c i).unit_axis] using hb
  let B := fun i : Fin m => Measure.euclideanHausdorffMeasure 2 (c i).base
  have hb (i : Fin m) : ENNReal.ofReal L * volume (U i) ≤ B i := by
    calc
      _ ≤ ENNReal.ofReal |medDet (c i).axis v w| * volume (U i) := by
        gcongr; exact hL i
      _ = _ := (median_projected_sheet_area (c i).axis o v w (c i).unit_axis (U i)).symm
      _ ≤ _ := measure_mono (hi i)
  have hm : volume medianSorted ≤ ∑ i, volume (U i) :=
    (measure_mono hU).trans (measure_iUnion_fintype_le volume U)
  have hsum : ENNReal.ofReal L * volume medianSorted ≤ ∑ i, B i := by
    calc
      _ ≤ ENNReal.ofReal L * (∑ i, volume (U i)) := by gcongr
      _ = _ := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hb i)
  have h : ENNReal.ofReal L ≤ 2 * ∑ i, B i := calc
    _ = ENNReal.ofReal L * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal L * (2 * volume medianSorted) := by gcongr; exact median_sorted_size
    _ = 2 * (ENNReal.ofReal L * volume medianSorted) := by ac_rfl
    _ ≤ _ := by gcongr
  have hfin : ∀ i ∈ Finset.univ, B i ≠ ⊤ := fun i _ => (c i).finite_area
  have hf : (∑ i, B i) ≠ ⊤ := by
    first | exact ENNReal.sum_ne_top.mpr hfin | exact ENNReal.sum_ne_top hfin
          | exact ne_of_lt (ENNReal.sum_lt_top.mpr (fun i hi => (hfin i hi).lt_top))
  have hreal := ENNReal.toReal_mono
    (show 2 * ∑ i, B i ≠ ⊤ from ENNReal.mul_ne_top (by norm_num) hf) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum hfin, ENNReal.toReal_ofReal hpos] at hreal
  change L / 2 ≤ ∑ i, (B i).toReal
  norm_num at hreal
  linarith

theorem median_diameter_bound (X Y H : Space) (x y t D : ℝ)
    (hX : ‖X‖ ≤ D/2) (hY : ‖Y‖ ≤ D/2) (hH : ‖H‖ ≤ D)
    (hu : ‖x • X + y • Y + t • H‖ = 1) :
    1 ≤ D/2 * (|x| + |y| + 2*|t|) := by
  calc
    1 = _ := hu.symm
    _ ≤ (‖x • X‖ + ‖y • Y‖) + ‖t • H‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |x| * ‖X‖ + |y| * ‖Y‖ + |t| * ‖H‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |x| * (D/2) + |y| * (D/2) + |t| * D := by gcongr
    _ = _ := by ring

noncomputable def medianV (X Y H : Space) (a b : ℝ) : Space :=
  (-a/2) • X + (-3*b/2) • Y + (1/2 : ℝ) • H

noncomputable def medianW (X Y H : Space) (a b : ℝ) : Space :=
  (3*a/2) • X + (b/2) • Y + (1/2 : ℝ) • H

theorem median_mix_det (X Y H : Space) (x y t a b : ℝ) :
    medDet (x • X + y • Y + t • H) (medianV X Y H a b) (medianW X Y H a b) =
      (-b*x + a*y + 2*a*b*t) * medDet X Y H := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i => ((![X,Y,H] : Fin 3 → Space) i).ofLp
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![x,y,t;-a/2,-3*b/2,1/2;3*a/2,b/2,1/2]
  have he : (fun i : Fin 3 => ((![x • X + y • Y + t • H,medianV X Y H a b,
      medianW X Y H a b] : Fin 3 → Space) i).ofLp) = M * A := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases i <;> simp [M,A,medianV,medianW,PiLp.add_apply,PiLp.smul_apply]
  rw [medDet,he,Matrix.det_mul]
  change M.det * A.det = _ * A.det
  congr 1
  simp [M,Matrix.det_fin_three] <;> ring

set_option maxHeartbeats 4000000 in
theorem median_choose (x y t : ℝ) :
    ∃ a b : ℝ, |a| = 1 ∧ |b| = 1 ∧ |-b*x + a*y + 2*a*b*t| = |x| + |y| + 2*|t| := by
  rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 t with ht | ht
  case inl.inl.inl => refine ⟨-1,1,by norm_num,by norm_num,?_⟩
  case inl.inl.inr => refine ⟨1,-1,by norm_num,by norm_num,?_⟩
  case inl.inr.inl => refine ⟨-1,-1,by norm_num,by norm_num,?_⟩
  case inl.inr.inr => refine ⟨1,1,by norm_num,by norm_num,?_⟩
  case inr.inl.inl => refine ⟨1,1,by norm_num,by norm_num,?_⟩
  case inr.inl.inr => refine ⟨-1,-1,by norm_num,by norm_num,?_⟩
  case inr.inr.inl => refine ⟨1,-1,by norm_num,by norm_num,?_⟩
  case inr.inr.inr => refine ⟨-1,1,by norm_num,by norm_num,?_⟩
  all_goals simp only [abs_eq_max_neg, max_def]; split_ifs <;> linarith

theorem median_opposite_edges_cover {m : ℕ} (c : Fin m → Cylinder)
    (K : Set Space) (hcov : Covers K c) (O X Y H : Space)
    (hK : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → |x| ≤ 1-t → |y| ≤ t →
      O + x • X + y • Y + t • H ∈ K)
    (D : ℝ) (hD : 0 < D) (hX : ‖X‖ ≤ D/2) (hY : ‖Y‖ ≤ D/2) (hH : ‖H‖ ≤ D)
    (x y t : ℝ) (haxes : ∀ i, (∃ k : ℝ, (c i).axis = k • X) ∨
      (∃ k : ℝ, (c i).axis = k • Y) ∨
      (∃ k : ℝ, (c i).axis = k • (x • X + y • Y + t • H))) :
    |medDet X Y H| / D ≤ totalArea c := by
  obtain ⟨a,b,ha,hb,hsel⟩ := median_choose x y t
  let o := O + (-a) • X
  let v := medianV X Y H a b
  let w := medianW X Y H a b
  have hs (p : VoxelPlane) (hp : p ∈ medianSorted) : o + p 0 • v + p 1 • w ∈ K := by
    obtain ⟨hl,hm,hu⟩ := hp
    let tx := a * (-1 - p 0/2 + 3*p 1/2)
    let ty := b * (-3*p 0/2 + p 1/2)
    let tt := (p 0 + p 1)/2
    have hex : o + p 0 • v + p 1 • w = O + tx • X + ty • Y + tt • H := by
      dsimp only [o,v,w,medianV,medianW,tx,ty,tt]
      module
    rw [hex]
    apply hK
    · dsimp [tt]; linarith
    · dsimp [tt]; linarith
    · dsimp only [tx,tt]; rw [abs_mul,ha,one_mul,abs_le]
      constructor <;> linarith
    · dsimp only [ty,tt]; rw [abs_mul,hb,one_mul,abs_le]
      constructor <;> linarith
  have good (i : Fin m) (r s z : ℝ) (he : (c i).axis = r • X + s • Y + z • H)
      (hsign : |-b*r + a*s + 2*a*b*z| = |r| + |s| + 2*|z|) :
      2/D * |medDet X Y H| ≤ |medDet (c i).axis v w| := by
    have hn := (c i).unit_axis
    rw [he] at hn
    have hh := median_diameter_bound X Y H r s z D hX hY hH hn
    change _ ≤ |medDet (c i).axis (medianV X Y H a b) (medianW X Y H a b)|
    rw [he,median_mix_det,abs_mul,hsign]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (div_le_iff₀ hD).mpr
    linarith only [hh]
  calc
    |medDet X Y H| / D = (2/D * |medDet X Y H|)/2 := by ring
    _ ≤ totalArea c := by
      apply median_triangle_cover c K hcov o v w hs _ (by positivity)
      intro i
      rcases haxes i with ⟨k,hk⟩ | ⟨k,hk⟩ | ⟨k,hk⟩
      · apply good i k 0 0 (by simpa using hk)
        simp [abs_mul,hb]
      · apply good i 0 k 0 (by simpa using hk)
        simp [abs_mul,ha]
      · apply good i (k*x) (k*y) (k*t) (by simpa [smul_add,smul_smul] using hk)
        rw [show -b*(k*x) + a*(k*y) + 2*a*b*(k*t) =
          k*(-b*x + a*y + 2*a*b*t) by ring, abs_mul,hsel]
        simp only [abs_mul]
        ring
```
