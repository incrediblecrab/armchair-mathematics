```lean
open scoped RealInnerProductSpace Matrix
open Submodule

namespace RailSheet

private abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable def det3 (u v w : Space) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) +
  u 1 * (v 2 * w 0 - v 0 * w 2) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

private noncomputable def param {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p v w : F) (x : E) : F := p + x 0 • v + x 1 • w

private noncomputable def paramL {F : Type*} [AddCommGroup F] [Module ℝ F]
    (v w : F) : E →ₗ[ℝ] F where
  toFun x := x 0 • v + x 1 • w
  map_add' x y := by
    change (x 0 + y 0) • v + (x 1 + y 1) • w =
      (x 0 • v + x 1 • w) + (y 0 • v + y 1 • w)
    simp only [add_smul]
    abel
  map_smul' r x := by
    change (r * x 0) • v + (r * x 1) • w = r • (x 0 • v + x 1 • w)
    rw [smul_add, smul_smul, smul_smul]

private theorem frame_area (e : E →ₗᵢ[ℝ] Space) (z : Space) (v w : E) (S : Set E) :
    area ((fun x : E => z + e (x 0 • v + x 1 • w)) '' S) =
      Real.sqrt (inner ℝ v v * inner ℝ w w - (inner ℝ v w)^2) *
        (volume S).toReal := by
  classical
  let L := paramL v w
  have hd : L.det = v 0 * w 1 - w 0 * v 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L, paramL]
  have dot (a b : E) : inner ℝ a b = a 0*b 0+a 1*b 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
  have hg : inner ℝ v v * inner ℝ w w - (inner ℝ v w)^2 = L.det^2 := by
    rw [dot v v, dot w w, dot v w, hd]
    ring
  have hL : volume (L '' S) = ENNReal.ofReal |L.det| * volume S :=
    Measure.addHaar_image_linearMap volume L S
  let f (y : E) := z + e y
  have hi : Isometry f := (isometry_add_left z).comp e.isometry
  have hS : (fun x : E => z + e (x 0 • v + x 1 • w)) '' S = f '' (L '' S) := by
    rw [Set.image_image]
    rfl
  have hv : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) :
      Measure E) = volume := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hdim : Module.finrank ℝ E = 2 := by simp [E]
  rw [hdim] at hv
  rw [hS, area, hi.euclideanHausdorffMeasure_image, hv, hL, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), hg, Real.sqrt_sq_eq_abs]

private theorem param_price (u p v w : Space) (hu : ‖u‖ = 1) (S : Set E) :
    shadowArea (param p v w '' S) u = |det3 u v w| * (volume S).toReal := by
  classical
  have hne : u ≠ 0 := by rintro rfl; simp at hu
  let V : Submodule ℝ Space := (ℝ ∙ u)ᗮ
  have hdim : Module.finrank ℝ V = 2 := by
    have H : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ V =
        Module.finrank ℝ Space := (ℝ ∙ u).finrank_add_finrank_orthogonal
    have hline : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hne
    have hthree : Module.finrank ℝ Space = 3 := by simp [Space]
    omega
  have hperp (a : Space) : inner ℝ u (projection u a) = 0 := by
    simp [projection, inner_sub_right, real_inner_smul_right, hu]
  have hmem (a : Space) : projection u a ∈ V := by
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [real_inner_smul_left, hperp]
  let B : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let e : E →ₗᵢ[ℝ] Space := V.subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  let q := B.repr ⟨projection u v, hmem v⟩
  let t := B.repr ⟨projection u w, hmem w⟩
  have hq : e q = projection u v := by simp [e, q]
  have ht : e t = projection u w := by simp [e, t]
  have dot (a b : Space) : inner ℝ a b =
      a 0*b 0+a 1*b 1+a 2*b 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply, mul_comm, add_assoc]
  have gram (a b : Space) : (det3 u a b)^2 =
      inner ℝ u u * (inner ℝ a a * inner ℝ b b - (inner ℝ a b)^2) -
      inner ℝ a a * (inner ℝ u b)^2 - inner ℝ b b * (inner ℝ u a)^2 +
      2 * inner ℝ u a * inner ℝ u b * inner ℝ a b := by
    simp only [det3, dot]
    ring
  have coord (a : Space) (i : Fin 3) : projection u a i = a i-inner ℝ u a*u i := rfl
  have hdet : det3 u (projection u v) (projection u w) = det3 u v w := by
    simp only [det3, coord]
    ring
  have hGram : inner ℝ q q * inner ℝ t t - (inner ℝ q t)^2 = (det3 u v w)^2 := by
    have H := gram (projection u v) (projection u w)
    rw [hdet, hperp v, hperp w, real_inner_self_eq_norm_sq u, hu, ← hq, ← ht] at H
    simpa [e.inner_map_map] using H.symm
  unfold shadowArea
  rw [Set.image_image]
  calc
    _ = area ((fun x : E => projection u p + e (x 0 • q + x 1 • t)) '' S) := by
      apply congrArg area
      apply Set.image_congr
      intro x _
      change projection u (p + x 0 • v + x 1 • w) =
        projection u p + e (x 0 • q + x 1 • t)
      rw [map_add, map_smul, map_smul, hq, ht]
      simp only [projection, inner_add_right, real_inner_smul_right, smul_sub,
        smul_smul, add_smul]
      abel
    _ = _ := by rw [frame_area, hGram, Real.sqrt_sq_eq_abs]

private theorem sheet_price {K : Set Space} {m : ℕ} (C : Fin m → Cylinder)
    (hc : Covers K C) (S : Set E) (p v w : Space) (hin : param p v w '' S ⊆ K)
    {r : ℝ} (hr : 0 ≤ r) (haxis : ∀ i, r ≤ |det3 (C i).axis v w|) :
    r*(volume S).toReal ≤ totalArea C := by
  classical
  have hn : 0 ≤ totalArea C :=
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  by_cases hfin : volume S = ⊤
  · simpa [hfin] using hn
  let D (i : Fin m) := S ∩ (param p v w ⁻¹' (C i).carrier)
  have hD (i) : volume (D i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have cov : S ⊆ ⋃ i, D i := by
    intro x hx
    obtain ⟨i,hi⟩ := hc _ (hin ⟨x,hx,rfl⟩)
    exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  have hsum : volume S ≤ ENNReal.ofReal (∑ i, (volume (D i)).toReal) := by
    calc
      _ ≤ volume (⋃ i, D i) := measure_mono cov
      _ ≤ ∑ i, volume (D i) := by simpa only [tsum_fintype] using measure_iUnion_le D
      _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hD i)).symm
        · exact fun _ _ => ENNReal.toReal_nonneg
  have hs : (volume S).toReal ≤ ∑ i, (volume (D i)).toReal := by
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg
      (fun _ _ => ENNReal.toReal_nonneg))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  calc
    _ ≤ r * ∑ i, (volume (D i)).toReal := mul_le_mul_of_nonneg_left hs hr
    _ = _ := Finset.mul_sum ..
    _ ≤ totalArea C := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ |det3 (C i).axis v w| * (volume (D i)).toReal :=
          mul_le_mul_of_nonneg_right (haxis i) ENNReal.toReal_nonneg
        _ = shadowArea (param p v w '' D i) (C i).axis :=
          (param_price _ _ _ _ (C i).unit_axis _).symm
        _ ≤ area (C i).base := by
          apply ENNReal.toReal_mono (C i).finite_area
          apply measure_mono
          rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
          have H : param p v w x ∈ (C i).carrier := hx.2
          rwa [quarterGrid_carrier_eq_preimage] at H

private noncomputable def chart (a b c : Space) : E →ᵃ[ℝ] Space where
  toFun := param a (b-a) (c-a)
  linear := paramL (b-a) (c-a)
  map_vadd' y x := by
    change a + (x 0 + y 0) • (b-a) + (x 1 + y 1) • (c-a) =
      (x 0 • (b-a) + x 1 • (c-a)) + (a + y 0 • (b-a) + y 1 • (c-a))
    simp only [add_smul]
    abel

private def x₀ : E := WithLp.toLp 2 ![(1:ℝ),0]
private def x₁ : E := WithLp.toLp 2 ![(0:ℝ),1]
private def refTri : Set E := convexHull ℝ {0,x₀,x₁}

private theorem tri_image (a b c : Space) :
    param a (b-a) (c-a) '' refTri = convexHull ℝ {a,b,c} := by
  have h0 : chart a b c 0 = a := by
    change a + (0:ℝ) • (b-a) + (0:ℝ) • (c-a) = a
    simp
  have h1 : chart a b c x₀ = b := by
    change a + (1:ℝ) • (b-a) + (0:ℝ) • (c-a) = b
    simp
  have h2 : chart a b c x₁ = c := by
    change a + (0:ℝ) • (b-a) + (1:ℝ) • (c-a) = c
    simp
  change chart a b c '' convexHull ℝ {0,x₀,x₁} = _
  rw [(chart a b c).image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton, h0, h1, h2]

private noncomputable def projL (u : Space) : Space →ₗ[ℝ] Space where
  toFun := projection u
  map_add' x y := by
    simp only [projection,inner_add_right,add_smul]
    abel
  map_smul' r x := by
    change projection u (r • x) = r • projection u x
    simp only [projection,real_inner_smul_right,smul_sub,smul_smul]

private theorem price_collapse (a b c d u : Space) (hu : ‖u‖ = 1)
    (h : projection u '' {a,b,c,d} = projection u '' {a,c,d}) :
    shadowArea (convexHull ℝ {a,b,c,d}) u =
      |det3 u (c-a) (d-a)| * (volume refTri).toReal := by
  rw [← param_price u a (c-a) (d-a) hu refTri, tri_image]
  apply congrArg area
  change (projL u).toAffineMap '' convexHull ℝ {a,b,c,d} =
    (projL u).toAffineMap '' convexHull ℝ {a,c,d}
  rw [(projL u).toAffineMap.image_convexHull, (projL u).toAffineMap.image_convexHull]
  exact congrArg (convexHull ℝ) h

private theorem min_le_shadow (K : Set Space) (u : Space) (hu : ‖u‖ = 1) :
    minShadowArea K ≤ shadowArea K u :=
  csInf_le ⟨0, by rintro _ ⟨_,_,rfl⟩; exact ENNReal.toReal_nonneg⟩ ⟨u,hu,rfl⟩

private theorem shift (u x : Space) (hu : ‖u‖ = 1) (t : ℝ) :
    projection u (x+t•u) = projection u x := by
  simp only [projection, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one, add_smul]
  abel

private theorem addC (x y : Space) (i : Fin 3) : (x+y) i = x i + y i := rfl
private theorem subC (x y : Space) (i : Fin 3) : (x-y) i = x i - y i := rfl
private theorem smulC (r : ℝ) (x : Space) (i : Fin 3) : (r•x) i = r*x i := rfl

private noncomputable def detL (v w : Space) : Space →ₗ[ℝ] ℝ where
  toFun u := det3 u v w
  map_add' u t := by simp only [det3,addC]; ring
  map_smul' t u := by
    change det3 (t • u) v w = t * det3 u v w
    simp only [det3,smulC]
    ring

private theorem half_of_sheet_directions (a b c d : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hdir : ∀ i, minShadowArea (convexHull ℝ {a,b,c,d}) ≤
      2 * |det3 (C i).axis (c-a) ((1/2 : ℝ) • b + (1/2 : ℝ) • d - a)| *
        (volume refTri).toReal) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  classical
  let K := convexHull ℝ ({a,b,c,d} : Set Space)
  let z := (1/2 : ℝ) • b + (1/2 : ℝ) • d
  have ha : a ∈ K := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ K := subset_convexHull ℝ _ (by simp)
  have hc' : c ∈ K := subset_convexHull ℝ _ (by simp)
  have hd : d ∈ K := subset_convexHull ℝ _ (by simp)
  have hz : z ∈ K := (convex_convexHull ℝ _) hb hd
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hin : param a (c-a) (z-a) '' refTri ⊆ K := by
    rw [tri_image]
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx :
      x = a ∨ x = c ∨ x = z) with rfl | rfl | rfl
    · exact ha
    · exact hc'
    · exact hz
  let J (i : Fin m) := |det3 (C i).axis (c-a) (z-a)|
  obtain ⟨o,_⟩ := hc a ha
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ J ⟨o,Finset.mem_univ _⟩
  have hp := sheet_price C hc refTri a (c-a) (z-a) hin
    (r := J j) (abs_nonneg _) (fun i => hj i (Finset.mem_univ i))
  have hdj : minShadowArea K ≤ 2 * J j * (volume refTri).toReal := hdir j
  change minShadowArea K / 2 ≤ totalArea C
  linarith only [hdj,hp]

theorem opposite_edge_cylinder_cover (a b c d : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hax : ∀ i, (∃ t : ℝ, b = a + t • (C i).axis) ∨
                (∃ t : ℝ, d = c + t • (C i).axis)) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  apply half_of_sheet_directions a b c d C hc
  intro i
  let u := (C i).axis
  let z := (1/2 : ℝ) • b + (1/2 : ℝ) • d
  have hu : ‖u‖ = 1 := (C i).unit_axis
  apply (min_le_shadow _ u hu).trans
  apply le_of_eq
  rcases hax i with ⟨t,ht⟩ | ⟨t,ht⟩
  · have hpb : projection u b = projection u a := ht ▸ shift u a hu t
    have H := price_collapse a b c d u hu (by
      ext x
      simp only [Set.image_insert_eq,Set.image_singleton,hpb,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto)
    have hdet : 2*det3 u (c-a) (z-a) = det3 u (c-a) (d-a) := by
      change b = a+t•u at ht
      simp only [z, ht, det3, addC, subC, smulC]
      ring
    have Habs := congrArg abs hdet
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at Habs
    exact H.trans (congrArg (fun x : ℝ => x*(volume refTri).toReal) Habs.symm)
  · have hpd : projection u d = projection u c := ht ▸ shift u c hu t
    have H := price_collapse a d c b u hu (by
      ext x
      simp only [Set.image_insert_eq,Set.image_singleton,hpd,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto)
    have hset : ({a,d,c,b} : Set Space) = {a,b,c,d} := by ext x; simp; tauto
    rw [hset] at H
    have hdet : 2*det3 u (c-a) (z-a) = det3 u (c-a) (b-a) := by
      change d = c+t•u at ht
      simp only [z, ht, det3, addC, subC, smulC]
      ring
    have Habs := congrArg abs hdet
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at Habs
    exact H.trans (congrArg (fun x : ℝ => x*(volume refTri).toReal) Habs.symm)

private theorem edge_budget (p q r s : Space) :
    minShadowArea (convexHull ℝ {p,q,r,s}) * ‖q-p‖ ≤
      |det3 (q-p) (r-p) (s-p)| * (volume refTri).toReal := by
  by_cases h : q-p = 0
  · rw [h,norm_zero,mul_zero]
    exact mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hn : 0 < ‖q-p‖ := norm_pos_iff.mpr h
  let u := ‖q-p‖⁻¹ • (q-p)
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖(‖q-p‖⁻¹ : ℝ)‖ * ‖q-p‖ from norm_smul _ _,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  have he : ‖q-p‖ • u = q-p := by simp [u,smul_smul,hn.ne']
  have hq : projection u q = projection u p := by
    calc
      projection u q = projection u (p + ‖q-p‖ • u) := by rw [he]; abel_nf
      _ = _ := shift u p hu _
  have H := price_collapse p q r s u hu (by
    ext x
    simp only [Set.image_insert_eq,Set.image_singleton,hq,Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto)
  have he' : det3 (q-p) (r-p) (s-p) = ‖q-p‖ * det3 u (r-p) (s-p) := by
    calc
      _ = detL (r-p) (s-p) (‖q-p‖ • u) := by rw [he]; rfl
      _ = _ := (detL (r-p) (s-p)).map_smul _ _
  calc
    _ ≤ shadowArea (convexHull ℝ {p,q,r,s}) u * ‖q-p‖ :=
      mul_le_mul_of_nonneg_right (min_le_shadow _ u hu) hn.le
    _ = _ := by rw [H,he',abs_mul,abs_of_nonneg hn.le]; ring

set_option maxHeartbeats 1000000 in
theorem tetrahedral_edge_cone_cover (a b c d : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hax : ∀ i, ∃ t : Fin 4 → ℝ, (∀ j, 0 ≤ t j) ∧
      ((C i).axis = ∑ j, t j • (![a-b,d-c,d-a,c-b] : Fin 4 → Space) j ∨
       (C i).axis = -(∑ j, t j • (![a-b,d-c,d-a,c-b] : Fin 4 → Space) j))) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  classical
  let K := convexHull ℝ ({a,b,c,d} : Set Space)
  let M := (volume refTri).toReal
  let z := (1/2 : ℝ) • b + (1/2 : ℝ) • d
  let g : Fin 4 → Space := ![a-b,d-c,d-a,c-b]
  let D := det3 (a-b) (c-a) (z-a)
  have gen (j : Fin 4) : det3 (g j) (c-a) (z-a) = D := by
    fin_cases j <;> simp [g,D,z,det3,subC,addC,smulC] <;> ring
  have edge (p q r s : Space)
      (hs : ({p,q,r,s} : Set Space) = {a,b,c,d})
      (hd : det3 (q-p) (r-p) (s-p) = -(2*D)) :
      minShadowArea K * ‖q-p‖ ≤ 2 * |D| * M := by
    have H := edge_budget p q r s
    rw [hs,hd,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at H
    exact H
  have cap (j : Fin 4) : minShadowArea K * ‖g j‖ ≤ 2 * |D| * M := by
    fin_cases j
    · apply edge b a d c
      · ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
      · simp only [D,z,det3,subC,addC,smulC]; ring
    · apply edge c d a b
      · ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
      · simp only [D,z,det3,subC,addC,smulC]; ring
    · apply edge a d b c
      · ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
      · simp only [D,z,det3,subC,addC,smulC]; ring
    · apply edge b c a d
      · ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
      · simp only [D,z,det3,subC,addC,smulC]; ring
  apply half_of_sheet_directions a b c d C hc
  intro i
  let u := (C i).axis
  have hu : ‖u‖ = 1 := (C i).unit_axis
  obtain ⟨t,ht,hdir⟩ := hax i
  change u = (∑ j, t j • g j) ∨ u = -(∑ j, t j • g j) at hdir
  have hn : 0 ≤ minShadowArea K :=
    le_csInf ⟨_,u,hu,rfl⟩ (by rintro _ ⟨_,_,rfl⟩; exact ENNReal.toReal_nonneg)
  have normeq : ‖u‖ = ‖∑ j, t j • g j‖ := by
    rcases hdir with H | H
    · rw [H]
    · rw [H,norm_neg]
  have length : 1 ≤ ∑ j, t j * ‖g j‖ := by
    calc
      1 = ‖∑ j, t j • g j‖ := hu.symm.trans normeq
      _ ≤ ∑ j, ‖t j • g j‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun j _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ht j)]
  let L := detL (c-a) (z-a)
  have lin : L (∑ j, t j • g j) = (∑ j, t j)*D := by
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    change t j * det3 (g j) (c-a) (z-a) = _
    rw [gen]
  have hd : |L u| = (∑ j, t j) * |D| := by
    have he : |L u| = |L (∑ j, t j • g j)| := by
      rcases hdir with H | H
      · rw [H]
      · rw [H,map_neg,abs_neg]
    rw [he,lin,abs_mul,abs_of_nonneg (Finset.sum_nonneg (s := Finset.univ) fun j _ => ht j)]
  change minShadowArea K ≤ 2 * |L u| * M
  calc
    _ = minShadowArea K * 1 := (mul_one _).symm
    _ ≤ minShadowArea K * ∑ j, t j * ‖g j‖ := mul_le_mul_of_nonneg_left length hn
    _ = ∑ j, t j * (minShadowArea K * ‖g j‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ j, t j * (2 * |D| * M) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cap j) (ht j)
    _ = _ := by rw [← Finset.sum_mul,hd]; ring

private noncomputable def crossMid (a b c d : Space) : Space :=
  (1/2 : ℝ) • ((d-a)+(c-b))

private theorem oriented_cover (a b c d : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hax : ∀ i, ∃ k x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      (C i).axis = k • (x • (a-b) + y • (d-c) + z • crossMid a b c d)) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  apply tetrahedral_edge_cone_cover a b c d C hc
  intro i
  obtain ⟨k,x,y,z,hx,hy,hz,hu⟩ := hax i
  refine ⟨![|k| * x, |k| * y, |k| * (z/2), |k| * (z/2)], ?_, ?_⟩
  · intro j
    fin_cases j <;> simp <;> positivity
  · rw [hu]
    by_cases hk : 0 ≤ k
    · left
      simp [Fin.sum_univ_succ, abs_of_nonneg hk, crossMid] <;> module
    · right
      simp [Fin.sum_univ_succ, abs_of_neg (lt_of_not_ge hk), crossMid] <;> module

private theorem orient_pair (a b : Space) (x : ℝ) :
    ∃ p q : Space, ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ∧
      x • (b-a) = |x| • (q-p) := by
  by_cases h : 0 ≤ x
  · exact ⟨a,b,Or.inl ⟨rfl,rfl⟩,by rw [abs_of_nonneg h]⟩
  · exact ⟨b,a,Or.inr ⟨rfl,rfl⟩,by rw [abs_of_neg (lt_of_not_ge h)]; module⟩

private theorem cramer (A B W v : Space) :
    det3 A B W • v =
      det3 v B W • A + det3 A v W • B + det3 A B v • W := by
  ext i
  fin_cases i <;> simp only [addC,smulC,det3] <;> ring

/-- Two opposite edge directions and any one further direction, in the physical metric. -/
set_option maxHeartbeats 1000000 in
theorem tetrahedral_two_edges_one_direction (a b c d v : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hax : ∀ i, (∃ k : ℝ, (C i).axis = k • (b-a)) ∨
                (∃ k : ℝ, (C i).axis = k • (d-c)) ∨
                (∃ k : ℝ, (C i).axis = k • v)) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  classical
  let A := b-a
  let B := d-c
  let W := crossMid a b c d
  let D := det3 A B W
  by_cases hD : D = 0
  · by_cases hab : b = a
    · apply opposite_edge_cylinder_cover a b c d C hc
      exact fun i => Or.inl ⟨0,by simp [hab]⟩
    · have hlen : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hd : det3 (b-a) (c-a) (d-a) = -D := by
        simp only [D,A,B,W,crossMid,det3,subC,addC,smulC]
        ring
      have hh := edge_budget a b c d
      rw [hd,hD,neg_zero,abs_zero,zero_mul] at hh
      have hmin : minShadowArea (convexHull ℝ {a,b,c,d}) ≤ 0 := by
        by_contra! h
        exact (not_lt_of_ge hh) (mul_pos h hlen)
      have hn : 0 ≤ totalArea C := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      linarith only [hmin,hn]
  obtain ⟨x,y,z,hv⟩ : ∃ x y z : ℝ, v = x • (b-a) + y • (d-c) + z • crossMid a b c d := by
    refine ⟨D⁻¹ * det3 v B W,D⁻¹ * det3 A v W,D⁻¹ * det3 A B v,?_⟩
    calc
      v = D⁻¹ • (det3 A B W • v) := by
        change v = D⁻¹ • (D • v)
        rw [smul_smul,inv_mul_cancel₀ hD,one_smul]
      _ = _ := by rw [cramer A B W v]; simp only [smul_add,smul_smul]; rfl
  obtain ⟨k,X,Y,Z,hZ,Hv⟩ : ∃ k X Y Z : ℝ, 0 ≤ Z ∧
      v = k • (X • (b-a) + Y • (d-c) + Z • crossMid a b c d) := by
    by_cases hz : 0 ≤ z
    · exact ⟨1,x,y,z,hz,by simpa using hv⟩
    · refine ⟨-1,-x,-y,-z,by linarith,?_⟩
      rw [hv]
      module
  obtain ⟨p,q,hpq,hX⟩ := orient_pair a b X
  obtain ⟨r,s,hrs,hY⟩ := orient_pair c d Y
  have hset : ({q,p,r,s} : Set Space) = {a,b,c,d} := by
    rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      ext e <;> simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto
  have hmid : crossMid a b c d = crossMid q p r s := by
    rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold crossMid <;> module
  obtain ⟨e,he⟩ : ∃ e : ℝ, b-a = e • (q-p) := by
    rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  obtain ⟨f,hf⟩ : ∃ f : ℝ, d-c = f • (s-r) := by
    rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  rw [hX,hY,hmid] at Hv
  rw [← hset] at hc ⊢
  apply oriented_cover q p r s C hc
  intro i
  rcases hax i with ⟨g,hg⟩ | ⟨g,hg⟩ | ⟨g,hg⟩
  · refine ⟨g*e,1,0,0,by norm_num,le_rfl,le_rfl,?_⟩
    rw [hg,he,smul_smul]
    simp
  · refine ⟨g*f,0,1,0,le_rfl,by norm_num,le_rfl,?_⟩
    rw [hg,hf,smul_smul]
    simp
  · refine ⟨g*k,|X|,|Y|,Z,abs_nonneg _,abs_nonneg _,hZ,?_⟩
    rw [hg,Hv,smul_smul]

end RailSheet
```
