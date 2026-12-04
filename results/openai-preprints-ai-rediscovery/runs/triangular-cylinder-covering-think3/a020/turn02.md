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
  map_vadd' x y := by
    change a + (x 0 + y 0) • (b-a) + (x 1 + y 1) • (c-a) =
      (x 0 • (b-a) + x 1 • (c-a)) + (a + y 0 • (b-a) + y 1 • (c-a))
    simp only [add_smul]
    abel

private def x₀ : E := WithLp.toLp 2 ![(1:ℝ),0]
private def x₁ : E := WithLp.toLp 2 ![(0:ℝ),1]
private def refTri : Set E := convexHull ℝ {0,x₀,x₁}

private theorem hull_map {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (f : X →ᵃ[ℝ] Y) (A : Set X) :
    f '' convexHull ℝ A = convexHull ℝ (f '' A) := by
  first
  | exact f.image_convexHull A
  | exact?
  | apply le_antisymm
    · apply Set.image_subset_iff.mpr
      apply convexHull_min
      · exact fun x hx => subset_convexHull ℝ _ ⟨x,hx,rfl⟩
      · exact (convex_convexHull ℝ _).affine_preimage f
    · apply convexHull_min (Set.image_mono (subset_convexHull ℝ A))
      exact (convex_convexHull ℝ A).affine_image f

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
  rw [hull_map]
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
  rw [hull_map, hull_map]
  exact congrArg (convexHull ℝ) h

theorem opposite_edge_cylinder_cover (a b c d : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hax : ∀ i, (∃ t : ℝ, b = a + t • (C i).axis) ∨
                (∃ t : ℝ, d = c + t • (C i).axis)) :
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
  have hprice := sheet_price C hc refTri a (c-a) (z-a) hin
    (r := J j) (abs_nonneg _) (fun i => hj i (Finset.mem_univ i))
  let u := (C j).axis
  have hu : ‖u‖ = 1 := (C j).unit_axis
  have hmin : minShadowArea K ≤ shadowArea K u :=
    csInf_le ⟨0, by rintro _ ⟨_,_,rfl⟩; exact ENNReal.toReal_nonneg⟩ ⟨u,hu,rfl⟩
  have shift (x : Space) (t : ℝ) : projection u (x+t•u) = projection u x := by
    simp only [projection, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one, add_smul]
    abel
  have addC (x y : Space) (i : Fin 3) : (x+y) i = x i + y i := rfl
  have subC (x y : Space) (i : Fin 3) : (x-y) i = x i - y i := rfl
  have smulC (r : ℝ) (x : Space) (i : Fin 3) : (r•x) i = r*x i := rfl
  have htwo : shadowArea K u = 2 * J j * (volume refTri).toReal := by
    rcases hax j with ⟨t,ht⟩ | ⟨t,ht⟩
    · have hpb : projection u b = projection u a := ht ▸ shift a t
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
    · have hpd : projection u d = projection u c := ht ▸ shift c t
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
  change minShadowArea K / 2 ≤ totalArea C
  linarith only [hmin, htwo, hprice]

end RailSheet
```
