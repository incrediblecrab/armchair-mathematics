```lean
open scoped NNReal ENNReal

namespace TrianglePrice

private abbrev E := EuclideanSpace ℝ (Fin 2)

private theorem transport_le
    {I X Y : Type*} [Nonempty I]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : I → X) (g : I → Y) (S : Set I)
    (h : ∀ a b, dist (g a) (g b) ≤ dist (f a) (f b)) :
    Measure.hausdorffMeasure 2 (g '' S) ≤
      Measure.hausdorffMeasure 2 (f '' S) := by
  classical
  let T : X → Y := fun x => g (Function.invFun f x)
  have hT (i : I) : T (f i) = g i := by
    have hi : f (Function.invFun f (f i)) = f i := Function.invFun_eq ⟨i, rfl⟩
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    simpa only [T, hi, dist_self] using h (Function.invFun f (f i)) i
  have him : T '' (f '' S) = g '' S := by
    rw [Set.image_image]
    exact Set.image_congr fun i _ => hT i
  have hl : LipschitzOnWith 1 T (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
    simpa only [hT, NNReal.coe_one, one_mul] using h a b
  rw [← him]
  simpa [ENNReal.one_rpow] using hl.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)

private theorem planar_haar :
    (Measure.euclideanHausdorffMeasure 2 : Measure E).IsAddHaarMeasure := by
  have hd : Module.finrank ℝ E = 2 := by simp [E]
  have h : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) :
      Measure E).IsAddHaarMeasure := inferInstance
  simpa only [hd] using h

private theorem norm_price
    (u p : Space) (F : E →ₗ[ℝ] Space) (L : E →ₗ[ℝ] E)
    (hlen : ∀ v, ‖projection u (F v)‖ = ‖L v‖) (S : Set E) :
    shadowArea ((fun t => p + F t) '' S) u =
      |LinearMap.det L| * (Measure.euclideanHausdorffMeasure 2 S).toReal := by
  let g (v : E) := projection u (p + F v)
  have hg (x y : E) : dist (g x) (g y) = dist (L x) (L y) := by
    have he : g x - g y = projection u (F (x-y)) := by
      rw [map_sub]
      simp only [g, projection, inner_add_right, inner_sub_right, add_smul, sub_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, he, ← L.map_sub, hlen]
  have hr : Measure.hausdorffMeasure 2 (g '' S) =
      Measure.hausdorffMeasure 2 (L '' S) :=
    le_antisymm (transport_le L g S fun a b => (hg a b).le)
      (transport_le g L S fun a b => (hg a b).ge)
  have he : Measure.euclideanHausdorffMeasure 2 (g '' S) =
      Measure.euclideanHausdorffMeasure 2 (L '' S) := by
    simp [Measure.euclideanHausdorffMeasure, hr]
  have : (Measure.euclideanHausdorffMeasure 2 : Measure E).IsAddHaarMeasure := planar_haar
  have hd : Measure.euclideanHausdorffMeasure 2 (L '' S) =
      ENNReal.ofReal |LinearMap.det L| * Measure.euclideanHausdorffMeasure 2 S :=
    Measure.addHaar_image_linearMap _ L S
  unfold shadowArea area
  rw [Set.image_image]
  change (Measure.euclideanHausdorffMeasure 2 (g '' S)).toReal = _
  rw [he, hd, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem cholesky (X Y : Space) :
    ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ r^2 = ‖X‖^2 ∧
      r*s = inner ℝ X Y ∧ s^2+t^2 = ‖Y‖^2 := by
  by_cases hx : X = 0
  · subst X
    exact ⟨0, 0, ‖Y‖, le_rfl, norm_nonneg _, by simp, by simp, by simp⟩
  let r := ‖X‖
  let s := inner ℝ X Y / r
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hrs : r*s = inner ℝ X Y := by
    dsimp only [s]
    field_simp [hr.ne']
  have hb : |s| ≤ ‖Y‖ := by
    dsimp only [s]
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    simpa only [r, mul_comm ‖Y‖ ‖X‖] using abs_real_inner_le_norm X Y
  have hs : s^2 ≤ ‖Y‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hb 2
  refine ⟨r,s,Real.sqrt (‖Y‖^2-s^2),hr.le,Real.sqrt_nonneg _,rfl,hrs,?_⟩
  rw [Real.sq_sqrt (sub_nonneg.mpr hs)]
  ring

private theorem comb_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A B : V) (x y : ℝ) :
    ‖x • A + y • B‖^2 =
      x^2 * ‖A‖^2 + 2*x*y*(inner ℝ A B) + y^2 * ‖B‖^2 := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

private theorem gram_price
    (u p : Space) (F : E →ₗ[ℝ] Space) (b : OrthonormalBasis (Fin 2) ℝ E) (S : Set E) :
    let X := projection u (F (b 0))
    let Y := projection u (F (b 1))
    shadowArea ((fun v => p + F v) '' S) u =
      Real.sqrt (‖X‖^2 * ‖Y‖^2 - (inner ℝ X Y)^2) *
        (Measure.euclideanHausdorffMeasure 2 S).toReal := by
  classical
  intro X Y
  let B := b.toBasis
  obtain ⟨r,s,t,hr,ht,hrr,hrs,hst⟩ := cholesky X Y
  let L : E →ₗ[ℝ] E := B.constr ℝ ![r • B 0, s • B 0 + t • B 1]
  have h0 : L (B 0) = r • B 0 := by simp [L]
  have h1 : L (B 1) = s • B 0 + t • B 1 := by simp [L]
  have hdet : LinearMap.det L = r*t := by
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, h0, h1]
  have hnB (i : Fin 2) : ‖B i‖ = 1 := by simp [B]
  have horth : inner ℝ (B 0) (B 1) = 0 := by simp [B]
  have hlen (v : E) : ‖projection u (F v)‖ = ‖L v‖ := by
    let x := B.repr v 0
    let y := B.repr v 1
    have hv : v = x • B 0 + y • B 1 := by
      simpa only [x,y,Fin.sum_univ_two] using (B.sum_repr v).symm
    have hf : projection u (F v) = x • X + y • Y := by
      calc
        _ = projection u (F (x • B 0 + y • B 1)) :=
          congrArg (fun w => projection u (F w)) hv
        _ = _ := by
          change projection u (F (x • B 0 + y • B 1)) =
            x • projection u (F (B 0)) + y • projection u (F (B 1))
          simp only [projection, map_add, map_smul, inner_add_right, real_inner_smul_right,
            add_smul, smul_sub, smul_smul]
          abel
    have hl : L v = (x*r+y*s) • B 0 + (y*t) • B 1 := by
      calc
        _ = L (x • B 0 + y • B 1) := congrArg L hv
        _ = _ := by
          rw [map_add, map_smul, map_smul, h0, h1]
          simp only [smul_add, smul_smul, add_smul]
          abel
    have hsq : ‖projection u (F v)‖^2 = ‖L v‖^2 := by
      simp only [hf, hl, comb_sq, hnB, horth]
      rw [← hrr, ← hst, ← hrs]
      ring
    calc
      _ = Real.sqrt (‖projection u (F v)‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖L v‖^2) := congrArg Real.sqrt hsq
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  have hgram : ‖X‖^2 * ‖Y‖^2 - (inner ℝ X Y)^2 = (r*t)^2 := by
    rw [← hrr, ← hst, ← hrs]
    ring
  rw [norm_price u p F L hlen S, hdet, hgram, abs_of_nonneg (mul_nonneg hr ht),
    Real.sqrt_sq (mul_nonneg hr ht)]

def triple (u a b : Space) : ℝ :=
  u 0 * (a 1*b 2-a 2*b 1) + u 1 * (a 2*b 0-a 0*b 2) + u 2 * (a 0*b 1-a 1*b 0)

private theorem dot_three (a b : Space) :
    inner ℝ a b = a 0*b 0 + a 1*b 1 + a 2*b 2 := by
  first
  | change (∑ i : Fin 3, b i * a i) = _
    simp [Fin.sum_univ_succ] <;> ring
  | change (∑ i : Fin 3, a i * b i) = _
    simp [Fin.sum_univ_succ] <;> ring
  | simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply] <;> ring

set_option maxHeartbeats 2000000 in
private theorem gram_eq_triple (u a b : Space) (hu : ‖u‖ = 1) :
    Real.sqrt (‖projection u a‖^2 * ‖projection u b‖^2 -
      (inner ℝ (projection u a) (projection u b))^2) = |triple u a b| := by
  have hunit : inner ℝ u u = 1 := by simp [real_inner_self_eq_norm_sq, hu]
  have projDot (x y : Space) :
      inner ℝ (projection u x) (projection u y) =
        inner ℝ x y - inner ℝ u x * inner ℝ u y := by
    simp only [projection, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hunit]
    rw [real_inner_comm x u] <;> ring
  have he : ‖projection u a‖^2 * ‖projection u b‖^2 -
      (inner ℝ (projection u a) (projection u b))^2 = (triple u a b)^2 := by
    calc
      _ = (inner ℝ a a - (inner ℝ u a)^2) * (inner ℝ b b - (inner ℝ u b)^2) -
            (inner ℝ a b - inner ℝ u a * inner ℝ u b)^2 := by
          simp only [← real_inner_self_eq_norm_sq, projDot]
          ring
      _ = (triple u a b)^2 + (1-inner ℝ u u) *
            (inner ℝ a a * inner ℝ b b - (inner ℝ a b)^2) := by
          simp only [dot_three, triple]
          ring
      _ = _ := by rw [hunit]; ring
  rw [he, Real.sqrt_sq_eq_abs]

private theorem hull_image (F : E →ₗ[ℝ] Space) (p : Space) (S : Set E) :
    (fun x => p + F x) '' convexHull ℝ S =
      convexHull ℝ ((fun x => p + F x) '' S) := by
  let f (x : E) := p + F x
  have mix (x y : E) (a b : ℝ) (hab : a+b=1) :
      f (a • x + b • y) = a • f x + b • f y := by
    calc
      _ = (a • p + b • p) + (a • F x + b • F y) := by
        simp only [f, map_add, map_smul, ← add_smul a b p, hab, one_smul]
      _ = _ := by simp only [f, smul_add]; abel
  change f '' convexHull ℝ S = convexHull ℝ (f '' S)
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply convexHull_min (t := f ⁻¹' convexHull ℝ (f '' S)) _ _ hx
    · intro y hy
      exact subset_convexHull ℝ _ ⟨y,hy,rfl⟩
    · intro y hy z hz a b ha hb hab
      change f (a • y + b • z) ∈ _
      rw [mix _ _ _ _ hab]
      exact convex_convexHull ℝ _ hy hz ha hb hab
  · apply convexHull_min
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,subset_convexHull ℝ _ hx,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
      exact ⟨_,convex_convexHull ℝ _ hx hy ha hb hab,mix x y a b hab⟩

noncomputable def referenceArea (b : OrthonormalBasis (Fin 2) ℝ E) : ℝ :=
  (Measure.euclideanHausdorffMeasure 2
    (convexHull ℝ ({0,b 0,b 1} : Set E))).toReal

/-- All triangular faces use the same planar area factor, so it need not be
evaluated to compare a triangulated base price with a triangulated shadow. -/
theorem projected_triangle_determinant (u p q r : Space) (hu : ‖u‖ = 1)
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    shadowArea (convexHull ℝ ({p,q,r} : Set Space)) u =
      |triple u (q-p) (r-p)| * referenceArea b := by
  classical
  let F : E →ₗ[ℝ] Space := b.toBasis.constr ℝ ![q-p,r-p]
  have h0 : F (b 0) = q-p := by change F (b.toBasis 0) = _; simp [F]
  have h1 : F (b 1) = r-p := by change F (b.toBasis 1) = _; simp [F]
  have hq : p + F (b 0) = q := by rw [h0]; abel
  have hr : p + F (b 1) = r := by rw [h1]; abel
  let S := convexHull ℝ ({0,b 0,b 1} : Set E)
  have him : (fun x => p + F x) '' S = convexHull ℝ ({p,q,r} : Set Space) := by
    dsimp only [S]
    rw [hull_image]
    simp [hq,hr]
  rw [← him]
  simpa only [h0,h1,gram_eq_triple _ _ _ hu,referenceArea,S] using gram_price u p F b S

theorem referenceArea_pos (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 < referenceArea b := by
  classical
  let B := b.toBasis
  let S := convexHull ℝ ({0,b 0,b 1} : Set E)
  let μ : Measure E := Measure.euclideanHausdorffMeasure 2
  have : μ.IsAddHaarMeasure := planar_haar
  let c (i : Fin 2) : E →ₗ[ℝ] ℝ := B.coord i
  have hc (i : Fin 2) : Continuous (c i) := (c i).continuous_of_finiteDimensional
  let O := (c 0 ⁻¹' Ioo 0 (1/2 : ℝ)) ∩ (c 1 ⁻¹' Ioo 0 (1/2 : ℝ))
  have ho : IsOpen O := (isOpen_Ioo.preimage (hc 0)).inter (isOpen_Ioo.preimage (hc 1))
  have hn : O.Nonempty := by
    refine ⟨(1/4 : ℝ) • B 0 + (1/4 : ℝ) • B 1, ?_⟩
    change (B.repr ((1/4 : ℝ) • B 0 + (1/4 : ℝ) • B 1) 0 ∈ Ioo 0 (1/2 : ℝ)) ∧
      (B.repr ((1/4 : ℝ) • B 0 + (1/4 : ℝ) • B 1) 1 ∈ Ioo 0 (1/2 : ℝ))
    norm_num [Set.mem_Ioo,Finsupp.single_apply]
  have hz : (0:E) ∈ S := subset_convexHull ℝ _ (by simp)
  have hv (i : Fin 2) : B i ∈ S := by
    apply subset_convexHull
    fin_cases i <;> simp [B]
  have hcS : Convex ℝ S := convex_convexHull ℝ _
  have hedge (i : Fin 2) (z : ℝ) (hl : 0 ≤ z) (hh : z ≤ 1) : z • B i ∈ S := by
    simpa only [smul_zero,zero_add] using
      hcS hz (hv i) (sub_nonneg.mpr hh) hl (show 1-z+z=1 by ring)
  have hsub : O ⊆ S := by
    intro w hw
    let x := B.repr w 0
    let y := B.repr w 1
    change (0 < x ∧ x < 1/2) ∧ (0 < y ∧ y < 1/2) at hw
    have h0 := hedge 0 (2*x) (by linarith [hw.1.1]) (by linarith [hw.1.2])
    have h1 := hedge 1 (2*y) (by linarith [hw.2.1]) (by linarith [hw.2.2])
    have h := hcS h0 h1 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)+1/2=1)
    have hw' : x • B 0 + y • B 1 = w := by
      simpa only [x,y,Fin.sum_univ_two] using B.sum_repr w
    simpa only [smul_smul,show (1/2:ℝ)*(2*x)=x by ring,
      show (1/2:ℝ)*(2*y)=y by ring,hw'] using h
  have hp : 0 < μ S := (ho.measure_pos μ hn).trans_le (measure_mono hsub)
  have hb : S ⊆ Metric.closedBall (0:E) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simp [Metric.mem_closedBall]
  have hfin : μ (Metric.closedBall (0:E) 1) < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hSfin : μ S < ⊤ := (measure_mono hb).trans_lt hfin
  change 0 < (μ S).toReal
  exact ENNReal.toReal_pos hp.ne' hSfin.ne

end TrianglePrice
```
