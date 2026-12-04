```lean
noncomputable def sheetVec (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
noncomputable def sheetU (e f : ℝ) := sheetVec 0 (e*Real.sqrt 2) (f*Real.sqrt 2)
noncomputable def sheetV (e f : ℝ) := sheetVec 1 (-e*Real.sqrt 2/2) (f*Real.sqrt 2/2)
noncomputable def sheetO (e f : ℝ) := sheetVec 0 (-e*Real.sqrt 2/2) (-f*Real.sqrt 2/2)
noncomputable def sheetPoint (e f : ℝ) (p : ℝ × ℝ) : Space :=
  p.1 • sheetU e f + p.2 • sheetV e f + sheetO e f

noncomputable def sheetDomain : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2 ∈ Icc (z.1-1) (1-z.1)}

noncomputable def sheetTet : Set Space :=
  {z | |z 1| ≤ Real.sqrt 2*((1+z 0)/2) ∧ |z 2| ≤ Real.sqrt 2*((1-z 0)/2)}

lemma sheetPoint_mem {e f : ℝ} (he : |e| = 1) (hf : |f| = 1)
    {p : ℝ × ℝ} (hp : p ∈ sheetDomain) : sheetPoint e f p ∈ sheetTet := by
  obtain ⟨⟨ht,_⟩,hx,hy⟩ := hp
  have hs : |p.1-(1+p.2)/2| ≤ (1+p.2)/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hw : |p.1-(1-p.2)/2| ≤ (1-p.2)/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  let r := Real.sqrt 2
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  change |p.1*(e*r)+p.2*(-e*r/2)+(-e*r/2)| ≤ r*((1+(p.1*0+p.2*1+0))/2) ∧
    |p.1*(f*r)+p.2*(f*r/2)+(-f*r/2)| ≤ r*((1-(p.1*0+p.2*1+0))/2)
  simp only [mul_zero,mul_one,zero_add,add_zero]
  rw [show p.1*(e*r)+p.2*(-e*r/2)+(-e*r/2) = (e*r)*(p.1-(1+p.2)/2) by ring,
    show p.1*(f*r)+p.2*(f*r/2)+(-f*r/2) = (f*r)*(p.1-(1-p.2)/2) by ring]
  simp only [abs_mul, he,hf,abs_of_nonneg hr,one_mul]
  exact ⟨mul_le_mul_of_nonneg_left hs hr,mul_le_mul_of_nonneg_left hw hr⟩

lemma sheet_proj_affine (u U V O : Space) (t x : ℝ) :
    projection u (t • U + x • V + O) =
      t • projection u U + x • projection u V + projection u O := by
  simp only [projection,inner_add_right,real_inner_smul_right,smul_sub,add_smul,mul_smul]
  abel

lemma sheet_carrier_projection (c : Cylinder) {z : Space} (hz : z ∈ c.carrier) :
    projection c.axis z ∈ c.base := by
  obtain ⟨b,hb,r,rfl⟩ := hz
  simpa [projection,inner_add_right,real_inner_smul_right,c.perpendicular b hb,
    real_inner_self_eq_norm_sq,c.unit_axis] using hb

lemma sheet_inner_coords (v w : Space) :
    inner ℝ v w = v 0*w 0 + v 1*w 1 + v 2*w 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  <;> ring

noncomputable def sheetJac (u : Space) (e f : ℝ) : ℝ :=
  e*f*(2*u 0)+f*(Real.sqrt 2*u 1)-e*(Real.sqrt 2*u 2)

lemma sheet_edge_jac {u : Space} (hu : ‖u‖ = 1)
    (hx : u 0 = 0) (hyz : u 1 = 0 ∨ u 2 = 0) {e f : ℝ}
    (he : |e| = 1) (hf : |f| = 1) : 2 ≤ (sheetJac u e f)^2 := by
  have hn := real_inner_self_eq_norm_sq u
  rw [hu,sheet_inner_coords] at hn
  have he2 : e^2 = 1 := by rw [← sq_abs,he]; norm_num
  have hf2 : f^2 = 1 := by rw [← sq_abs,hf]; norm_num
  obtain h | h := hyz <;>
    simp [sheetJac,hx,h,mul_pow,he2,hf2,Real.sq_sqrt] at hn ⊢ <;> nlinarith

lemma sheet_family_bound {m : ℕ} (c : Fin m → Cylinder) (K : Set Space)
    (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → Space) (r : ℝ) (hr : 0 ≤ r)
    (hd : volume D = 1) (hF : ∀ p ∈ D, F p ∈ K) (hcover : Covers K c)
    (hcharge : ∀ i, ENNReal.ofReal r * volume {p ∈ D | F p ∈ (c i).carrier} ≤
      Measure.euclideanHausdorffMeasure 2 (c i).base) :
    r ≤ totalArea c := by
  classical
  let S := fun i : Fin m => {p ∈ D | F p ∈ (c i).carrier}
  have hsub : D ⊆ ⋃ i, S i := by
    intro p hp
    obtain ⟨i,hi⟩ := hcover _ (hF p hp)
    exact mem_iUnion.mpr ⟨i,hp,hi⟩
  have Hv : volume D ≤ ∑ i, volume (S i) := calc
    _ ≤ volume (⋃ i, S i) := measure_mono hsub
    _ ≤ ∑' i, volume (S i) := measure_iUnion_le _
    _ = _ := tsum_fintype _
  have H : ENNReal.ofReal r ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := calc
    _ = ENNReal.ofReal r * volume D := by rw [hd,mul_one]
    _ ≤ ENNReal.ofReal r * ∑ i, volume (S i) := mul_le_mul_right' Hv _
    _ = ∑ i, ENNReal.ofReal r * volume (S i) := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hcharge i)
  have ht : (∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => (c i).finite_area)
  have H' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ht).mpr H
  simpa only [ENNReal.toReal_ofReal hr, ENNReal.toReal_sum (fun i _ => (c i).finite_area),
    totalArea,area] using H'

#check Ioc_ae_eq_Icc
#check MeasureTheory.Ioc_ae_eq_Icc
#check MeasureTheory.restrict_congr_set
#check Measure.restrict_congr_set
#check MeasureTheory.lintegral_Icc_eq_lintegral_Ioc
#check MeasureTheory.integral_Icc_eq_integral_Ioc
#check MeasureTheory.measure_congr
#check ENNReal.toReal_mono
```
