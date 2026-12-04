```lean
def sweepReach (U V g C S T : ℝ) : Prop :=
  ∃ A B x y d e r : ℝ, 0 < A ∧ 0 < B ∧ A+B=2 ∧
    A^2=U+x^2 ∧ B^2=V+y^2 ∧
    |d| ≤ 1/2+B*r ∧ |e| ≤ 1/2-A*r ∧
    A^2*d+(g+x*y)*e=S ∧ (g+x*y)*d+B^2*e=T ∧
    C ≤ A^2*d^2+2*(g+x*y)*d*e+B^2*e^2-(A^2*B^2-(g+x*y)^2)*r^2

private theorem sweep_axis_end_budget (U V g x y C : ℝ)
    (hU : 0 ≤ U) (hy : y^2 ≤ x^2)
    (hC : 4*C ≤ 4-(U+V+2*|g|)) :
    4*C*(U+x^2) ≤ 4*(U+x^2) -
      ((U+x^2)*(V+y^2)-(g+x*y)^2) := by
  have hA : 0 ≤ U+x^2 := by positivity
  have hxy : |x*y| ≤ U+x^2 := abs_le.mpr
    ⟨by nlinarith only [sq_nonneg (x+y),hy,hU],
     by nlinarith only [sq_nonneg (x-y),hy,hU]⟩
  have hg : -(g*(x*y)) ≤ |g| * (U+x^2) := calc
    _ ≤ |g*(x*y)| := neg_le_abs _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy (abs_nonneg g)
  nlinarith only [mul_le_mul_of_nonneg_right hC hA, hg,
    mul_nonneg hU (show 0 ≤ U+x^2-y^2 by linarith only [hy,hU]), sq_nonneg g]

private theorem sweep_vertical_seam (U V g A₀ B₀ h T m : ℝ)
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hs : A₀+B₀=2)
    (ha : A₀^2=U+h) (hb : B₀^2=V+h) (hh : 0 ≤ h) (hV : 0 < V)
    (hT : |A₀*T-g| ≤ h) :
    ∃ A B x y : ℝ, A₀ ≤ A ∧ 0 < B ∧ A+B=2 ∧
      A^2=U+x^2 ∧ B^2=V+y^2 ∧ y^2 ≤ x^2 ∧
      g+x*y = A*(T+m*(A-A₀)) := by
  let b := fun y : ℝ => Real.sqrt (V+y^2)
  let a := fun y : ℝ => 2-b y
  let x := fun y : ℝ => Real.sqrt ((a y)^2-U)
  let F := fun y : ℝ => g + x y*y - a y*(T+m*(a y-A₀))
  let t := Real.sqrt h
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2=h := Real.sq_sqrt hh
  have bend (y : ℝ) (hy : y^2=h) : b y=B₀ := by
    unfold b
    rw [hy,← hb,Real.sqrt_sq hB₀.le]
  have aend (y : ℝ) (hy : y^2=h) : a y=A₀ := by
    dsimp only [a]
    rw [bend y hy]
    linarith only [hs]
  have xend (y : ℝ) (hy : y^2=h) : x y=t := by
    dsimp only [x]
    rw [aend y hy,show A₀^2-U=h by linarith only [ha]]
  have htm : (-t)^2=h := by rw [neg_sq,ht2]
  have hl : F (-t) ≤ 0 := by
    dsimp only [F]
    rw [xend _ htm,aend _ htm]
    nlinarith only [(abs_le.mp hT).1,ht2]
  have hr : 0 ≤ F t := by
    dsimp only [F]
    rw [xend _ ht2,aend _ ht2]
    nlinarith only [(abs_le.mp hT).2,ht2]
  have hc : Continuous F := by dsimp only [F,x,a,b]; fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (show -t ≤ t by linarith)
    hc.continuousOn (show (0:ℝ) ∈ Icc (F (-t)) (F t) from ⟨hl,hr⟩)
  have hy2 : y^2 ≤ h := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1),ht2]
  have hbpos : 0 < b y := Real.sqrt_pos.mpr (by nlinarith only [hV,sq_nonneg y])
  have hb2 : (b y)^2=V+y^2 := Real.sq_sqrt (by nlinarith only [hV,sq_nonneg y])
  have hbnd : b y ≤ B₀ := by
    apply le_of_not_gt
    intro hn
    nlinarith only [mul_pos (sub_pos.mpr hn) (add_pos hbpos hB₀),hb2,hb,hy2]
  have hab : a y+b y=2 := by dsimp only [a]; ring
  have han : A₀ ≤ a y := by linarith only [hs,hab,hbnd]
  have hxlo : h ≤ (a y)^2-U := by
    nlinarith only [pow_le_pow_left₀ hA₀.le han 2,ha]
  have hx2 : (x y)^2=(a y)^2-U := Real.sq_sqrt (hh.trans hxlo)
  refine ⟨a y,b y,x y,y,han,hbpos,hab,by linarith only [hx2],hb2,
    by linarith only [hy2,hxlo,hx2],?_⟩
  exact sub_eq_zero.mp he

theorem sweepReach_axis_past (U V g C A₀ B₀ h T X Y : ℝ)
    (hU : 0 ≤ U) (hV : 0 < V)
    (hdiam : 4*C ≤ 4-(U+V+2*|g|))
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hs : A₀+B₀=2)
    (ha : A₀^2=U+h) (hb : B₀^2=V+h) (hh : 0 ≤ h)
    (hT : |A₀*T-g| ≤ h) (hX : 0 < X) :
    ∃ t : ℝ, 0 ≤ t ∧ sweepReach U V g C (A₀+t*X) (T+t*Y) := by
  obtain ⟨A,B,x,y,hAA,hB,hs',ha',hb',hy,hk⟩ :=
    sweep_vertical_seam U V g A₀ B₀ h T (Y/X)
      hA₀ hB₀ hs ha hb hh hV hT
  have hA := hA₀.trans_le hAA
  let t := (A-A₀)/X
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hAA) hX.le
  have htX : A₀+t*X=A := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hX.ne']
    ring
  have hk' : g+x*y=A*(T+t*Y) := by
    convert hk using 1 <;> dsimp only [t] <;> ring
  have hd : |1/A| = 1/A := abs_of_pos (one_div_pos.mpr hA)
  have hbgt := sweep_axis_end_budget U V g x y C hU hy hdiam
  rw [← ha',← hb'] at hbgt
  have hcost : C ≤ (4*A^2-(A^2*B^2-(g+x*y)^2))/(4*A^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hbgt]
  refine ⟨t,ht,A,B,x,y,1/A,0,1/(2*A),hA,hB,hs',ha',hb',?_,?_,?_,?_,?_⟩
  · rw [hd]
    apply le_of_eq
    field_simp
    linarith only [hs']
  · simp only [abs_zero]
    apply le_of_eq
    field_simp
    <;> ring
  · rw [htX]
    field_simp
    <;> ring
  · rw [hk']
    field_simp
    <;> ring
  · apply hcost.trans_eq
    field_simp
    <;> ring

private theorem sweep_slant_parameters (A B k S T : ℝ)
    (hB : 0 < B) (hs : A+B=2) (hk : k < A*B)
    (hS : S ≤ A) (hT : T ≤ B) (hf : B*S+A*T=A*B+k) :
    ∃ d e r : ℝ, 0 ≤ d ∧ 0 ≤ e ∧
      d=1/2+B*r ∧ e=1/2-A*r ∧ A^2*d+k*e=S ∧ k*d+B^2*e=T := by
  let Z := A*B-k
  have hz : 0 < Z := sub_pos.mpr hk
  let d := (B-T)/Z
  let e := (A-S)/Z
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hT) hz.le
  have he : 0 ≤ e := div_nonneg (sub_nonneg.mpr hS) hz.le
  have hdm : d*(A*B-k)=B-T := div_mul_cancel₀ _ hz.ne'
  have hem : e*(A*B-k)=A-S := div_mul_cancel₀ _ hz.ne'
  have cancel (x y : ℝ) (h : (x-y)*(A*B-k)=0) : x=y :=
    sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hz.ne')
  have hsum : A*d+B*e=1 := cancel _ _ (by linear_combination A*hdm+B*hem-hf)
  let r := (d-1/2)/B
  have hr : r*B=d-1/2 := div_mul_cancel₀ _ hB.ne'
  refine ⟨d,e,r,hd,he,by linarith only [hr],?_,?_,?_⟩
  · have H : (e-(1/2-A*r))*B=0 := by
      linear_combination hsum+A*hr-(1/2)*hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hB.ne')
  · exact cancel _ _ (by linear_combination A^2*hdm+k*hem-A*hf)
  · exact cancel _ _ (by linear_combination k*hdm+B^2*hem-B*hf)

theorem sweepReach_slant (U V g C A B h S T : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hs : A+B=2)
    (ha : A^2=U+h) (hb : B^2=V+h) (hh : 0 ≤ h)
    (hU : 0 < U) (hdet : 0 < U*V-g^2)
    (hdiam : 4*C ≤ 4-(U+V)+2*g)
    (hS : S ≤ A) (hT : T ≤ B) (hf : B*S+A*T=A*B+g+h) :
    sweepReach U V g C S T := by
  let z := Real.sqrt h
  have hz : z^2=h := Real.sq_sqrt hh
  have hzz : z*z=h := by linarith only [hz]
  have hgdet : 0 < A^2*B^2-(g+h)^2 := by
    rw [ha,hb]
    by_contra! hn
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hU.le hn, mul_pos hU hdet,
      mul_nonneg hh hdet.le, mul_nonneg hh (sq_nonneg (U-g))]
  have hk : g+h < A*B := by
    by_contra! hn
    nlinarith only [hgdet,pow_le_pow_left₀ (mul_pos hA hB).le hn 2]
  obtain ⟨d,e,r,hd,he,hdr,her,hp,hq⟩ :=
    sweep_slant_parameters A B (g+h) S T hB hs hk hS hT (by linarith only [hf])
  refine ⟨A,B,z,z,d,e,r,hA,hB,hs,hz.symm ▸ ha,hz.symm ▸ hb,
    (abs_of_nonneg hd).trans_le hdr.le,(abs_of_nonneg he).trans_le her.le,
    by rwa [hzz],by rwa [hzz],?_⟩
  rw [hzz,hdr,her]
  have hi (k : ℝ) : A^2*(1/2+B*r)^2+2*k*(1/2+B*r)*(1/2-A*r)+B^2*(1/2-A*r)^2-
      (A^2*B^2-k^2)*r^2=(A*B+k)/2+((A*B-k)*r+(A-B)/2)^2 := by ring
  rw [hi]
  have hs2 : (A+B)^2=4 := by rw [hs]; norm_num
  nlinarith only [hs2,ha,hb,hdiam,sq_nonneg ((A*B-(g+h))*r+(A-B)/2)]
```
