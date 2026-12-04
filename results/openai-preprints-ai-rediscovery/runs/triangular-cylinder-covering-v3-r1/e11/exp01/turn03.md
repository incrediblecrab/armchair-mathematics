```lean
theorem sweep_slant_origin (U V g A B h C L M : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hs : A+B=2)
    (ha : A^2=U+h) (hb : B^2=V+h) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hdiam : 4*C ≤ 4-(U+V)+2*g)
    (hCS : (B*L+A*M)^2 ≤ C*(B^2*U+2*A*B*g+A^2*V)) :
    |B*L+A*M| ≤ A*B+g+h := by
  let D := A*B+g+h
  have hs2 : (A+B)^2 = 4 := by rw [hs]; norm_num
  have hbudget : 2*C ≤ D := by dsimp [D]; nlinarith only [hs2,ha,hb,hdiam]
  have hD : 0 ≤ D := by linarith only [hbudget,hC]
  have hAB : A*B ≤ 1 := by nlinarith only [hs2,sq_nonneg (A-B)]
  have he : B^2*U+2*A*B*g+A^2*V = 2*A*B*D-4*h := by
    calc
      _ = 2*A*B*D-h*(A+B)^2 := by
        rw [show U=A^2-h by linarith only [ha],show V=B^2-h by linarith only [hb]]
        dsimp [D]
        ring
      _ = _ := by rw [hs2]; ring
  rw [he] at hCS
  have H : (B*L+A*M)^2 ≤ D^2 := by
    nlinarith only [hCS, mul_nonneg hC hh,
      mul_nonneg (sub_nonneg.mpr hbudget) (mul_nonneg (mul_pos hA hB).le hD),
      mul_nonneg (sub_nonneg.mpr hAB) (sq_nonneg D)]
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg hD] using Real.sqrt_le_sqrt H

theorem sweep_vertical_seam (U V g A₀ B₀ h Y m : ℝ)
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hs : A₀+B₀=2)
    (ha : A₀^2=U+h) (hb : B₀^2=V+h) (hh : 0 ≤ h) (hV : 0 < V)
    (hY : |A₀*Y-g| ≤ h) :
    ∃ A B x y : ℝ, A₀ ≤ A ∧ 0 < B ∧ A+B=2 ∧
      A^2=U+x^2 ∧ B^2=V+y^2 ∧ y^2 ≤ x^2 ∧
      g+x*y = A*(Y+m*(A-A₀)) := by
  let b := fun y : ℝ => Real.sqrt (V+y^2)
  let a := fun y : ℝ => 2-b y
  let x := fun y : ℝ => Real.sqrt ((a y)^2-U)
  let F := fun y : ℝ => g + x y*y - a y*(Y+m*(a y-A₀))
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
    nlinarith only [(abs_le.mp hY).1,ht2]
  have hr : 0 ≤ F t := by
    dsimp only [F]
    rw [xend _ ht2,aend _ ht2]
    nlinarith only [(abs_le.mp hY).2,ht2]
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
```
