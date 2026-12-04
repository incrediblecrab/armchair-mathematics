```lean
structure SweepBounds (U V g C L M : ℝ) : Prop where
  upos : 0 < U
  vpos : 0 < V
  ucap : U ≤ 1
  vcap : V ≤ 1
  detpos : 0 < U*V-g^2
  cnonneg : 0 ≤ C
  diam : 4*C ≤ 4-(U+V+2*|g|)
  cs : ∀ a b : ℝ, (a*L+b*M)^2 ≤ C*(a^2*U+2*a*b*g+b^2*V)

theorem sweep_plane_norm (u v : Space) (a b : ℝ) :
    ‖a • u + b • v‖^2 =
      a^2*‖u‖^2+2*a*b*inner ℝ u v+b^2*‖v‖^2 := by
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem sweep_slope_norm (c u v : Space) (a b : ℝ) :
    ‖c+(a • u + b • v)‖^2 =
      ‖c‖^2+2*(a*inner ℝ c u+b*inner ℝ c v)+
        (a^2*‖u‖^2+2*a*b*inner ℝ u v+b^2*‖v‖^2) := by
  rw [norm_add_sq_real,sweep_plane_norm,inner_add_right,real_inner_smul_right,
    real_inner_smul_right]

theorem sweep_bounds_of_edges (c u v : Space)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hi : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • u + b • v ≠ 0)
    (hd : ∀ i j : ℝ, i^2=1 → j^2=1 →
      ‖c+((i/2) • u+(j/2) • v)‖ ≤ 1) :
    SweepBounds (‖u‖^2) (‖v‖^2) (inner ℝ u v) (‖c‖^2) (inner ℝ c u) (inner ℝ c v) := by
  let U := ‖u‖^2
  let V := ‖v‖^2
  let g := inner ℝ u v
  have hU₀ : u ≠ 0 := by simpa using hi 1 0 (Or.inl one_ne_zero)
  have hV₀ : v ≠ 0 := by simpa using hi 0 1 (Or.inr one_ne_zero)
  have hU : 0 < U := pow_pos (norm_pos_iff.mpr hU₀) 2
  have hV : 0 < V := pow_pos (norm_pos_iff.mpr hV₀) 2
  have hdpos : 0 < ‖(-g) • u+U • v‖^2 :=
    pow_pos (norm_pos_iff.mpr (hi (-g) U (Or.inr hU.ne'))) 2
  rw [sweep_plane_norm] at hdpos
  change 0 < (-g)^2*U+2*(-g)*U*g+U^2*V at hdpos
  have hdet : 0 < U*V-g^2 := by
    by_contra! h
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hU.le h,hdpos]
  have corner (i j : ℝ) (hi' : i^2=1) (hj' : j^2=1) :
      ‖c‖^2+2*((i/2)*inner ℝ c u+(j/2)*inner ℝ c v)+
          ((i/2)^2*U+2*(i/2)*(j/2)*g+(j/2)^2*V) ≤ 1 := by
    have H := pow_le_pow_left₀ (norm_nonneg _) (hd i j hi' hj') 2
    simpa only [sweep_slope_norm,one_pow,U,V,g] using H
  refine ⟨hU,hV,by simpa using pow_le_pow_left₀ (norm_nonneg u) hu 2,
    by simpa using pow_le_pow_left₀ (norm_nonneg v) hv 2,hdet,sq_nonneg _,?_,?_⟩
  · change 4*‖c‖^2 ≤ 4-(U+V+2*|g|)
    rcases le_total 0 g with hp|hn
    · rw [abs_of_nonneg hp]
      linarith only [corner 1 1 (by norm_num) (by norm_num),
        corner (-1) (-1) (by norm_num) (by norm_num)]
    · rw [abs_of_nonpos hn]
      linarith only [corner 1 (-1) (by norm_num) (by norm_num),
        corner (-1) 1 (by norm_num) (by norm_num)]
  · intro a b
    have H : |inner ℝ c (a • u+b • v)| ≤ ‖c‖*‖a • u+b • v‖ := by
      exact abs_real_inner_le_norm _ _
    have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
    simpa only [sq_abs,mul_pow,inner_add_right,real_inner_smul_right,sweep_plane_norm] using H'

def sweepReach (U V g C S T : ℝ) : Prop :=
  ∃ A B x y d e r : ℝ, 0 < A ∧ 0 < B ∧ A+B=2 ∧
    A^2=U+x^2 ∧ B^2=V+y^2 ∧
    |d| ≤ 1/2+B*r ∧ |e| ≤ 1/2-A*r ∧
    A^2*d+(g+x*y)*e=S ∧ (g+x*y)*d+B^2*e=T ∧
    C ≤ A^2*d^2+2*(g+x*y)*d*e+B^2*e^2-(A^2*B^2-(g+x*y)^2)*r^2

theorem sweep_ray_to_menu {U V g C L M X Y : ℝ} (menu : Set (ℝ × ℝ))
    (hU : 0 < U) (hdet : 0 < U*V-g^2)
    (hside : ∀ P ∈ menu, P.1*X+P.2*Y ≤ 0)
    (hray : ∃ t : ℝ, 0 ≤ t ∧ sweepReach U V g C (-L+t*X) (-M+t*Y)) :
    ∃ A B k d e r : ℝ, 0 < A ∧ 0 < B ∧ A+B=2 ∧ 0 < A^2*B^2-k^2 ∧
      |d| ≤ 1/2+B*r ∧ |e| ≤ 1/2-A*r ∧
      (∀ a b : ℝ, U*a^2+2*g*a*b+V*b^2 ≤ A^2*a^2+2*k*a*b+B^2*b^2) ∧
      ∀ P ∈ menu, C+2*(L*P.1+M*P.2)+U*P.1^2+2*g*P.1*P.2+V*P.2^2 ≤
        A^2*(P.1-d)^2+2*k*(P.1-d)*(P.2-e)+B^2*(P.2-e)^2-(A^2*B^2-k^2)*r^2 := by
  obtain ⟨t,ht,A,B,x,y,d,e,r,hA,hB,hs,ha,hb,hd,he,hS,hT,hC⟩ := hray
  refine ⟨A,B,g+x*y,d,e,r,hA,hB,hs,?_,hd,he,?_,?_⟩
  · rw [ha,hb]
    by_contra! hn
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hU.le hn,mul_pos hU hdet,
      mul_nonneg (sq_nonneg x) hdet.le,sq_nonneg (U*y-g*x)]
  · intro a b
    rw [ha,hb]
    nlinarith only [sq_nonneg (a*x+b*y)]
  · rintro ⟨p,q⟩ hP
    have hv := mul_nonpos_of_nonneg_of_nonpos ht (hside (p,q) hP)
    dsimp only at hv ⊢
    have hcross : p*(A^2*d+(g+x*y)*e+L)+q*((g+x*y)*d+B^2*e+M) ≤ 0 := by
      rw [hS,hT]
      linarith only [hv]
    rw [ha,hb] at hC hcross ⊢
    nlinarith only [hC,hcross,sq_nonneg (p*x+q*y)]
```
