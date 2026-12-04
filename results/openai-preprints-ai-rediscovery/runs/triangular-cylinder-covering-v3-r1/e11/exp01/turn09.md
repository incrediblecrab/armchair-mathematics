```lean
def sweepReach (U V g C S T : ℝ) : Prop :=
  ∃ A B x y d e r : ℝ, 0 < A ∧ 0 < B ∧ A+B=2 ∧
    A^2=U+x^2 ∧ B^2=V+y^2 ∧
    |d| ≤ 1/2+B*r ∧ |e| ≤ 1/2-A*r ∧
    A^2*d+(g+x*y)*e=S ∧ (g+x*y)*d+B^2*e=T ∧
    C ≤ A^2*d^2+2*(g+x*y)*d*e+B^2*e^2-(A^2*B^2-(g+x*y)^2)*r^2

def sweepOctagon (A B g h S T : ℝ) : Prop :=
  (∀ i : ℝ, i^2 = 1 → i*S ≤ A) ∧
  (∀ j : ℝ, j^2 = 1 → j*T ≤ B) ∧
  ∀ i j : ℝ, i^2 = 1 → j^2 = 1 →
    i*B*S+j*A*T ≤ A*B+i*j*g+h

theorem sweepReach_swap {U V g C S T : ℝ}
    (H : sweepReach V U g C T S) : sweepReach U V g C S T := by
  obtain ⟨B,A,y,x,e,d,r,hB,hA,hs,hb,ha,he,hd,hT,hS,hC⟩ := H
  refine ⟨A,B,x,y,d,e,-r,hA,hB,by linarith only [hs],ha,hb,
    by linarith only [hd],by linarith only [he],?_,?_,?_⟩
  · linarith only [hS]
  · linarith only [hT]
  · linarith only [hC]

theorem sweepReach_sign {U V g C S T i j : ℝ}
    (hi : i^2=1) (hj : j^2=1)
    (H : sweepReach U V (i*j*g) C (i*S) (j*T)) : sweepReach U V g C S T := by
  obtain ⟨A,B,x,y,d,e,r,hA,hB,hs,ha,hb,hd,he,hS,hT,hC⟩ := H
  have hai : |i|=1 := by rw [← Real.sqrt_sq_eq_abs,hi,Real.sqrt_one]
  have haj : |j|=1 := by rw [← Real.sqrt_sq_eq_abs,hj,Real.sqrt_one]
  have hk : g+(i*x)*(j*y)=i*j*(i*j*g+x*y) := by
    linear_combination -(j^2*g)*hi-g*hj
  refine ⟨A,B,i*x,j*y,i*d,j*e,r,hA,hB,hs,by simpa [mul_pow,hi] using ha,
    by simpa [mul_pow,hj] using hb,by simpa [abs_mul,hai] using hd,
    by simpa [abs_mul,haj] using he,?_,?_,?_⟩
  · rw [hk]
    linear_combination i*hS + S*hi + i*(i*j*g+x*y)*e*hj
  · rw [hk]
    linear_combination j*hT + T*hj + j*(i*j*g+x*y)*d*hi
  · rw [hk]
    have hmix : (i*j*(i*j*g+x*y))*(i*d)*(j*e)=(i*j*g+x*y)*d*e := by
      linear_combination j^2*(i*j*g+x*y)*d*e*hi + (i*j*g+x*y)*d*e*hj
    simp only [mul_pow,hi,hj,one_mul]
    linarith only [hC,hmix]

def SweepAxisLaw : Prop := ∀ U V g C A₀ B₀ h T X Y : ℝ,
  0 ≤ U → 0 < V → 4*C ≤ 4-(U+V+2*|g|) →
  0 < A₀ → 0 < B₀ → A₀+B₀=2 → A₀^2=U+h → B₀^2=V+h → 0 ≤ h →
  |A₀*T-g| ≤ h → 0 < X →
  ∃ t : ℝ, 0 ≤ t ∧ sweepReach U V g C (A₀+t*X) (T+t*Y)

def SweepSlantLaw : Prop := ∀ U V g C A B h S T : ℝ,
  0 < A → 0 < B → A+B=2 → A^2=U+h → B^2=V+h → 0 ≤ h →
  0 < U → 0 < U*V-g^2 → 4*C ≤ 4-(U+V)+2*g →
  S ≤ A → T ≤ B → B*S+A*T=A*B+g+h → sweepReach U V g C S T

private theorem sweep_signed_axis (axis : SweepAxisLaw)
    {U V g C A B h S T X Y i : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hdiam : 4*C ≤ 4-(U+V+2*|g|))
    (hA : 0 < A) (hB : 0 < B) (hs : A+B=2)
    (ha : A^2=U+h) (hb : B^2=V+h) (hh : 0 ≤ h)
    (H : sweepOctagon A B g h S T) (hi : i^2=1) (hv : 0 < i*X) (hf : i*S=A) :
    ∃ t : ℝ, 0 ≤ t ∧ sweepReach U V g C (S+t*X) (T+t*Y) := by
  have hab : |i|=1 := by rw [← Real.sqrt_sq_eq_abs,hi,Real.sqrt_one]
  have h₁ := H.2.2 i 1 hi (by norm_num)
  have h₂ := H.2.2 i (-1) hi (by norm_num)
  have he : |A*T-i*g| ≤ h := abs_le.mpr
    ⟨by linarith only [h₂,congrArg (fun z : ℝ => B*z) hf],
     by linarith only [h₁,congrArg (fun z : ℝ => B*z) hf]⟩
  obtain ⟨t,ht,hr⟩ := axis U V (i*g) C A B h T (i*X) Y hU.le hV
    (by simpa [abs_mul,hab] using hdiam) hA hB hs ha hb hh he hv
  refine ⟨t,ht,sweepReach_sign (i:=i) (j:=1) hi (by norm_num) ?_⟩
  simp only [mul_one,one_mul]
  rwa [show i*(S+t*X)=A+t*(i*X) by linarith only [hf]]

theorem sweep_lift_boundary (axis : SweepAxisLaw) (slant : SweepSlantLaw)
    {U V g C A B h S T X Y : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hdet : 0 < U*V-g^2)
    (hdiam : 4*C ≤ 4-(U+V+2*|g|))
    (hA : 0 < A) (hB : 0 < B) (hs : A+B=2)
    (ha : A^2=U+h) (hb : B^2=V+h) (hh : 0 ≤ h)
    (H : sweepOctagon A B g h S T)
    (hit : (∃ i : ℝ, i^2=1 ∧ 0 < i*X ∧ i*S=A) ∨
      (∃ j : ℝ, j^2=1 ∧ 0 < j*Y ∧ j*T=B) ∨
      ∃ i j : ℝ, i^2=1 ∧ j^2=1 ∧ i*B*S+j*A*T=A*B+i*j*g+h) :
    ∃ t : ℝ, 0 ≤ t ∧ sweepReach U V g C (S+t*X) (T+t*Y) := by
  rcases hit with ⟨i,hi,hv,hf⟩ | ⟨j,hj,hv,hf⟩ | ⟨i,j,hi,hj,hf⟩
  · exact sweep_signed_axis axis hU hV hdiam hA hB hs ha hb hh H hi hv hf
  · have H' : sweepOctagon B A g h T S := by
      refine ⟨H.2.1,H.1,fun j i hj hi => ?_⟩
      linarith only [H.2.2 i j hi hj]
    obtain ⟨t,ht,hr⟩ := sweep_signed_axis (Y:=X) axis hV hU
      (by simpa [add_comm V U] using hdiam) hB hA (by linarith only [hs])
      hb ha hh H' hj hv hf
    exact ⟨t,ht,sweepReach_swap hr⟩
  · have hi' : |i|=1 := by rw [← Real.sqrt_sq_eq_abs,hi,Real.sqrt_one]
    have hj' : |j|=1 := by rw [← Real.sqrt_sq_eq_abs,hj,Real.sqrt_one]
    have hab : |i*j*g|=|g| := by simp [abs_mul,hi',hj']
    have hk : -|g| ≤ i*j*g := hab ▸ neg_abs_le (i*j*g)
    have hr := slant U V (i*j*g) C A B h (i*S) (j*T) hA hB hs ha hb hh hU
      (by simpa only [mul_pow,hi,hj,one_mul] using hdet)
      (by linarith only [hdiam,hk]) (H.1 i hi) (H.2.1 j hj)
      (by linarith only [hf])
    exact ⟨0,le_rfl,by simpa using sweepReach_sign hi hj hr⟩
```
