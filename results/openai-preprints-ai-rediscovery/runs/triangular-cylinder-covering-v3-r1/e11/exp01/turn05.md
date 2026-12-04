```lean
def sweepReach (U V g C S T : ℝ) : Prop :=
  ∃ A B x y d e r : ℝ, 0 < A ∧ 0 < B ∧ A+B=2 ∧
    A^2=U+x^2 ∧ B^2=V+y^2 ∧
    |d| ≤ 1/2+B*r ∧ |e| ≤ 1/2-A*r ∧
    A^2*d+(g+x*y)*e=S ∧ (g+x*y)*d+B^2*e=T ∧
    C ≤ A^2*d^2+2*(g+x*y)*d*e+B^2*e^2-(A^2*B^2-(g+x*y)^2)*r^2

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

structure SweepBounds (U V g C L M : ℝ) : Prop where
  upos : 0 < U
  vpos : 0 < V
  ucap : U ≤ 1
  vcap : V ≤ 1
  detpos : 0 < U*V-g^2
  cnonneg : 0 ≤ C
  diam : 4*C ≤ 4-(U+V+2*|g|)
  cs : ∀ a b : ℝ, (a*L+b*M)^2 ≤ C*(a^2*U+2*a*b*g+b^2*V)

theorem SweepBounds.swap {U V g C L M : ℝ} (H : SweepBounds U V g C L M) :
    SweepBounds V U g C M L := by
  refine ⟨H.vpos,H.upos,H.vcap,H.ucap,by simpa [mul_comm] using H.detpos,
    H.cnonneg,by simpa [add_comm U V] using H.diam,?_⟩
  intro a b
  linarith only [H.cs b a]

#check sweep_slant_parameters
```
