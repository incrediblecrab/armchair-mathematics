```lean
theorem sweep_first_face {ι : Type*} [Fintype ι]
    (s v b : ι → ℝ) (hs : ∀ i, s i ≤ b i) (hv : ∃ i, 0 < v i) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, s i + t * v i ≤ b i) ∧
      ∃ i, 0 < v i ∧ s i + t * v i = b i := by
  classical
  let S := Finset.univ.filter (fun i => 0 < v i)
  let price := fun i => (b i - s i) / v i
  obtain ⟨i, hi⟩ := hv
  have hn : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S price hn
  have hjv : 0 < v j := (Finset.mem_filter.mp hj).2
  have ht : 0 ≤ price j := div_nonneg (sub_nonneg.mpr (hs j)) hjv.le
  refine ⟨price j, ht, ?_, j, hjv, ?_⟩
  · intro k
    by_cases hk : 0 < v k
    · have h := (le_div_iff₀ hk).mp
          (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
      linarith only [h]
    · linarith only [hs k, mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hk)]
  · dsimp [price]
    rw [div_mul_cancel₀ _ hjv.ne']
    ring

theorem sweep_two_slopes_normal (p q s t : ℝ) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ p*x+q*y ≤ 0 ∧ s*x+t*y ≤ 0 := by
  suffices ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ p*x+q*y = 0 by
    obtain ⟨x,y,hn,he⟩ := this
    by_cases h : s*x+t*y ≤ 0
    · exact ⟨x,y,hn,he.le,h⟩
    · exact ⟨-x,-y,by simpa using hn,by linarith only [he],by linarith only [h]⟩
  by_cases h : p = 0 ∧ q = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [h.1]⟩
  · refine ⟨q,-p,?_,by ring⟩
    by_cases hq : q = 0
    · exact Or.inr (neg_ne_zero.mpr (fun hp => h ⟨hp,hq⟩))
    · exact Or.inl hq

theorem sweep_slant_parameters (A B k S T : ℝ)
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

theorem sweep_rank_one_gram_det (U V g x y : ℝ)
    (hU : 0 < U) (hdet : 0 < U*V-g^2) :
    0 < (U+x^2)*(V+y^2)-(g+x*y)^2 := by
  by_contra! hn
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hU.le hn, mul_pos hU hdet,
    mul_nonneg (sq_nonneg x) hdet.le, sq_nonneg (U*y-g*x)]
```
