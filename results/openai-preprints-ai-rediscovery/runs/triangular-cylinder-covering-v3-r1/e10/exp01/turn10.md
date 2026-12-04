```lean
-- The missing starting point for the diamond ray exists whenever both
-- matched edges realize the diameter.  No orthogonality of those edges,
-- or of their midpoint displacement, is needed.
theorem sweptCone_metric_origin (c u v : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hg : |inner ℝ u v| < 1)
    (hc : ∀ i ∈ ({-(1/2),1/2} : Set ℝ), ∀ j ∈ ({-(1/2),1/2} : Set ℝ),
      ‖c+i • u+j • v‖ ≤ 1) :
    let g := inner ℝ u v
    ‖c‖^2 ≤ (1 - |g|)/2 ∧ ∃ a b : ℝ, |a| + |b| ≤ 1 ∧
      a+g*b = -(inner ℝ c u) ∧ b+g*a = -(inner ℝ c v) := by
  intro g
  let l := inner ℝ c u
  let r := inner ℝ c v
  have expand (i j : ℝ) :
      ‖c+i • u+j • v‖^2 = ‖c‖^2+i^2+j^2+2*i*l+2*j*r+2*i*j*g := by
    simp only [norm_add_sq_real, norm_smul, hu, hv, mul_one, Real.norm_eq_abs,
      sq_abs, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    change _ = ‖c‖^2+i^2+j^2+2*i*(inner ℝ c u)+2*j*(inner ℝ c v)+2*i*j*(inner ℝ u v)
    ring
  have upper (i : ℝ) (hi : i ∈ ({-(1/2),1/2} : Set ℝ)) (j : ℝ)
      (hj : j ∈ ({-(1/2),1/2} : Set ℝ)) :
      ‖c‖^2+i^2+j^2+2*i*l+2*j*r+2*i*j*g ≤ 1 := by
    rw [← expand]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hc i hi j hj) 2
  have bound : ‖c‖^2 ≤ (1 - |g|)/2 := by
    rcases le_total 0 g with h | h
    · rw [abs_of_nonneg h]
      linarith only [upper (1/2) (by simp) (1/2) (by simp),
        upper (-(1/2)) (by simp) (-(1/2)) (by simp)]
    · rw [abs_of_nonpos h]
      linarith only [upper (1/2) (by simp) (-(1/2)) (by simp),
        upper (-(1/2)) (by simp) (1/2) (by simp)]
  have low (i j : ℝ) : 0 ≤ ‖c‖^2+i^2+j^2+2*i*l+2*j*r+2*i*j*g := by
    rw [← expand]
    exact sq_nonneg _
  have hp : |l+r| ≤ 1+g := by
    rw [abs_le]
    constructor <;> linarith only [bound,neg_abs_le g,
      low (1/2) (1/2), low (-(1/2)) (-(1/2))]
  have hm : |l-r| ≤ 1-g := by
    rw [abs_le]
    constructor <;> linarith only [bound,le_abs_self g,
      low (1/2) (-(1/2)), low (-(1/2)) (1/2)]
  have habsg : |g| < 1 := hg
  obtain ⟨hlg,hug⟩ := abs_lt.mp habsg
  have hpos : 0 < 1+g := by linarith
  have hneg : 0 < 1-g := by linarith
  let s := -(l+r)/(1+g)
  let d := -(l-r)/(1-g)
  have ss : |s| ≤ 1 := by
    dsimp [s]
    rw [abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    exact hp
  have dd : |d| ≤ 1 := by
    dsimp [d]
    rw [abs_div, abs_neg, abs_of_pos hneg, div_le_iff₀ hneg, one_mul]
    exact hm
  have se : s*(1+g) = -(l+r) := div_mul_cancel₀ _ hpos.ne'
  have de : d*(1-g) = -(l-r) := div_mul_cancel₀ _ hneg.ne'
  obtain ⟨slo,shi⟩ := abs_le.mp ss
  obtain ⟨dlo,dhi⟩ := abs_le.mp dd
  refine ⟨bound,(s+d)/2,(s-d)/2,?_,?_,?_⟩
  · rcases le_total 0 ((s+d)/2) with H | H <;>
      rcases le_total 0 ((s-d)/2) with J | J <;>
      simp only [abs_of_nonneg, abs_of_nonpos, H, J] <;> linarith
  · change (s+d)/2+g*((s-d)/2) = -l
    linarith only [se,de]
  · change (s-d)/2+g*((s+d)/2) = -r
    linarith only [se,de]

-- A single nonzero ray direction works for any two oblique covectors,
-- even when they are antiparallel. Horizontal axes need no ray test:
-- their cone coefficient is identically p²+2gpq+q².
theorem sweptCone_two_covectors (A B C D : ℝ) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ A*u+B*v ≤ 0 ∧ C*u+D*v ≤ 0 := by
  by_cases h : A = 0 ∧ B = 0
  · obtain ⟨rfl,rfl⟩ := h
    by_cases hC : C ≤ 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp,by simpa using hC⟩
    · exact ⟨-1,0,Or.inl (by norm_num),by simp,by linarith⟩
  · by_cases s : C*B-D*A ≤ 0
    · refine ⟨B,-A,?_,by linarith,by linarith⟩
      by_contra! H
      exact h ⟨by linarith [H.2],H.1⟩
    · refine ⟨-B,A,?_,by linarith,by linarith⟩
      by_contra! H
      exact h ⟨H.2,by linarith [H.1]⟩
```
