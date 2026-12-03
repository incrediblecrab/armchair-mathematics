```lean
-- Keep the retained blockers in the induced graph. Its independence
-- number is exactly |T|. The first nontrivial thinning deletes N[w]
-- for a single blocker w; this avoids any division of expectations.
-- L is the number of deleted vertices, E the edges internal to them.
theorem thinning_delete_ratio {n s D L E d x : ℝ}
    (hn : 0 < n) (hs : 1 ≤ s) (hD : 4 ≤ D)
    (hL : 0 < L) (hroom : 4*L ≤ n) (hE : 0 ≤ E)
    (hdeg : d*(n-L) = n*D - 2*D*L + 2*E)
    (hdrop : 2*E < D*L) (hx : x ≤ s-1)
    (hcost : 4*s*E/(n*D) + 2*s*L/(n*Real.log D) < 1) :
    2 ≤ d ∧ d < D ∧ x*d/((n-L)*Real.log d) < s*D/(n*Real.log D) := by
  have hN : 0 < n-L := by linarith
  have hdpos : 0 < D := by linarith
  have hlog := Real.log_pos (show 1 < D by linarith)
  have hlo : D/2 ≤ d := by
    apply le_of_mul_le_mul_right (a := n-L)
    · nlinarith only [hdeg, hE, mul_nonneg hdpos.le (show 0 ≤ n-3*L by linarith)]
    · exact hN
  have hhi : d < D := by
    apply lt_of_mul_lt_mul_right (a := n-L)
    · linarith only [hdeg, hdrop]
    · exact hN.le
  have hd : 0 < d := by linarith
  have hdlog := Real.log_pos (show 1 < d by linarith)
  have hr : D/d - 1 ≤ 2*L/n := by
    have hr' : (D-d)*n ≤ (2*L)*d := by
      have h₁ : (D-d)*(n-L) ≤ D*L := by linarith only [hdeg, hE]
      have h₂ : (D-d)*n*(n-L) ≤ D*L*n :=
        by linarith only [mul_le_mul_of_nonneg_right h₁ hn.le]
      have h₃ : D*L*n ≤ 2*L*d*(n-L) := by
        nlinarith only [mul_nonneg hL.le (show 0 ≤ D*(n-4*L) by positivity),
          mul_nonneg hL.le hE, congrArg (fun z : ℝ => 2*L*z) hdeg]
      exact le_of_mul_le_mul_right (by linarith only [h₂,h₃] :
        ((D-d)*n)*(n-L) ≤ (2*L*d)*(n-L)) hN
    rw [sub_le_iff_le_add, div_le_iff₀ hd]
    field_simp [hn.ne']
    linarith only [hr']
  have hlogloss : Real.log D - Real.log d ≤ 2*L/n := by
    rw [← Real.log_div hdpos.ne' hd.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hdpos hd)).trans hr
  have hfrac : n*d/(D*(n-L)) ≤ 1 + 4*E/(n*D) := by
    rw [div_le_iff₀ (mul_pos hdpos hN)]
    apply le_of_mul_le_mul_right (a := n-L) _ hN
    have hsq : n^2 ≤ 2*(n-L)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ n-4*L by linarith) hn.le, sq_nonneg L]
    have h₁ := mul_le_mul_of_nonneg_right hsq hE
    field_simp [hn.ne', hdpos.ne']
    nlinarith only [congrArg (fun z : ℝ => n^2*D*z) hdeg,
      mul_nonneg (sq_nonneg D) (mul_nonneg hn.le (sq_nonneg L)),
      mul_le_mul_of_nonneg_left h₁ hdpos.le]
  have h₁ := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ s-1 by linarith)
  have h₂ : x * (n*d/(D*(n-L))) ≤ (s-1) * (n*d/(D*(n-L))) :=
    mul_le_mul_of_nonneg_right hx (by positivity)
  have h₃ : x*(n*d/(D*(n-L))) < s*(Real.log d/Real.log D) := by
    have hf : 0 ≤ 4*E/(n*D) := by positivity
    have ht := (div_le_div_iff_of_pos_right hlog).mpr hlogloss
    have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ s by linarith)
    linarith only [h₂,h₁,hf,hcost,ht',div_self hlog.ne']
  refine ⟨by linarith, hhi, ?_⟩
  rw [div_lt_div_iff₀ (mul_pos hN hdlog) (mul_pos hn hlog)]
  field_simp [hdpos.ne', hN.ne', hlog.ne'] at h₃
  linarith only [h₃]

#check SimpleGraph.card_edgeFinset_induce
#check SimpleGraph.sum_degrees_eq_twice_card_edges
#check SimpleGraph.card_neighborFinset_eq_degree
#check SimpleGraph.indepNum_le
#check SimpleGraph.exists_isNIndepSet_indepNum
```
