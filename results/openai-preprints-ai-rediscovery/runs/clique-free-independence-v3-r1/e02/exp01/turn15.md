```lean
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
      have h₂ := mul_le_mul_of_nonneg_right h₁ hn.le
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
  have hsq : n^2 ≤ 2*(n-L)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-4*L by linarith) hn.le, sq_nonneg L]
  have hbound : n^2*d ≤ (n-L)*(n*D+4*E) := by
    apply le_of_mul_le_mul_right (a := n-L) _ hN
    have h₁ := mul_le_mul_of_nonneg_right hsq hE
    have h₂ : n^2*d*(n-L) = n^2*(n*D-2*D*L+2*E) := by rw [mul_assoc, hdeg]
    nlinarith only [h₁,h₂,mul_nonneg (mul_nonneg hn.le hdpos.le) (sq_nonneg L)]
  have hfrac : n*d/(D*(n-L)) ≤ 1 + 4*E/(n*D) := by
    calc
      _ = n^2*d/(n*D*(n-L)) := by field_simp <;> ring
      _ ≤ ((n-L)*(n*D+4*E))/(n*D*(n-L)) :=
        div_le_div_of_nonneg_right hbound (by positivity)
      _ = _ := by field_simp <;> ring
  have htlog : 1 - Real.log d/Real.log D ≤ 2*L/(n*Real.log D) := by
    calc
      _ = (Real.log D - Real.log d)/Real.log D := by rw [sub_div, div_self hlog.ne']
      _ ≤ (2*L/n)/Real.log D := div_le_div_of_nonneg_right hlogloss hlog.le
      _ = _ := by rw [div_div]
  have hcost' : s*(4*E/(n*D)) + s*(2*L/(n*Real.log D)) < 1 := by
    convert hcost using 1 <;> ring
  have h₁ := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ s-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hx (show 0 ≤ n*d/(D*(n-L)) by positivity)
  have h₃ : x*(n*d/(D*(n-L))) < s*(Real.log d/Real.log D) := by
    have ht := mul_le_mul_of_nonneg_left htlog (show 0 ≤ s by linarith)
    linarith only [h₁,h₂,hcost',ht,(show 0 ≤ 4*E/(n*D) by positivity)]
  refine ⟨by linarith, hhi, ?_⟩
  rw [div_lt_div_iff₀ (mul_pos hN hdlog) (mul_pos hn hlog)]
  field_simp [hdpos.ne', hN.ne', hlog.ne'] at h₃
  linarith only [h₃]

-- When L=N[w] in a regular graph, E=D+D*h/2, where h is the
-- average, over u adjacent to w, of |N(u) ∩ N(w)|. A failed
-- deletion budget then forces a large *independent* common neighborhood.
theorem thinning_failed_deletion_codegree {n D s L E h : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hs : 0 < s) (hsparse : 16*s ≤ n)
    (hlocal : E = D + D*h/2)
    (hlogcost : 2*s*L/(n*Real.log D) ≤ 1/2)
    (hfail : 1 ≤ 4*s*E/(n*D) + 2*s*L/(n*Real.log D)) :
    n/(8*s) ≤ h := by
  have hhalf : 1/2 ≤ 4*s*E/(n*D) := by linarith
  have hc := (le_div_iff₀ (mul_pos hn hD)).mp hhalf
  rw [hlocal] at hc
  have hmult : D*(n/2) ≤ D*(4*s + 2*s*h) := by linarith only [hc]
  have hcancel := le_of_mul_le_mul_left hmult hD
  rw [div_le_iff₀ (show 0 < 8*s by positivity)]
  linarith only [hcancel,hsparse]
```
