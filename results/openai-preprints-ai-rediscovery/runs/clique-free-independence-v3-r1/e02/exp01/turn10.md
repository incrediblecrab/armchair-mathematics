```lean
-- If both endpoints impose a common-neighbor mask at the same blocker,
-- the edge cannot survive. Otherwise their pivot tests use disjoint
-- coordinates; only the thinning of their shared blockers is correlated.
theorem thinning_unclashed_pair {L : Type*} [DecidableEq L]
    (U V : Finset L) (q x y : ℝ) :
    (q ^ (U ∪ V).card * (x*y)) * q ^ (U ∩ V).card =
      (q ^ U.card * x) * (q ^ V.card * y) := by
  calc
    _ = q ^ ((U ∪ V).card + (U ∩ V).card) * (x*y) := by rw [pow_add]; ring
    _ = _ := by rw [Finset.card_union_add_card_inter, pow_add]; ring

-- Every vertex considered has at most K blockers. Impose a pivot test
-- only at blockers where the local degree is at least D*q^K/(2*K).
-- The estimate is uniform, so a private coin can lower it further to p.
theorem thinning_pivot_floor (K b h : ℕ) {q : ℝ} (hb : b ≤ K) (hh : h ≤ K)
    (hq : 0 < q) (hq' : q ≤ 1) (hK : 1 ≤ (2*K : ℝ))
    (hscale : q*(2*K : ℝ) ≤ 1) :
    q ^ (K*(K+2)) ≤ q ^ b * (q ^ K / (2*K : ℝ)) ^ h := by
  have hc : 0 < (2*K : ℝ) := by linarith
  have hr : q ^ (K+1) ≤ q ^ K / (2*K : ℝ) := by
    rw [le_div_iff₀ hc, pow_succ]
    have := mul_le_mul_of_nonneg_left hscale (pow_nonneg hq.le K)
    linarith only [this]
  have hr' : q ^ K / (2*K : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hc, one_mul]
    exact (pow_le_one₀ hq.le hq' : q ^ K ≤ 1).trans hK
  calc
    _ = q ^ K * (q ^ (K+1)) ^ K := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ q ^ b * (q ^ K / (2*K : ℝ)) ^ K := by
      exact mul_le_mul (pow_le_pow_of_le_one hq.le hq' hb)
        (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hr' hh) (by positivity)

-- m counts all outside vertices, g counts those with at most K blockers.
-- e counts disjoint-blocker edges and z counts unclashed overlapping edges.
-- Assign each such overlapping edge to a light endpoint-blocker incidence:
-- there are at most m*K incidences, each of local degree < D*q^K/(2*K).
theorem thinning_light_edge_budget {m D g s K q e z : ℝ} (k : ℕ)
    (hm : 0 < m) (hD : 0 < D) (hq : 0 < q) (hK : 0 < K)
    (hg : m/2 ≤ g) (hs : s ≤ K*m/(2*D)) (hqs : q*K ≤ 1/16)
    (he : e ≤ m*D/2) (hz : z ≤ m*(K*(D*q^k/(2*K)))) :
    q*s + (e + z/q^k)*(1/(4*D))^2 < g*(1/(4*D)) := by
  have hpk : 0 < q^k := pow_pos hq k
  have hz' : z / q^k ≤ m*D/2 := by
    rw [div_le_iff₀ hpk]
    calc
      z ≤ _ := hz
      _ = _ := by field_simp; ring
  have hs' : q*s ≤ m/(32*D) := by
    have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hs) hq.le
    have h₂ := mul_le_mul_of_nonneg_right hqs hm.le
    rw [le_div_iff₀ (by positivity)]
    linarith only [h₁, h₂]
  have hE := mul_le_mul_of_nonneg_right (add_le_add he hz')
    (sq_nonneg (1/(4*D)))
  have hG := mul_le_mul_of_nonneg_right hg (show 0 ≤ 1/(4*D) by positivity)
  have hstrict : m/(32*D) + (m*D/2+m*D/2)*(1/(4*D))^2 <
      (m/2)*(1/(4*D)) := by
    field_simp
    positivity
  exact ((add_le_add hs' hE).trans_lt hstrict).trans_le hG
```
