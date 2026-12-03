```lean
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
      _ = _ := by field_simp <;> ring
  have hs' : q*s ≤ m/(32*D) := by
    have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hs) hq.le
    have h₂ := mul_le_mul_of_nonneg_right hqs hm.le
    rw [le_div_iff₀ (by positivity)]
    linarith only [h₁, h₂]
  have hE := mul_le_mul_of_nonneg_right (add_le_add he hz')
    (sq_nonneg (1/(4*D)))
  have hG := mul_le_mul_of_nonneg_right hg (show 0 ≤ 1/(4*D) by positivity)
  have hid : (m/2)*(1/(4*D)) -
      (m/(32*D) + (m*D/2+m*D/2)*(1/(4*D))^2) = m/(32*D) := by
    field_simp <;> ring
  linarith only [hs', hE, hG, hid, (show 0 < m/(32*D) by positivity)]

-- Local first- and second-moment bookkeeping. Blocker thinning contributes
-- one q per endpoint, but only one q to a joint test. A pivot imposed at
-- both ends of a shared blocker kills an edge outright. This statement
-- allows the individual tests and their pivot probabilities to vary.
theorem thinning_local_pair_budget {L : Type*} [DecidableEq L]
    (I U V : Finset L) (q : ℝ) (p r j : L → ℝ)
    (hUI : U ⊆ I) (hVI : V ⊆ I) (hq : 0 < q)
    (hj : ∀ i ∈ I, 0 ≤ j i)
    (hshared : ∀ i ∈ U ∩ V, j i * q ≤ p i * r i)
    (hother : ∀ i ∈ I, i ∉ U ∩ V → j i ≤ p i * r i) :
    (∏ i ∈ I, j i) ≤ ((∏ i ∈ I, p i) * ∏ i ∈ I, r i) / q^(U ∩ V).card := by
  classical
  have hsub : U ∩ V ⊆ I := fun i hi => hUI (Finset.mem_inter.mp hi).1
  let c := fun i : L => if i ∈ U ∩ V then q else 1
  have hprod : ∏ i ∈ I, c i = q^(U ∩ V).card := by
    rw [← Finset.prod_sdiff hsub]
    have h₁ : ∏ i ∈ I \ (U ∩ V), c i = 1 := Finset.prod_eq_one
      (fun i hi => if_neg (Finset.mem_sdiff.mp hi).2)
    have h₂ : (∏ i ∈ U ∩ V, c i) = ∏ _i ∈ U ∩ V, q := by
      exact Finset.prod_congr rfl (fun i hi => if_pos hi)
    simp [h₁, h₂]
  rw [le_div_iff₀ (pow_pos hq _), ← hprod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i hi
    exact mul_nonneg (hj i hi) (by dsimp [c]; split <;> positivity)
  · intro i hi
    by_cases h : i ∈ U ∩ V
    · simpa [c,h] using hshared i h
    · simpa [c,h] using hother i hi h

-- A surviving shared-blocker edge with overlap t is charged q^(-t).
-- This weighted criterion avoids pessimistically charging q^(-k) to
-- *every* such edge. It is also an obstruction test: if R is maximum,
-- the unclashed overlapping edges must exceed this explicit budget.
theorem thinning_overlap_charge_obstruction {E : Type*} (Z : Finset E)
    (t : E → ℕ) {q p m D s g e : ℝ}
    (hm : 0 < m) (hD : 0 < D) (hg : m/2 ≤ g)
    (hp : p = 1/(4*D)) (hs : q*s ≤ m/(32*D)) (he : e ≤ m*D/2)
    (hexchange : g*p ≤ q*s + (e + ∑ a ∈ Z, 1/q^(t a))*p^2) :
    m*D ≤ ∑ a ∈ Z, 1/q^(t a) := by
  subst p
  let z := ∑ a ∈ Z, 1/q^(t a)
  change m*D ≤ z
  change g*(1/(4*D)) ≤ q*s + (e+z)*(1/(4*D))^2 at hexchange
  have hbudget : (m/2)*(1/(4*D)) ≤ m/(32*D) + (m*D/2+z)*(1/(4*D))^2 :=
    (mul_le_mul_of_nonneg_right hg (by positivity)).trans (hexchange.trans
      (add_le_add hs (mul_le_mul_of_nonneg_right (add_le_add_right he z) (sq_nonneg _))))
  have hid : (m/(32*D) + (m*D/2+z)*(1/(4*D))^2) - (m/2)*(1/(4*D)) =
      (z-m*D)/(16*D^2) := by field_simp <;> ring
  have h := (div_nonneg_iff_of_pos (show 0 < 16*D^2 by positivity)).mp
    (show 0 ≤ (z-m*D)/(16*D^2) by linarith only [hbudget, hid])
  linarith
```
