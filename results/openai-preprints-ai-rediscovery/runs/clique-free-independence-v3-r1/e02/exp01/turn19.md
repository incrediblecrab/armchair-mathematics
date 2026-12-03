```lean
-- On g eligible vertices, equalize each marginal to p. Let M be the sum
-- of q^(-overlap) over ORDERED eligible edges. The three expected counts
-- in thinning_linear_descent are then q*s, p^2*M, and g*p.
theorem thinning_overlap_parameters {n D s g p q δ M : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hs : 0 < s) (hg : 0 < g)
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ)
    (hfloor : (1 + D^δ)*(2*q*s) ≤ g*p)
    (hcap : 2*g*p*δ ≤ q*n)
    (hoverlap : q*n*M < δ*g^2*D) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ 1 + D^δ ≤ a ∧ 1 ≤ b*D ∧
      n = 4*a*b*δ*s*D ∧ a*(q*s) + b*(p^2*M) < g*p := by
  let a := g*p/(2*q*s)
  let b := q*n/(2*g*p*δ*D)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨a,b,ha,hb,(le_div_iff₀ (by positivity : 0 < 2*q*s)).mpr hfloor,?_,?_,?_⟩
  · calc
      (1 : ℝ) ≤ q*n/(2*g*p*δ) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact hcap
      _ = b*D := by dsimp [b]; field_simp <;> ring
  · dsimp [a,b]
    field_simp <;> ring
  · have h₁ : a*(q*s) = g*p/2 := by dsimp [a]; field_simp <;> ring
    have h₂ : b*(p^2*M) < g*p/2 := by
      calc
        _ = (q*n*M*p)/(2*g*δ*D) := by dsimp [b]; field_simp <;> ring
        _ < _ := by
          rw [div_lt_iff₀ (by positivity)]
          linarith only [mul_lt_mul_of_pos_right hoverlap hp]
    linarith only [h₁,h₂]

-- A single shared blocker is exactly neutral at the threshold. Only
-- multiply-covered edges can compensate for the deficit on disjoint ones.
theorem thinning_overlap_tail_identity {J : Type*} (I : Finset J)
    (t : J → ℕ) {q : ℝ} (hq : 0 < q) :
    q*(∑ i ∈ I, 1/q^(t i)) =
      (I.card : ℝ) - (1-q)*((I.filter (fun i => t i = 0)).card : ℝ) +
        ∑ i ∈ I with 2 ≤ t i, (q/q^(t i)-1) := by
  classical
  have hz : (∑ i ∈ I, if t i = 0 then 1-q else 0) =
      ((I.filter (fun i => t i = 0)).card : ℝ)*(1-q) := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ i ∈ I, ((1 : ℝ) - (if t i = 0 then 1-q else 0) +
            (if 2 ≤ t i then q/q^(t i)-1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h₀ : t i = 0
      · simp [h₀]
      · by_cases h₁ : t i = 1
        · simp [h₁, hq.ne', div_eq_mul_inv]
        · have h₂ : 2 ≤ t i := by omega
          rw [if_neg h₀, if_pos h₂]
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hz, Finset.sum_filter]
      simp [mul_comm]

theorem thinning_nondescent_tail_budget {J : Type*} (I : Finset J)
    (t : J → ℕ) {q n g D δ : ℝ} (hq : 0 < q) (hn : 0 < n)
    (hedges : (I.card : ℝ) ≤ g*D)
    (hfail : δ*g^2*D ≤ q*n*(∑ i ∈ I, 1/q^(t i))) :
    (1-q)*((I.filter (fun i => t i = 0)).card : ℝ) ≤
      (g*D - δ*g^2*D/n) + ∑ i ∈ I with 2 ≤ t i, (q/q^(t i)-1) := by
  have h : δ*g^2*D/n ≤ q*(∑ i ∈ I, 1/q^(t i)) := by
    rw [div_le_iff₀ hn]
    linarith only [hfail]
  linarith only [hedges, h, thinning_overlap_tail_identity I t hq]
```
