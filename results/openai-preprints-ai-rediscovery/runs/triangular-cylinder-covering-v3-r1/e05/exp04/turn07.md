```lean
-- A coarse node can be tested at any common subcell offset. The three
-- projected costs each depend on only two of the three offset coordinates.
theorem threeAxis_offset_count (n : ℕ) (A B C : Fin n → Fin n → ℕ)
    (L : Fin n → Fin n → Fin n → ℕ)
    (h : ∀ i j k, L i j k ≤ A i j + B j k + C i k) :
    (∑ i, ∑ j, ∑ k, L i j k) ≤
      n * ((∑ i, ∑ j, A i j) + (∑ j, ∑ k, B j k) + (∑ i, ∑ k, C i k)) := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      Finset.sum_le_sum (s := Finset.univ) fun k _ => h i j k
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.mul_add] using H

-- In particular, blowing up each coordinate of a finite hypergraph n-fold
-- cannot improve its ordinary minimum pair-cover cost after division by n².
-- The converse inequality is the lift selecting all copies of a coarse pair.
theorem threeAxis_blowup_lower (n K : ℕ) (hn : 0 < n)
    (A B C : Fin n → Fin n → ℕ)
    (h : ∀ i j k, K ≤ A i j + B j k + C i k) :
    n^2*K ≤ (∑ i, ∑ j, A i j) + (∑ j, ∑ k, B j k) + (∑ i, ∑ k, C i k) := by
  have H := threeAxis_offset_count n A B C (fun _ _ _ => K) h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  by_contra! hbad
  have Hbad := Nat.mul_lt_mul_of_pos_left hbad hn
  nlinarith only [H, Hbad]

-- For an arbitrary convex coordinate body containing the radius-r cube,
-- a grid cover of the nodes in Q covers a contraction of Q after the
-- selected projected nodes are thickened to their nearest-node squares.
-- This is pointwise, with no exception at cell boundaries.
theorem threeAxis_round_in_body {Q : Set (Fin 3 → ℝ)} (hQ : Convex ℝ Q)
    {r t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hr : ∀ e : Fin 3 → ℝ, (∀ i, |e i| ≤ r) → e ∈ Q)
    {x y : Fin 3 → ℝ} (hx : x ∈ Q)
    (hy : ∀ i, |y i - (1-t)*x i| ≤ t*r) : y ∈ Q := by
  let e : Fin 3 → ℝ := fun i => (y i - (1-t)*x i)/t
  have he : e ∈ Q := hr e fun i => by
    dsimp [e]
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, mul_comm]
    exact hy i
  have hm := hQ hx he (sub_nonneg.mpr ht') ht.le (show 1-t+t=1 by ring)
  have heq : (1-t) • x + t • e = y := by
    funext i
    change (1-t)*x i + t*((y i-(1-t)*x i)/t) = y i
    field_simp
    <;> ring
  rwa [heq] at hm

-- Conversely every offset of a tested node is in the (1+t)-dilate.
-- Together these give relative factors (1-t)² and (1+t)² on area costs,
-- using the SAME integer pair-cover instance for both bounds.
theorem threeAxis_shift_in_dilate {Q : Set (Fin 3 → ℝ)} (hQ : Convex ℝ Q)
    {r t : ℝ} (ht : 0 < t)
    (hr : ∀ e : Fin 3 → ℝ, (∀ i, |e i| ≤ r) → e ∈ Q)
    {x d : Fin 3 → ℝ} (hx : x ∈ Q) (hd : ∀ i, |d i| ≤ t*r) :
    ∃ z ∈ Q, x + d = (1+t) • z := by
  let e : Fin 3 → ℝ := fun i => d i / t
  have he : e ∈ Q := hr e fun i => by
    dsimp [e]
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, mul_comm]
    exact hd i
  have hp : 0 < 1+t := by linarith
  refine ⟨_, hQ hx he (show 0 ≤ 1/(1+t) by positivity)
    (show 0 ≤ t/(1+t) by positivity) (show 1/(1+t)+t/(1+t)=1 by
      rw [← add_div, div_self hp.ne']), ?_⟩
  funext i
  change x i + d i = (1+t)*(1/(1+t)*x i + t/(1+t)*(d i/t))
  field_simp
  <;> ring
```
