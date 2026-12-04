```lean
noncomputable section

def flagInfluence {n : ℕ} (p : Cube n → ℝ) (i : Fin n) : ℝ :=
  ((sensitiveVertices (fun x => thresholdSign (p x)) i).card : ℝ) / 2^n

private def rfIP {n : ℕ} (f g : Cube n → ℝ) : ℝ :=
  (∑ x, f x * g x) / 2^n

private theorem rfSign (z : ℝ) : thresholdSign z = 1 ∨ thresholdSign z = -1 := by
  unfold thresholdSign
  split <;> simp

private theorem rfSignPos (z : ℝ) (hz : z ≠ 0) : 0 < thresholdSign z * z := by
  rcases lt_or_gt_of_ne hz with h | h
  · simp [thresholdSign, not_le.mpr h, h]
  · simp [thresholdSign, h.le, h]

-- This is a signed identity, not just a bound on the number of edges
-- where at least one threshold changes.
set_option maxHeartbeats 1200000 in
private theorem rfEdge (a b c d t : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (ht : t = 1 ∨ t = -1) (h : 0 ≤ t * (a*d - b*c)) :
    (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) -
        (if thresholdSign c ≠ thresholdSign d then 1 else 0) =
      t * (thresholdSign a * thresholdSign c - thresholdSign b * thresholdSign d) / 2 := by
  have had := mul_pos (rfSignPos a ha) (rfSignPos d hd)
  have hbc := mul_pos (rfSignPos b hb) (rfSignPos c hc)
  rcases ht with rfl | rfl <;>
    rcases rfSign a with ea | ea <;> rcases rfSign b with eb | eb <;>
    rcases rfSign c with ec | ec <;> rcases rfSign d with ed | ed <;>
    norm_num [ea, eb, ec, ed] at had hbc h ⊢ <;> nlinarith only [had, hbc, h]

private theorem rfBack {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem rfFlipCoord {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

private theorem rfFlipSum {n : ℕ} (i : Fin n) (v : Cube n → ℝ) :
    (∑ x, v (flipAt i x)) = ∑ x, v x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, rfBack i, rfBack i⟩
  exact e.sum_comp v

private theorem rfOnes (n : ℕ) : (∑ _x : Cube n, (1 : ℝ)) = 2^n := by
  simp [Cube]

private theorem rfOrtho {n : ℕ} (i j : Fin n) :
    rfIP (fun x => cubeCoord x i) (fun x => cubeCoord x j) =
      if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    have hs (x : Cube n) : cubeCoord x i * cubeCoord x i = 1 := by
      cases h : x i <;> norm_num [cubeCoord, h]
    simp only [rfIP, hs, rfOnes]
    exact div_self (by positivity)
  · rw [if_neg h]
    have he := rfFlipSum i (fun x : Cube n => cubeCoord x i * cubeCoord x j)
    have hj (x : Cube n) : cubeCoord (flipAt i x) j = cubeCoord x j := by
      simp [cubeCoord, flipAt, Ne.symm h]
    simp only [rfFlipCoord, hj, neg_mul, Finset.sum_neg_distrib] at he
    unfold rfIP
    rw [show (∑ x : Cube n, cubeCoord x i * cubeCoord x j) = 0 by linarith only [he],
      zero_div]

private theorem rfSymm {n : ℕ} (f g : Cube n → ℝ) : rfIP f g = rfIP g f := by
  simp [rfIP, mul_comm]

private theorem rfFamily {n : ℕ} {ι : Type*} [Fintype ι]
    (f : Cube n → ℝ) (u : ι → Cube n → ℝ) (b : ι → ℝ) :
    rfIP f (fun x => ∑ j, b j * u j x) = ∑ j, b j * rfIP f (u j) := by
  have hx (x : Cube n) : f x * (∑ j, b j * u j x) = ∑ j, b j * (f x * u j x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold rfIP
  simp_rw [hx]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  ring

private theorem rfBessel {n : ℕ} (f : Cube n → ℝ) :
    (∑ j : Fin n, (rfIP f (fun x => cubeCoord x j))^2) ≤ rfIP f f := by
  classical
  let u (j : Fin n) (x : Cube n) := cubeCoord x j
  let a (j : Fin n) := rfIP f (u j)
  let v (x : Cube n) := ∑ j, a j * u j x
  have hu (j k : Fin n) : rfIP (u j) (u k) = if j = k then 1 else 0 := rfOrtho j k
  have hv (j : Fin n) : rfIP v (u j) = a j := by
    rw [rfSymm v (u j)]
    change rfIP (u j) (fun x => ∑ k, a k * u k x) = a j
    rw [rfFamily]
    simp [hu, mul_ite]
  have hfv : rfIP f v = ∑ j, (a j)^2 := by
    change rfIP f (fun x => ∑ j, a j * u j x) = _
    rw [rfFamily]
    simp only [a, pow_two]
  have hvv : rfIP v v = ∑ j, (a j)^2 := by
    change rfIP v (fun x => ∑ j, a j * u j x) = _
    rw [rfFamily]
    simp only [hv, pow_two]
  have hpos : 0 ≤ rfIP f f - 2 * rfIP f v + rfIP v v := by
    unfold rfIP
    rw [← mul_div_assoc, ← sub_div, ← add_div]
    apply div_nonneg _ (by positivity)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro x _
    nlinarith only [sq_nonneg (f x - v x)]
  rw [hfv, hvv] at hpos
  change (∑ j, (a j)^2) ≤ rfIP f f
  linarith only [hpos]

private def rfSide {n : ℕ} (p : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  if thresholdSign (p x) ≠ thresholdSign (p (flipAt i x)) then 1 else 0

private theorem rfSideSum {n : ℕ} (p : Cube n → ℝ) (i : Fin n) :
    (∑ x, rfSide p i x) = ((sensitiveVertices (fun x => thresholdSign (p x)) i).card : ℝ) := by
  classical
  unfold rfSide
  rw [← Finset.sum_filter]
  simp [sensitiveVertices]

-- A degree-lowering comparison: q need not approximate p, or even
-- agree in sign with p on most vertices. The condition is on their
-- oriented two-by-two minors. A flag of d such steps to a constant
-- gives the desired d * sqrt n bound by the triangle and Cauchy inequalities.
theorem rayleighInfluenceStep {n : ℕ} (p q : Cube n → ℝ)
    (hp : ∀ x, p x ≠ 0) (hq : ∀ x, q x ≠ 0)
    (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hm : ∀ i x, 0 ≤ (s i * cubeCoord x i) *
      (p x * q (flipAt i x) - p (flipAt i x) * q x)) :
    (∑ i, (flagInfluence p i - flagInfluence q i)^2) ≤ 1 := by
  classical
  let z (x : Cube n) := thresholdSign (p x) * thresholdSign (q x)
  have step (i : Fin n) :
      flagInfluence p i - flagInfluence q i = s i * rfIP z (fun x => cubeCoord x i) := by
    have swap : (∑ x : Cube n, z (flipAt i x) * cubeCoord x i) =
        -(∑ x : Cube n, z x * cubeCoord x i) := by
      have he := rfFlipSum i (fun x : Cube n => z (flipAt i x) * cubeCoord x i)
      simp only [rfBack, rfFlipCoord, mul_neg, Finset.sum_neg_distrib] at he
      exact he.symm
    have term (x : Cube n) : rfSide p i x - rfSide q i x = (s i / 2) *
        (z x * cubeCoord x i - z (flipAt i x) * cubeCoord x i) := by
      have ht : s i * cubeCoord x i = 1 ∨ s i * cubeCoord x i = -1 := by
        rcases hs i with h | h <;> cases hx : x i <;> norm_num [cubeCoord, h, hx]
      calc
        _ = (s i * cubeCoord x i) * (z x - z (flipAt i x)) / 2 :=
          rfEdge _ _ _ _ _ (hp _) (hp _) (hq _) (hq _) ht (hm i x)
        _ = _ := by ring
    have he : (∑ x : Cube n, (rfSide p i x - rfSide q i x)) =
        ∑ x : Cube n, (s i / 2) * (z x * cubeCoord x i - z (flipAt i x) * cubeCoord x i) :=
      Finset.sum_congr rfl fun x _ => term x
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, rfSideSum, swap] at he
    unfold flagInfluence rfIP
    rw [← sub_div, he]
    ring
  have hz (x : Cube n) : z x * z x = 1 := by
    rcases rfSign (p x) with h | h <;> rcases rfSign (q x) with k | k <;> norm_num [z, h, k]
  calc
    _ = ∑ i : Fin n, (rfIP z (fun x => cubeCoord x i))^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [step]
      rcases hs i with h | h <;> simp [h]
    _ ≤ rfIP z z := rfBessel z
    _ = 1 := by
      simp only [rfIP, hz, rfOnes]
      exact div_self (by positivity)

end
```
