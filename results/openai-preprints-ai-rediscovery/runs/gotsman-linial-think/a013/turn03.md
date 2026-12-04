```lean
noncomputable section

private def cgGood {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ u ∈ p.support, (∀ i, u i ≤ 1) ∧ u.sum (fun _ e => e) ≤ d

private theorem cgGood_iff {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    cgGood d p ↔ IsMultilinear p ∧ p.totalDegree ≤ d := by
  classical
  change cgGood d p ↔ IsMultilinear p ∧
    (p.support.sup fun u => u.sum fun _ e => e) ≤ d
  rw [Finset.sup_le_iff]
  constructor
  · intro h
    exact ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩
  · rintro ⟨hm, hd⟩ u hu
    exact ⟨hm u hu, hd u hu⟩

private theorem cgAdd {n d : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : cgGood d p) (hq : cgGood d q) : cgGood d (p + q) := by
  classical
  intro u hu
  by_cases h : u ∈ p.support
  · exact hp u h
  · have hc : p.coeff u = 0 := by
      simpa only [MvPolynomial.mem_support_iff, not_not] using h
    apply hq u
    simpa [MvPolynomial.mem_support_iff, hc] using hu

private theorem cgScale {n d : ℕ} (c : ℝ) {p : MvPolynomial (Fin n) ℝ}
    (hp : cgGood d p) : cgGood d (MvPolynomial.C c * p) := by
  classical
  intro u hu
  apply hp u
  by_contra h
  have hc : p.coeff u = 0 := by
    simpa only [MvPolynomial.mem_support_iff, not_not] using h
  exact (MvPolynomial.mem_support_iff.mp hu) (by simp [MvPolynomial.coeff_C_mul, hc])

private def cgHead (a t : ℝ) : ℝ := if a = 0 then t else a

private theorem cgPriority {n d : ℕ} (p r : MvPolynomial (Fin n) ℝ)
    (hp : cgGood d p) (hr : cgGood d r) :
    ∃ q : MvPolynomial (Fin n) ℝ, cgGood d q ∧ ∀ x : Cube n,
      polynomialThreshold q x =
        cgHead (vcG (polynomialValue p x)) (polynomialThreshold r x) := by
  classical
  let cost (x : Cube n) := |polynomialValue r x| / |polynomialValue p x|
  let A := 1 + ∑ y : Cube n, cost y
  refine ⟨MvPolynomial.C A * p + r, cgAdd (cgScale A hp) hr, fun x => ?_⟩
  let v := polynomialValue p x
  let w := polynomialValue r x
  have e : polynomialValue (MvPolynomial.C A * p + r) x = A * v + w := by
    simp [v, w, polynomialValue]
  change thresholdSign (polynomialValue _ x) = cgHead (vcG v) (thresholdSign w)
  rw [e]
  by_cases hv : v = 0
  · simp [hv, vcG, cgHead]
  · have hsum : cost x ≤ ∑ y : Cube n, cost y :=
      Finset.single_le_sum (f := cost) (fun y _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ x)
    have hlt : |w| / |v| < A := by
      change cost x < 1 + ∑ y : Cube n, cost y
      linarith
    have hw := (div_lt_iff₀ (abs_pos.mpr hv)).mp hlt
    rcases lt_or_gt_of_ne hv with h | h
    · rw [abs_of_neg h] at hw
      have h' : A * v + w < 0 := by linarith only [hw, le_abs_self w]
      simp [vcG, hv, cgHead, thresholdSign, not_le.mpr h, not_le.mpr h']
    · rw [abs_of_pos h] at hw
      have h' : 0 ≤ A * v + w := by linarith only [hw, neg_abs_le w]
      simp [vcG, hv, cgHead, thresholdSign, h.le, h']

private def cgDiff (a b : ℝ) : ℝ := if a ≠ b then 1 else 0
private def cgHit (a b : ℝ) : ℝ := if a = 0 ∧ b = 0 then 0 else 1

private def cgEdge {n : ℕ} (f : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  cgDiff (f x) (f (flipAt i x))

private def cgScore {n : ℕ} (w : Fin n → Cube n → ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ i, ∑ x, w i x * cgEdge f i x

private theorem cgMax {n d : ℕ} (w : Fin n → Cube n → ℝ) :
    ∃ q : MvPolynomial (Fin n) ℝ, cgGood d q ∧
      ∀ r : MvPolynomial (Fin n) ℝ, cgGood d r →
        cgScore w (polynomialThreshold r) ≤ cgScore w (polynomialThreshold q) := by
  classical
  let B (f : Cube n → Bool) (x : Cube n) : ℝ := if f x then 1 else -1
  let S := Finset.univ.filter fun f : Cube n → Bool =>
    ∃ r : MvPolynomial (Fin n) ℝ, cgGood d r ∧ polynomialThreshold r = B f
  have rep (r : MvPolynomial (Fin n) ℝ) (hr : cgGood d r) :
      ∃ f ∈ S, polynomialThreshold r = B f := by
    let f (x : Cube n) := decide (0 ≤ polynomialValue r x)
    have e : polynomialThreshold r = B f := by
      funext x
      simp [polynomialThreshold, thresholdSign, B, f]
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, e⟩, e⟩
  obtain ⟨f₀, hf₀, _⟩ := rep 0 (by intro u hu; simp at hu)
  obtain ⟨f, hf, hmax⟩ := S.exists_max_image (fun f => cgScore w (B f)) ⟨f₀, hf₀⟩
  obtain ⟨q, hq, eq⟩ := (Finset.mem_filter.mp hf).2
  refine ⟨q, hq, fun r hr => ?_⟩
  obtain ⟨g, hg, eg⟩ := rep r hr
  rw [eq, eg]
  exact hmax g hg

private theorem cgNeg (a : ℝ) : vcG (-a) = -vcG a := by
  rcases lt_trichotomy a 0 with h | h | h
  · have h' : 0 < -a := neg_pos.mpr h
    simp [vcG, thresholdSign, h.ne, h'.ne', h'.le, not_le.mpr h]
  · subst a
    norm_num [vcG]
  · have h' : -a < 0 := neg_neg_of_pos h
    simp [vcG, thresholdSign, h.ne', h'.ne, h.le, not_le.mpr h']

private theorem cgThree (a : ℝ) : vcG a = -1 ∨ vcG a = 0 ∨ vcG a = 1 := by
  unfold vcG thresholdSign
  split_ifs <;> simp

private theorem cgTwo {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialThreshold q x = -1 ∨ polynomialThreshold q x = 1 := by
  by_cases h : 0 ≤ polynomialValue q x <;> simp [polynomialThreshold, thresholdSign, h]

private theorem cgAccount (a b s t : ℝ)
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hs : s = -1 ∨ s = 1) (ht : t = -1 ∨ t = 1) :
    cgDiff (cgHead a s) (cgHead b t) + cgDiff (cgHead (-a) s) (cgHead (-b) t) +
        2 * cgHit a b * cgDiff s t = |a-b| + 2 * cgDiff s t := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    norm_num [cgDiff, cgHead, cgHit]

private theorem cgStationary {n d : ℕ} (w : Fin n → Cube n → ℝ)
    (p q : MvPolynomial (Fin n) ℝ) (hp : cgGood d p) (hq : cgGood d q)
    (hmax : ∀ r : MvPolynomial (Fin n) ℝ, cgGood d r →
      cgScore w (polynomialThreshold r) ≤ cgScore w (polynomialThreshold q)) :
    (∑ i : Fin n, ∑ x : Cube n, w i x *
      |vcG (polynomialValue p x) - vcG (polynomialValue p (flipAt i x))|) ≤
    ∑ i : Fin n, ∑ x : Cube n, w i x *
      (2 * cgHit (vcG (polynomialValue p x)) (vcG (polynomialValue p (flipAt i x)))) *
      cgEdge (polynomialThreshold q) i x := by
  classical
  let G (x : Cube n) := vcG (polynomialValue p x)
  let F := polynomialThreshold q
  obtain ⟨l, hl, el⟩ := cgPriority p q hp hq
  obtain ⟨r, hr, er⟩ := cgPriority (MvPolynomial.C (-1 : ℝ) * p) q (cgScale (-1) hp) hq
  have en (x : Cube n) :
      vcG (polynomialValue (MvPolynomial.C (-1 : ℝ) * p) x) = -G x := by
    simp [G, polynomialValue, cgNeg]
  have pair (i : Fin n) (x : Cube n) :
      cgEdge (polynomialThreshold l) i x + cgEdge (polynomialThreshold r) i x +
          2 * cgHit (G x) (G (flipAt i x)) * cgEdge F i x =
        |G x - G (flipAt i x)| + 2 * cgEdge F i x := by
    simp only [cgEdge, el, er, en]
    exact cgAccount _ _ _ _ (cgThree _) (cgThree _) (cgTwo q x) (cgTwo q _)
  have weighted (i : Fin n) (x : Cube n) :
      w i x * cgEdge (polynomialThreshold l) i x +
        w i x * cgEdge (polynomialThreshold r) i x +
        w i x * (2 * cgHit (G x) (G (flipAt i x))) * cgEdge F i x =
      w i x * |G x - G (flipAt i x)| + 2 * (w i x * cgEdge F i x) := by
    linear_combination (w i x) * (pair i x)
  have H := congrArg (fun h : Fin n → Cube n → ℝ => ∑ i, ∑ x, h i x)
    (funext fun i => funext fun x => weighted i x)
  dsimp only at H
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  change cgScore w (polynomialThreshold l) + cgScore w (polynomialThreshold r) + _ =
    _ + 2 * cgScore w F at H
  linarith only [H, hmax l hl, hmax r hr]

private theorem cgCount {n : ℕ} (f : Cube n → ℝ) :
    (∑ i : Fin n, ∑ x : Cube n, cgEdge f i x) = (2 : ℝ)^n * averageSensitivity f := by
  classical
  have hi (i : Fin n) : (∑ x : Cube n, cgEdge f i x) =
      ((sensitiveVertices f i).card : ℝ) := by
    calc
      _ = ∑ _x ∈ sensitiveVertices f i, (1 : ℝ) := by
        simp only [sensitiveVertices, Finset.sum_filter, cgEdge, cgDiff]
      _ = _ := by simp
  simp only [hi, averageSensitivity, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

/-- The expected disagreement at an edge if stages are given random distinct
priorities and independent fair signs. An edge missed by every stage costs zero. -/
def cascadeEdgeRatio {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  (∑ j, |a j - b j|) / (2 * ∑ j, if a j = 0 ∧ b j = 0 then (0 : ℝ) else 1)

/-- A single degree-`d` threshold attains at least the sum of the edge ratios.
The proof maximizes a weighted cut, so neither independence across edges nor
a uniform bound on the number of stages hitting an edge is needed. -/
theorem cascadeEdgeRatioRealization {ι : Type*} [Fintype ι] {n d : ℕ}
    (p : ι → MvPolynomial (Fin n) ℝ)
    (hm : ∀ j, IsMultilinear (p j)) (hd : ∀ j, (p j).totalDegree ≤ d) :
    ∃ q : MvPolynomial (Fin n) ℝ, IsMultilinear q ∧ q.totalDegree ≤ d ∧
      (∑ i : Fin n, ∑ x : Cube n, cascadeEdgeRatio
        (fun j => vcG (polynomialValue (p j) x))
        (fun j => vcG (polynomialValue (p j) (flipAt i x)))) ≤
        (2 : ℝ)^n * averageSensitivity (polynomialThreshold q) := by
  classical
  let G (j : ι) (x : Cube n) := vcG (polynomialValue (p j) x)
  let A (j : ι) (i : Fin n) (x : Cube n) := cgHit (G j x) (G j (flipAt i x))
  let B (j : ι) (i : Fin n) (x : Cube n) := |G j x - G j (flipAt i x)|
  let U (i : Fin n) (x : Cube n) := ∑ j, A j i x
  let w (i : Fin n) (x : Cube n) := (2 * U i x)⁻¹
  obtain ⟨q, hq, hmax⟩ := cgMax (d := d) w
  obtain ⟨hqm, hqd⟩ := (cgGood_iff _).mp hq
  refine ⟨q, hqm, hqd, ?_⟩
  let D (i : Fin n) (x : Cube n) := cgEdge (polynomialThreshold q) i x
  have hD (i : Fin n) (x : Cube n) : 0 ≤ D i x := by
    dsimp only [D, cgEdge, cgDiff]
    split <;> norm_num
  have perm (H : ι → Fin n → Cube n → ℝ) :
      (∑ i, ∑ x, ∑ j, H j i x) = ∑ j, ∑ i, ∑ x, H j i x := by
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  calc
    _ = ∑ i : Fin n, ∑ x : Cube n, ∑ j, w i x * B j i x := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      change (∑ j, B j i x) / (2 * U i x) = (2 * U i x)⁻¹ * ∑ j, B j i x
      rw [div_eq_mul_inv, mul_comm]
    _ = ∑ j, ∑ i : Fin n, ∑ x : Cube n, w i x * B j i x := perm _
    _ ≤ ∑ j, ∑ i : Fin n, ∑ x : Cube n, w i x * (2 * A j i x) * D i x :=
      Finset.sum_le_sum fun j _ =>
        cgStationary w (p j) q ((cgGood_iff _).mpr ⟨hm j, hd j⟩) hq hmax
    _ = ∑ i : Fin n, ∑ x : Cube n, ∑ j, w i x * (2 * A j i x) * D i x :=
      (perm _).symm
    _ ≤ ∑ i : Fin n, ∑ x : Cube n, D i x := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      change ((2 * U i x)⁻¹ * (2 * U i x)) * D i x ≤ D i x
      by_cases h : 2 * U i x = 0
      · simpa [h] using hD i x
      · simp [h]
    _ = _ := cgCount _

end
```
