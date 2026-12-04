```lean
section
noncomputable section

private def bkGood {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ u ∈ p.support, (∀ i, u i ≤ 1) ∧ u.sum (fun _ e => e) ≤ d

private theorem bkGood_iff {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    bkGood d p ↔ IsMultilinear p ∧ p.totalDegree ≤ d := by
  classical
  change bkGood d p ↔ IsMultilinear p ∧
    (p.support.sup fun u => u.sum fun _ e => e) ≤ d
  rw [Finset.sup_le_iff]
  constructor
  · intro h
    exact ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩
  · rintro ⟨hm, hd⟩ u hu
    exact ⟨hm u hu, hd u hu⟩

private theorem bkZero {n d : ℕ} : bkGood d (0 : MvPolynomial (Fin n) ℝ) := by
  intro u hu
  simp at hu

private theorem bkAdd {n d : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : bkGood d p) (hq : bkGood d q) : bkGood d (p + q) := by
  classical
  intro u hu
  by_cases h : u ∈ p.support
  · exact hp u h
  · have hc : p.coeff u = 0 := by
      simpa only [MvPolynomial.mem_support_iff, not_not] using h
    apply hq u
    simpa [MvPolynomial.mem_support_iff, hc] using hu

private theorem bkScale {n d : ℕ} (c : ℝ) {p : MvPolynomial (Fin n) ℝ}
    (hp : bkGood d p) : bkGood d (MvPolynomial.C c * p) := by
  classical
  intro u hu
  apply hp u
  by_contra h
  have hc : p.coeff u = 0 := by
    simpa only [MvPolynomial.mem_support_iff, not_not] using h
  exact (MvPolynomial.mem_support_iff.mp hu) (by simp [MvPolynomial.coeff_C_mul, hc])

private def bkMask {n : ℕ} (s : Finset (Fin n)) : Fin n →₀ ℕ := by
  classical
  exact Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0)
    (fun i hi => by by_contra h; exact hi (if_neg h))

private theorem bkMask_at {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    bkMask s i = if i ∈ s then 1 else 0 := by
  classical
  rfl

private theorem bkMask_support {n : ℕ} (s : Finset (Fin n)) :
    (bkMask s).support = s := by
  classical
  ext i
  by_cases h : i ∈ s <;> simp [Finsupp.mem_support_iff, bkMask_at, h]

private theorem bkMask_sum {n : ℕ} (s : Finset (Fin n)) :
    (bkMask s).sum (fun _ e => e) = s.card := by
  classical
  calc
    _ = ∑ _i ∈ s, (1 : ℕ) := by
      rw [Finsupp.sum, bkMask_support]
      exact Finset.sum_congr rfl fun i hi => by simp [bkMask_at, hi]
    _ = _ := by simp

private theorem bkMask_good {n d : ℕ} (s : Finset (Fin n)) (c : ℝ)
    (hs : s.card ≤ d) :
    bkGood d (MvPolynomial.monomial (bkMask s) c) := by
  classical
  intro u hu
  by_cases h : u = bkMask s
  · subst u
    refine ⟨fun i => ?_, (bkMask_sum s).le.trans hs⟩
    by_cases hi : i ∈ s <;> simp [bkMask_at, hi]
  · exact False.elim ((MvPolynomial.mem_support_iff.mp hu)
      (by simp [MvPolynomial.coeff_monomial, Ne.symm h]))

private theorem bkMask_eval {n : ℕ} (s : Finset (Fin n)) (c : ℝ) (v : Fin n → ℝ) :
    MvPolynomial.eval v (MvPolynomial.monomial (bkMask s) c) =
      c * ∏ i ∈ s, v i := by
  classical
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, bkMask_support]
  apply congrArg (c * ·)
  exact Finset.prod_congr rfl fun i hi => by simp [bkMask_at, hi]

private theorem bkBuckets {m n : ℕ} (b : Fin m → Fin n) (s : Finset (Fin m)) :
    ∃ t : Finset (Fin n), t.card ≤ s.card ∧ ∀ x : Cube n,
      (∏ i ∈ s, cubeCoord x (b i)) = ∏ j ∈ t, cubeCoord x j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht, he⟩ := ih
    by_cases hb : b i ∈ t
    · refine ⟨t.erase (b i), ?_, ?_⟩
      · have h := (Finset.card_le_card (Finset.erase_subset (b i) t)).trans ht
        simpa [hi] using h.trans (Nat.le_succ s.card)
      · intro x
        rw [Finset.prod_insert hi, he x]
        have hs : cubeCoord x (b i) * cubeCoord x (b i) = 1 := by
          cases h : x (b i) <;> simp [cubeCoord, h]
        calc
          _ = cubeCoord x (b i) *
              (cubeCoord x (b i) * ∏ j ∈ t.erase (b i), cubeCoord x j) := by
                rw [Finset.mul_prod_erase t (fun j => cubeCoord x j) hb]
          _ = _ := by rw [← mul_assoc, hs, one_mul]
    · refine ⟨insert (b i) t, ?_, ?_⟩
      · simpa [hb, hi] using Nat.succ_le_succ ht
      · intro x
        rw [Finset.prod_insert hi, Finset.prod_insert hb, he x]

private theorem bkCollect {ι : Type*} {n d : ℕ} (s : Finset ι)
    (V : ι → Cube n → ℝ)
    (h : ∀ i ∈ s, ∃ p : MvPolynomial (Fin n) ℝ,
      bkGood d p ∧ ∀ x, polynomialValue p x = V i x) :
    ∃ p : MvPolynomial (Fin n) ℝ, bkGood d p ∧
      ∀ x, polynomialValue p x = ∑ i ∈ s, V i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, bkZero, by simp [polynomialValue]⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp, ep⟩ := h i (by simp)
    obtain ⟨q, hq, eq⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨p + q, bkAdd hp hq, fun x => ?_⟩
    rw [Finset.sum_insert hi, ← ep x, ← eq x]
    simp [polynomialValue]

set_option maxHeartbeats 2000000 in
private theorem bkPull {m n d : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (hp : bkGood d p) (b : Fin m → Fin n) (a : Fin m → ℝ) :
    ∃ q : MvPolynomial (Fin n) ℝ, bkGood (min d n) q ∧ ∀ x : Cube n,
      polynomialValue q x = MvPolynomial.eval (fun i => a i * cubeCoord x (b i)) p := by
  classical
  let V (u : Fin m →₀ ℕ) (x : Cube n) :=
    MvPolynomial.eval (fun i => a i * cubeCoord x (b i))
      (MvPolynomial.monomial u (p.coeff u))
  have term (u : Fin m →₀ ℕ) (hu : u ∈ p.support) :
      ∃ q : MvPolynomial (Fin n) ℝ, bkGood (min d n) q ∧
        ∀ x, polynomialValue q x = V u x := by
    have one (i : Fin m) (hi : i ∈ u.support) : u i = 1 := by
      have h₁ := Finsupp.mem_support_iff.mp hi
      have h₂ := (hp u hu).1 i
      omega
    have mass : u.sum (fun _ e => e) = u.support.card := by
      calc
        _ = ∑ _i ∈ u.support, (1 : ℕ) :=
          Finset.sum_congr rfl fun i hi => one i hi
        _ = _ := by simp
    obtain ⟨t, ht, et⟩ := bkBuckets b u.support
    have hd : t.card ≤ d := ht.trans (mass ▸ (hp u hu).2)
    have hn : t.card ≤ n := by simpa using Finset.card_le_univ t
    let c := p.coeff u * ∏ i ∈ u.support, a i
    refine ⟨MvPolynomial.monomial (bkMask t) c, bkMask_good t c (le_min hd hn), ?_⟩
    intro x
    have e : V u x = p.coeff u * ∏ i ∈ u.support, (a i * cubeCoord x (b i)) := by
      simp only [V, MvPolynomial.eval_monomial, Finsupp.prod]
      apply congrArg (p.coeff u * ·)
      exact Finset.prod_congr rfl fun i hi => by rw [one i hi, pow_one]
    change MvPolynomial.eval (cubeCoord x) _ = _
    rw [bkMask_eval, e, Finset.prod_mul_distrib, et x]
    dsimp only [c]
    ring
  obtain ⟨q, hq, eq⟩ := bkCollect p.support V term
  refine ⟨q, hq, fun x => ?_⟩
  have expand : (∑ u ∈ p.support, MvPolynomial.monomial u (p.coeff u)) = p := by
    first
    | exact p.as_sum.symm
    | exact p.as_sum
    | exact MvPolynomial.sum_monomial_eq p
    | ext u
      by_cases h : u ∈ p.support
      · simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, h]
      · have hz : p.coeff u = 0 := by
          simpa only [MvPolynomial.mem_support_iff, not_not] using h
        simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, h, hz]
  calc
    polynomialValue q x = _ := eq x
    _ = MvPolynomial.eval (fun i => a i * cubeCoord x (b i))
          (∑ u ∈ p.support, MvPolynomial.monomial u (p.coeff u)) := by
            simp only [V, map_sum]
    _ = _ := by rw [expand]

private theorem bkPriorityPair {n d : ℕ} (p r : MvPolynomial (Fin n) ℝ)
    (hp : bkGood d p) (hr : bkGood d r) :
    ∃ q : MvPolynomial (Fin n) ℝ, bkGood d q ∧ ∀ x : Cube n,
      polynomialThreshold q x =
        if polynomialValue p x = 0 then polynomialThreshold r x else polynomialThreshold p x := by
  classical
  let cost (x : Cube n) := |polynomialValue r x| / |polynomialValue p x|
  let A := 1 + ∑ y : Cube n, cost y
  refine ⟨MvPolynomial.C A * p + r, bkAdd (bkScale A hp) hr, fun x => ?_⟩
  let v := polynomialValue p x
  let w := polynomialValue r x
  have e : polynomialValue (MvPolynomial.C A * p + r) x = A * v + w := by
    simp [v, w, polynomialValue]
  change thresholdSign (polynomialValue _ x) =
    if v = 0 then thresholdSign w else thresholdSign v
  rw [e]
  by_cases hv : v = 0
  · simp [hv]
  · rw [if_neg hv]
    have hsum : cost x ≤ ∑ y : Cube n, cost y :=
      Finset.single_le_sum (f := cost) (fun y _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ x)
    have hlt : |w| / |v| < A := by
      change cost x < 1 + ∑ y : Cube n, cost y
      linarith
    have hw := (div_lt_iff₀ (abs_pos.mpr hv)).mp hlt
    rcases lt_or_gt_of_ne hv with h | h
    · rw [abs_of_neg h] at hw
      have h' : A * v + w < 0 := by linarith only [hw, le_abs_self w]
      simp [thresholdSign, not_le.mpr h, not_le.mpr h']
    · rw [abs_of_pos h] at hw
      have h' : 0 ≤ A * v + w := by linarith only [hw, neg_abs_le w]
      simp [thresholdSign, h.le, h']

/-- Signed bucket substitutions and first-active priority preserve the degree
bound, regardless of bucket collisions or the number of stages. -/
theorem signedBucketPriorityLift {ι : Type*} {m n d : ℕ}
    (p : ι → MvPolynomial (Fin m) ℝ) (b : ι → Fin m → Fin n)
    (a : ι → Fin m → ℝ) (c : ι → ℝ) (L : List ι)
    (hm : ∀ j, IsMultilinear (p j)) (hd : ∀ j, (p j).totalDegree ≤ d) :
    ∃ q : MvPolynomial (Fin n) ℝ, IsMultilinear q ∧ q.totalDegree ≤ min d n ∧
      ∀ x : Cube n, polynomialThreshold q x = L.foldr (fun j tail =>
        let v := c j * MvPolynomial.eval (fun i => a j i * cubeCoord x (b j i)) (p j)
        if v = 0 then tail else thresholdSign v) 1 := by
  classical
  induction L with
  | nil =>
    have h := (bkGood_iff (d := min d n) (0 : MvPolynomial (Fin n) ℝ)).mp bkZero
    exact ⟨0, h.1, h.2, by simp [polynomialThreshold, polynomialValue, thresholdSign]⟩
  | cons j L ih =>
    obtain ⟨r, hrm, hrd, er⟩ := ih
    obtain ⟨s, hs, es⟩ := bkPull (p j) ((bkGood_iff _).mpr ⟨hm j, hd j⟩) (b j) (a j)
    let u := MvPolynomial.C (c j) * s
    obtain ⟨q, hq, eq⟩ := bkPriorityPair u r (bkScale (c j) hs)
      ((bkGood_iff _).mpr ⟨hrm, hrd⟩)
    obtain ⟨hqm, hqd⟩ := (bkGood_iff _).mp hq
    refine ⟨q, hqm, hqd, fun x => ?_⟩
    have eu : polynomialValue u x =
        c j * MvPolynomial.eval (fun i => a j i * cubeCoord x (b j i)) (p j) := by
      rw [← es x]
      simp [u, polynomialValue]
    rw [eq x, er x]
    simp only [List.foldr_cons, polynomialThreshold, eu]

end
end
```
