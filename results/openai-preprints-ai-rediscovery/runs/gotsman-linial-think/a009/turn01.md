```lean
def signedBucketVertex {n k : ℕ} (b : Fin n → Fin k) (s : Cube n)
    (x : Cube k) : Cube n :=
  fun i => if s i then x (b i) else !(x (b i))

private theorem sbp_reduce {n k : ℕ} (b : Fin n → Fin k) (S : Finset (Fin n)) :
    ∃ T : Finset (Fin k), T.card ≤ S.card ∧ ∀ x : Cube k,
      (∏ i ∈ S, cubeCoord x (b i)) = ∏ j ∈ T, cubeCoord x j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨T, ht, hv⟩ := ih
    by_cases hb : b a ∈ T
    · refine ⟨T.erase (b a), ?_, ?_⟩
      · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
          (ht.trans (Finset.card_le_card (Finset.subset_insert _ _)))
      · intro x
        rw [Finset.prod_insert ha, hv x,
          ← Finset.mul_prod_erase T (fun j => cubeCoord x j) hb]
        cases h : x (b a) <;> simp [cubeCoord, h]
    · refine ⟨insert (b a) T, ?_, ?_⟩
      · simpa [ha, hb] using Nat.succ_le_succ ht
      · intro x
        rw [Finset.prod_insert ha, Finset.prod_insert hb, hv x]

private def sbpMask {k : ℕ} (T : Finset (Fin k)) : Fin k →₀ ℕ where
  support := T
  toFun := fun j => if j ∈ T then 1 else 0
  mem_support_toFun := by
    intro j
    by_cases h : j ∈ T <;> simp [h]

private theorem sbp_degree_member {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) :
    m.sum (fun _ e => e) ≤ p.totalDegree :=
  Finset.le_sup (f := fun u : Fin n →₀ ℕ => u.sum fun _ e => e) hm

private theorem sbp_pull {n k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (b : Fin n → Fin k) (s : Cube n) :
    ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧
      q.totalDegree ≤ p.totalDegree ∧ ∀ x : Cube k,
        polynomialValue q x = polynomialValue p (signedBucketVertex b s x) := by
  classical
  choose T hcard hval using sbp_reduce b
  let Q (m : Fin n →₀ ℕ) : MvPolynomial (Fin k) ℝ :=
    MvPolynomial.monomial (sbpMask (T m.support))
      (MvPolynomial.coeff m p * ∏ i ∈ m.support, cubeCoord s i)
  let q := ∑ m ∈ p.support, Q m
  have horig (e : Fin k →₀ ℕ) (he : e ∈ q.support) :
      ∃ m ∈ p.support, sbpMask (T m.support) = e := by
    by_contra! h
    apply (MvPolynomial.mem_support_iff.mp he)
    simp only [q, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro m hm
    simp [Q, MvPolynomial.coeff_monomial, h m hm, Ne.symm (h m hm)]
  refine ⟨q, ?_, ?_, ?_⟩
  · intro e he i
    obtain ⟨m, _, rfl⟩ := horig e he
    change (if i ∈ T m.support then 1 else 0 : ℕ) ≤ 1
    split <;> decide
  · change q.support.sup (fun e => e.sum fun _ v => v) ≤ p.totalDegree
    apply Finset.sup_le
    intro e he
    obtain ⟨m, hm, rfl⟩ := horig e he
    have hmass (U : Finset (Fin k)) :
        (sbpMask U).sum (fun _ e => e) = U.card := by
      change (∑ j ∈ U, (if j ∈ U then 1 else 0 : ℕ)) = U.card
      calc
        _ = ∑ _j ∈ U, (1 : ℕ) := Finset.sum_congr rfl fun j hj => if_pos hj
        _ = _ := by simp
    calc
      _ = (T m.support).card := hmass _
      _ ≤ m.support.card := hcard _
      _ ≤ m.sum (fun _ v => v) := by
        change m.support.card ≤ ∑ j ∈ m.support, m j
        calc
          _ = ∑ _j ∈ m.support, (1 : ℕ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun j hj => by
            have := Finsupp.mem_support_iff.mp hj
            omega
      _ ≤ p.totalDegree := sbp_degree_member hm
  · intro x
    have hnew (U : Finset (Fin k)) :
        (sbpMask U).prod (fun j e => cubeCoord x j ^ e) =
          ∏ j ∈ U, cubeCoord x j := by
      change (∏ j ∈ U, cubeCoord x j ^ (if j ∈ U then 1 else 0 : ℕ)) = _
      exact Finset.prod_congr rfl fun j hj => by rw [if_pos hj, pow_one]
    have hold (m : Fin n →₀ ℕ) (hm : m ∈ p.support) :
        m.prod (fun i e => cubeCoord (signedBucketVertex b s x) i ^ e) =
          (∏ i ∈ m.support, cubeCoord s i) * ∏ j ∈ T m.support, cubeCoord x j := by
      change (∏ i ∈ m.support, cubeCoord (signedBucketVertex b s x) i ^ m i) = _
      rw [← hval m.support x, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have h₁ := hp m hm i
      have h₂ := Finsupp.mem_support_iff.mp hi
      rw [show m i = 1 by omega, pow_one]
      cases hs : s i <;> cases hx : x (b i) <;>
        norm_num [signedBucketVertex, cubeCoord, hs, hx]
    calc
      polynomialValue q x = ∑ m ∈ p.support, MvPolynomial.eval (cubeCoord x) (Q m) := by
        simp only [polynomialValue, q, map_sum]
      _ = ∑ m ∈ p.support, MvPolynomial.eval (cubeCoord (signedBucketVertex b s x))
          (MvPolynomial.monomial m (MvPolynomial.coeff m p)) := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Q, MvPolynomial.eval_monomial, hnew, hold m hm]
        ring
      _ = polynomialValue p (signedBucketVertex b s x) := by
        unfold polynomialValue
        rw [← map_sum]
        exact congrArg (MvPolynomial.eval (cubeCoord (signedBucketVertex b s x)))
          (MvPolynomial.as_sum p).symm

/-- Deterministic lift for the Walsh-tail counterexample construction:
any finite priority list of signed bucket restrictions costs no additional degree.
The first nonzero stage supplies the sign; if every stage vanishes the result is +1. -/
theorem signedBucketPriority_exists {n k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (stages : List ((Fin n → Fin k) × Cube n × Bool)) :
    ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ x : Cube k, polynomialThreshold q x =
        stages.foldr (fun a later =>
          let v := (if a.2.2 then (1 : ℝ) else -1) *
            polynomialValue p (signedBucketVertex a.1 a.2.1 x)
          if v = 0 then later else thresholdSign v) 1 := by
  classical
  induction stages with
  | nil =>
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [IsMultilinear]
    · simp
    · intro x
      norm_num [polynomialThreshold, polynomialValue, thresholdSign]
  | cons a rest ih =>
    obtain ⟨r, hr, hdr, hev⟩ := sbp_pull p hp a.1 a.2.1
    obtain ⟨t, ht, hdt, htail⟩ := ih
    let w : ℝ := if a.2.2 then 1 else -1
    let V (x : Cube k) := w * polynomialValue r x
    let W (x : Cube k) := polynomialValue t x
    let M : ℝ := 1 + ∑ x : Cube k, |W x / V x|
    let q : MvPolynomial (Fin k) ℝ := MvPolynomial.C (M * w) * r + t
    have hmem (m : Fin k →₀ ℕ) (hm : m ∈ q.support) :
        m ∈ r.support ∨ m ∈ t.support := by
      by_cases hrm : m ∈ r.support
      · exact Or.inl hrm
      by_cases htm : m ∈ t.support
      · exact Or.inr htm
      exfalso
      apply (MvPolynomial.mem_support_iff.mp hm)
      simp [MvPolynomial.mem_support_iff] at hrm htm
      simp [q, MvPolynomial.coeff_C_mul, hrm, htm]
    have hqv (x : Cube k) : polynomialValue q x = M * V x + W x := by
      simp [q, V, W, polynomialValue, mul_assoc]
    have hdominates (x : Cube k) (hx : V x ≠ 0) :
        thresholdSign (M * V x + W x) = thresholdSign (V x) := by
      have hle : |W x / V x| ≤ ∑ y : Cube k, |W y / V y| :=
        Finset.single_le_sum (f := fun y : Cube k => |W y / V y|)
          (fun y _ => abs_nonneg _) (Finset.mem_univ x)
      have hlt : |W x / V x| < M := by dsimp only [M]; linarith
      have hpos : 0 < M + W x / V x := by linarith [(abs_lt.mp hlt).1]
      rw [show M * V x + W x = (M + W x / V x) * V x by
        rw [add_mul, div_mul_cancel₀ _ hx]]
      rcases lt_or_gt_of_ne hx with hn | hp'
      · simp [thresholdSign, not_le.mpr hn, not_le.mpr (mul_neg_of_pos_of_neg hpos hn)]
      · simp [thresholdSign, hp'.le, (mul_pos hpos hp').le]
    refine ⟨q, ?_, ?_, ?_⟩
    · intro m hm i
      rcases hmem m hm with h | h
      · exact hr m h i
      · exact ht m h i
    · change q.support.sup (fun e => e.sum fun _ v => v) ≤ p.totalDegree
      apply Finset.sup_le
      intro m hm
      rcases hmem m hm with h | h
      · exact (sbp_degree_member h).trans hdr
      · exact (sbp_degree_member h).trans hdt
    · intro x
      simp only [List.foldr_cons, ← hev x]
      change thresholdSign (polynomialValue q x) =
        (if V x = 0 then _ else thresholdSign (V x))
      rw [hqv x]
      by_cases hz : V x = 0
      · rw [if_pos hz, hz, mul_zero, zero_add]
        exact htail x
      · rw [if_neg hz]
        exact hdominates x hz
```
