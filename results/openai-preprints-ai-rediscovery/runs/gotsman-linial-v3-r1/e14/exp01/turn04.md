```lean
private theorem fhCoordSquare {m : ℕ} (x : Cube m) (j : Fin m) :
    cubeCoord x j * cubeCoord x j = 1 := by
  cases h : x j <;> simp [cubeCoord, h]

theorem fhBucketMask {n m : ℕ} (h : Fin n → Fin m) (S : Finset (Fin n)) :
    ∃ T : Finset (Fin m), T.card ≤ S.card ∧ ∀ x : Cube m,
      (∏ i ∈ S, cubeCoord x (h i)) = ∏ j ∈ T, cubeCoord x j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨T, hcard, hT⟩ := ih
    rw [Finset.card_insert_of_notMem ha]
    by_cases hj : h a ∈ T
    · refine ⟨T.erase (h a), ?_, ?_⟩
      · exact ((Finset.card_le_card (Finset.erase_subset _ _)).trans hcard).trans
          (Nat.le_succ _)
      · intro x
        have hsplit : cubeCoord x (h a) * (∏ j ∈ T.erase (h a), cubeCoord x j) =
            ∏ j ∈ T, cubeCoord x j := by
          calc
            _ = ∏ j ∈ insert (h a) (T.erase (h a)), cubeCoord x j :=
              (Finset.prod_insert (Finset.notMem_erase _ _)).symm
            _ = _ := by rw [Finset.insert_erase hj]
        rw [Finset.prod_insert ha, hT x, ← hsplit, ← mul_assoc, fhCoordSquare, one_mul]
    · refine ⟨insert (h a) T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj]
        exact Nat.succ_le_succ hcard
      · intro x
        rw [Finset.prod_insert ha, Finset.prod_insert hj, hT x]

private def fhMaskExp {m : ℕ} (T : Finset (Fin m)) : Fin m →₀ ℕ where
  support := T
  toFun i := if i ∈ T then 1 else 0
  mem_support_toFun i := by by_cases hi : i ∈ T <;> simp [hi]

private theorem fhMaskTerm_good {m : ℕ} (T : Finset (Fin m)) (c : ℝ) :
    IsMultilinear (MvPolynomial.monomial (fhMaskExp T) c) ∧
      (MvPolynomial.monomial (fhMaskExp T) c).totalDegree ≤ T.card := by
  classical
  have onlyExp (s : Fin m →₀ ℕ)
      (hs : s ∈ (MvPolynomial.monomial (fhMaskExp T) c).support) : s = fhMaskExp T := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp hs)
      (by simp [MvPolynomial.coeff_monomial, Ne.symm hn])
  constructor
  · intro s hs i
    rw [onlyExp s hs]
    change (if i ∈ T then (1 : ℕ) else 0) ≤ 1
    split <;> decide
  · apply Finset.sup_le
    intro s hs
    rw [onlyExp s hs]
    change (∑ j ∈ T, if j ∈ T then (1 : ℕ) else 0) ≤ T.card
    calc
      _ = ∑ _j ∈ T, (1 : ℕ) := Finset.sum_congr rfl fun j hj => if_pos hj
      _ ≤ T.card := by simp

private theorem fhMaskTerm_eval {m : ℕ} (T : Finset (Fin m)) (c : ℝ) (x : Cube m) :
    polynomialValue (MvPolynomial.monomial (fhMaskExp T) c) x =
      c * ∏ j ∈ T, cubeCoord x j := by
  unfold polynomialValue
  rw [MvPolynomial.eval_monomial]
  apply congrArg (c * ·)
  change (∏ j ∈ T, cubeCoord x j ^ (if j ∈ T then (1 : ℕ) else 0)) = _
  exact Finset.prod_congr rfl fun j hj => by simp [hj]

private theorem fhGoodSum {α : Type*} {m D : ℕ} (S : Finset α)
    (A : α → MvPolynomial (Fin m) ℝ)
    (hA : ∀ t ∈ S, IsMultilinear (A t) ∧ (A t).totalDegree ≤ D) :
    IsMultilinear (∑ t ∈ S, A t) ∧ (∑ t ∈ S, A t).totalDegree ≤ D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [IsMultilinear]
  | @insert t S ht ih =>
    have H := hA t (Finset.mem_insert_self _ _)
    have K := ih (fun s hs => hA s (Finset.mem_insert_of_mem hs))
    rw [Finset.sum_insert ht]
    constructor
    · intro u hu i
      by_contra hi
      have h₁ : (A t).coeff u = 0 := by
        by_contra hc
        exact hi (H.1 u (MvPolynomial.mem_support_iff.mpr hc) i)
      have h₂ : (∑ s ∈ S, A s).coeff u = 0 := by
        by_contra hc
        exact hi (K.1 u (MvPolynomial.mem_support_iff.mpr hc) i)
      exact (MvPolynomial.mem_support_iff.mp hu) (by rw [MvPolynomial.coeff_add, h₁, h₂, zero_add])
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le H.2 K.2)

def fhSignedBucket {n m : ℕ} (h : Fin n → Fin m) (σ : Cube n) (x : Cube m) :
    Cube n := fun i => if σ i then x (h i) else !(x (h i))

private theorem fhCoordBucket {n m : ℕ} (h : Fin n → Fin m) (σ : Cube n)
    (x : Cube m) (i : Fin n) :
    cubeCoord (fhSignedBucket h σ x) i = cubeCoord σ i * cubeCoord x (h i) := by
  cases ha : σ i <;> cases hb : x (h i) <;> norm_num [cubeCoord, fhSignedBucket, ha, hb]

theorem fhBucketRealize {n m d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d)
    (h : Fin n → Fin m) (σ : Cube n) (b : ℝ) :
    ∃ q : MvPolynomial (Fin m) ℝ, IsMultilinear q ∧ q.totalDegree ≤ min d m ∧
      ∀ x : Cube m, polynomialValue q x = b * polynomialValue p (fhSignedBucket h σ x) := by
  classical
  choose T hc he using fun (s : Fin n →₀ ℕ) => fhBucketMask h s.support
  let c (s : Fin n →₀ ℕ) := b * p.coeff s * ∏ i ∈ s.support, cubeCoord σ i
  let A (s : Fin n →₀ ℕ) : MvPolynomial (Fin m) ℝ :=
    MvPolynomial.monomial (fhMaskExp (T s)) (c s)
  have oneExp (s : Fin n →₀ ℕ) (hs : s ∈ p.support) (i : Fin n) (hi : i ∈ s.support) :
      s i = 1 := by
    have := Finsupp.mem_support_iff.mp hi
    have := hp s hs i
    omega
  have good (s : Fin n →₀ ℕ) (hs : s ∈ p.support) :
      IsMultilinear (A s) ∧ (A s).totalDegree ≤ min d m := by
    obtain ⟨hm, hT⟩ := fhMaskTerm_good (T s) (c s)
    have hsize : s.support.card ≤ p.totalDegree := by
      calc
        s.support.card = ∑ _i ∈ s.support, (1 : ℕ) := by simp
        _ = ∑ i ∈ s.support, s i := Finset.sum_congr rfl fun i hi => (oneExp s hs i hi).symm
        _ ≤ p.totalDegree := Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hs
    exact ⟨hm, le_min (hT.trans ((hc s).trans (hsize.trans hd)))
      (hT.trans (by simpa using Finset.card_le_univ (T s)))⟩
  obtain ⟨hml, hdeg⟩ := fhGoodSum p.support A good
  refine ⟨∑ s ∈ p.support, A s, hml, hdeg, ?_⟩
  intro x
  let y := fhSignedBucket h σ x
  have expand : polynomialValue p y = ∑ s ∈ p.support,
      MvPolynomial.eval (cubeCoord y) (MvPolynomial.monomial s (p.coeff s)) := by
    calc
      _ = MvPolynomial.eval (cubeCoord y)
          (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s)) :=
        congrArg (MvPolynomial.eval (cubeCoord y)) p.as_sum
      _ = _ := by rw [map_sum]
  change MvPolynomial.eval (cubeCoord x) (∑ s ∈ p.support, A s) = b * polynomialValue p y
  rw [map_sum, expand, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hprod : s.prod (fun i e => cubeCoord y i ^ e) =
      (∏ i ∈ s.support, cubeCoord σ i) * (∏ i ∈ s.support, cubeCoord x (h i)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [oneExp s hs i hi, pow_one]
    exact fhCoordBucket h σ x i
  change polynomialValue (MvPolynomial.monomial (fhMaskExp (T s)) (c s)) x = _
  rw [fhMaskTerm_eval, ← he s x, MvPolynomial.eval_monomial, hprod]
  dsimp only [c]
  ring
```
