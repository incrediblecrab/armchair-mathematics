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
      exact (MvPolynomial.mem_support_iff.mp hu)
        (by rw [MvPolynomial.coeff_add, h₁, h₂, zero_add])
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
    change cubeCoord y i ^ s i = _
    rw [oneExp s hs i hi, pow_one]
    exact fhCoordBucket h σ x i
  change polynomialValue (MvPolynomial.monomial (fhMaskExp (T s)) (c s)) x = _
  rw [fhMaskTerm_eval, ← he s x, MvPolynomial.eval_monomial, hprod]
  dsimp only [c]
  ring

theorem fhDisagreementRatio (ρ e o : ℝ) (hρ : 0 < ρ) (he : 0 ≤ e)
    (ho : 0 ≤ o) (hs : e + o ≤ ρ) :
    4 * (e + 2*o) / (9*ρ) ≤ (e+o)/(ρ+e) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  by_cases h : 8*e ≤ ρ
  · have h₁ : 0 ≤ 5*ρ - 4*e := by linarith
    nlinarith only [mul_nonneg he h₁, mul_nonneg ho (sub_nonneg.mpr h)]
  · have h₁ : 0 ≤ 8*e-ρ := by linarith
    nlinarith only [sq_nonneg (ρ-2*e), mul_nonneg (sub_nonneg.mpr hs) h₁]

private theorem fhDampedBernoulli (r : ℝ) (hr : r ≤ 1) (j : ℕ) :
    (1-r)^j * (1+(j:ℝ)*r) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (1-r)*(1+((j:ℝ)+1)*r) ≤ 1+(j:ℝ)*r := by
      nlinarith only [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sq_nonneg r)]
    calc
      _ = (1-r)^j * ((1-r)*(1+((j:ℝ)+1)*r)) := by rw [Nat.cast_succ, pow_succ, mul_assoc]
      _ ≤ (1-r)^j * (1+(j:ℝ)*r) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr hr) _)
      _ ≤ 1 := ih

theorem fhMultiplierHalf {k j : ℕ} (hk : 1 ≤ k) (hj : k ≤ j) :
    (1-1/(k:ℝ))^j ≤ 1/2 := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have hr : 1/(k:ℝ) ≤ 1 := (div_le_iff₀ h0).2 (by simpa using h1)
  have hscale : (1:ℝ) ≤ (j:ℝ)*(1/(k:ℝ)) := by
    calc
      (1:ℝ) = (k:ℝ)*(1/(k:ℝ)) := by field_simp [h0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  have h := mul_le_mul_of_nonneg_left
    (show (2:ℝ) ≤ 1+(j:ℝ)*(1/(k:ℝ)) by linarith)
    (pow_nonneg (sub_nonneg.mpr hr) j)
  linarith only [h, fhDampedBernoulli (1/(k:ℝ)) hr j]

theorem fhSpectralLoss {α : Type*} [Fintype α] (level : α → ℕ) (coef : α → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ s : α, if k ≤ level s then (coef s)^2 / 2 else 0) ≤
      (∑ s : α, (coef s)^2) - ∑ s : α, (1-1/(k:ℝ))^(level s) * (coef s)^2 := by
  classical
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have hr : 1/(k:ℝ) ≤ 1 := (div_le_iff₀ h0).2 (by simpa using h1)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : k ≤ level s
  · rw [if_pos hs]
    linarith only [mul_le_mul_of_nonneg_right (fhMultiplierHalf hk hs) (sq_nonneg (coef s))]
  · rw [if_neg hs]
    have hle : (1-1/(k:ℝ))^(level s) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hr) (by linarith [one_div_pos.mpr h0]) _
    linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg (coef s))]
```
