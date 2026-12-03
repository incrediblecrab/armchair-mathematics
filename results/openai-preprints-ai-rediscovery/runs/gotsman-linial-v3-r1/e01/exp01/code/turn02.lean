import Mathlib

namespace Problem

abbrev Cube (n : ℕ) := Fin n → Bool

def cubeCoord {n : ℕ} (x : Cube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

def flipAt {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

noncomputable def thresholdSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

noncomputable def sensitiveVertices {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ f (flipAt i x)

noncomputable def averageSensitivity {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

noncomputable def polynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Cube n) : ℝ :=
  MvPolynomial.eval (cubeCoord x) p

noncomputable def polynomialThreshold {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Cube n → ℝ :=
  fun x => thresholdSign (polynomialValue p x)

def P : Prop :=
  ∃ C : ℝ, ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
    ∀ p : MvPolynomial (Fin n) ℝ,
      IsMultilinear p → p.totalDegree ≤ d →
        averageSensitivity (polynomialThreshold p) ≤ C * (d : ℝ) * Real.sqrt (n : ℝ)


open scoped BigOperators
noncomputable section

def bucketVertex {n m : ℕ} (h : Fin n → Fin m) (y : Cube m) (a : Cube n) : Cube n :=
  fun i => if y (h i) then !(a i) else a i

theorem bucket_coord {n m : ℕ} (h : Fin n → Fin m) (y : Cube m) (a : Cube n)
    (i : Fin n) :
    cubeCoord (bucketVertex h y a) i = (-cubeCoord a i) * cubeCoord y (h i) := by
  cases ha : a i <;> cases hy : y (h i) <;> norm_num [bucketVertex, cubeCoord, ha, hy]

def bucketRed {m : ℕ} (t : Fin m →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => t j % 2

theorem bucketRed_apply {m : ℕ} (t : Fin m →₀ ℕ) (j : Fin m) :
    bucketRed t j = t j % 2 := rfl

theorem bucket_pow {m : ℕ} (y : Cube m) (j : Fin m) (k : ℕ) :
    cubeCoord y j ^ (k % 2) = cubeCoord y j ^ k := by
  have hs : cubeCoord y j ^ 2 = 1 := by cases hy : y j <;> norm_num [cubeCoord, hy]
  calc
    _ = cubeCoord y j ^ (k % 2) * (cubeCoord y j ^ 2) ^ (k / 2) := by simp [hs]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem bucketRed_prod {m : ℕ} (t : Fin m →₀ ℕ) (y : Cube m) :
    (bucketRed t).prod (fun j k => cubeCoord y j ^ k) =
      t.prod (fun j k => cubeCoord y j ^ k) := by
  classical
  simp [Finsupp.prod_fintype, bucketRed_apply, bucket_pow]

def bucketTerm {n m : ℕ} (h : Fin n → Fin m) (a : Cube n) (s : Fin n →₀ ℕ) (c : ℝ) :
    MvPolynomial (Fin m) ℝ :=
  MvPolynomial.monomial (bucketRed (s.mapDomain h))
    (c * s.prod (fun i e => (-cubeCoord a i) ^ e))

theorem bucketTerm_eval {n m : ℕ} (h : Fin n → Fin m) (a : Cube n) (s : Fin n →₀ ℕ)
    (c : ℝ) (y : Cube m) :
    MvPolynomial.eval (cubeCoord y) (bucketTerm h a s c) =
      MvPolynomial.eval (cubeCoord (bucketVertex h y a)) (MvPolynomial.monomial s c) := by
  have he : (s.mapDomain h).prod (fun j e => cubeCoord y j ^ e) =
      s.prod (fun i e => cubeCoord y (h i) ^ e) :=
    Finsupp.prod_mapDomain_index (by simp) (by intros; apply pow_add)
  simp only [bucketTerm, MvPolynomial.eval_monomial, bucketRed_prod, he, bucket_coord,
    mul_pow, Finsupp.prod, Finset.prod_mul_distrib, mul_assoc]

def bucketPoly {n m : ℕ} (h : Fin n → Fin m) (a : Cube n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  ∑ s ∈ p.support, bucketTerm h a s (MvPolynomial.coeff s p)

theorem bucketPoly_eval {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) (y : Cube m) :
    MvPolynomial.eval (cubeCoord y) (bucketPoly h a p) =
      MvPolynomial.eval (cubeCoord (bucketVertex h y a)) p := by
  unfold bucketPoly
  rw [map_sum]
  simp_rw [bucketTerm_eval]
  rw [← map_sum, ← p.as_sum]

theorem bucketPoly_support {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) {t : Fin m →₀ ℕ} (ht : t ∈ (bucketPoly h a p).support) :
    ∃ s ∈ p.support, t = bucketRed (s.mapDomain h) := by
  classical
  obtain ⟨s, hs, hts⟩ := Finset.mem_biUnion.mp
    (MvPolynomial.support_sum (s := p.support)
      (f := fun s => bucketTerm h a s (MvPolynomial.coeff s p)) ht)
  refine ⟨s, hs, Finset.mem_singleton.mp ?_⟩
  apply MvPolynomial.support_monomial_subset
  exact hts

theorem bucketPoly_multilinear {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) : IsMultilinear (bucketPoly h a p) := by
  intro t ht j
  obtain ⟨s, _, rfl⟩ := bucketPoly_support h a p ht
  rw [bucketRed_apply]
  omega

theorem bucketPoly_degree {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) :
    (bucketPoly h a p).totalDegree ≤ min p.totalDegree m := by
  classical
  apply Finset.sup_le
  intro t ht
  obtain ⟨s, hs, rfl⟩ := bucketPoly_support h a p ht
  have hdeg : s.sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun v : Fin n →₀ ℕ => v.sum (fun _ e => e)) hs
  have he : (s.mapDomain h).sum (fun _ e => e) = s.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (by simp) (by simp)
  apply le_min
  · refine le_trans ?_ (he.le.trans hdeg)
    simp only [Finsupp.sum_fintype, bucketRed_apply]
    apply Finset.sum_le_sum
    intro j _
    exact Nat.mod_le _ _
  · calc
      _ = ∑ j : Fin m, (s.mapDomain h) j % 2 := by simp [Finsupp.sum_fintype, bucketRed_apply]
      _ ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun j _ => by omega
      _ = m := by simp

theorem bucketPoly_threshold {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialThreshold (bucketPoly h a p) =
      fun y => polynomialThreshold p (bucketVertex h y a) := by
  funext y
  simp [polynomialThreshold, polynomialValue, bucketPoly_eval]

#check Fintype.mem_piFinset
#check Finset.prod_ite_eq'
#check Finset.prod_ite_eq
#check Finset.prod_erase_mul
#check Finset.card_erase_of_mem
#check Finset.single_le_sum
#check Finset.sum_eq_single
#check Finset.sum_filter
end



end Problem
