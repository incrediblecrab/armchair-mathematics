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

def bucketMean {α : Type*} [Fintype α] (u : α → ℝ) : ℝ :=
  (∑ a, u a) / (Fintype.card α : ℝ)

theorem bucketMean_sum {α β : Type*} [Fintype α] [Fintype β] (u : α → β → ℝ) :
    bucketMean (fun a => ∑ b, u a b) = ∑ b, bucketMean (fun a => u a b) := by
  simp only [bucketMean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

theorem bucketMean_comm {α β : Type*} [Fintype α] [Fintype β] (u : α → β → ℝ) :
    bucketMean (fun a => bucketMean (u a)) =
      bucketMean (fun b => bucketMean (fun a => u a b)) := by
  simp only [bucketMean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem bucketMean_const {α : Type*} [Fintype α] [Nonempty α] (r : ℝ) :
    bucketMean (fun _ : α => r) = r := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [bucketMean, nsmul_eq_mul, mul_comm, hc]

theorem bucketMean_equiv {α : Type*} [Fintype α] (e : α ≃ α) (u : α → ℝ) :
    bucketMean (fun a => u (e a)) = bucketMean u := by
  unfold bucketMean
  rw [Equiv.sum_comp]

def bucketCut (r s : ℝ) : ℝ := if r ≠ s then 1 else 0

theorem bucket_sensitivity {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f =
      ∑ i, bucketMean (fun x => bucketCut (f x) (f (flipAt i x))) := by
  classical
  unfold averageSensitivity
  apply Finset.sum_congr rfl
  intro i _
  simp [bucketMean, bucketCut, sensitiveVertices, Cube, Finset.sum_boole]

def bucketVertex {n m : ℕ} (h : Fin n → Fin m) (y : Cube m) (a : Cube n) : Cube n :=
  fun i => if y (h i) then !(a i) else a i

def bucketFlip {n m : ℕ} (h : Fin n → Fin m) (j : Fin m) (x : Cube n) : Cube n :=
  fun i => if h i = j then !(x i) else x i

theorem bucketVertex_flip {n m : ℕ} (h : Fin n → Fin m) (y : Cube m) (a : Cube n)
    (j : Fin m) :
    bucketVertex h (flipAt j y) a = bucketFlip h j (bucketVertex h y a) := by
  funext i
  by_cases hi : h i = j
  · cases hy : y j <;> simp [bucketVertex, bucketFlip, flipAt, hi, hy]
  · simp [bucketVertex, bucketFlip, flipAt, Function.update_of_ne hi, hi]

def bucketVertexEquiv {n m : ℕ} (h : Fin n → Fin m) (y : Cube m) : Cube n ≃ Cube n :=
  have hinv : Function.Involutive (bucketVertex h y) := by
    intro a
    funext i
    cases hy : y (h i) <;> simp [bucketVertex, hy]
  ⟨bucketVertex h y, bucketVertex h y, hinv, hinv⟩

def bucketNS {n : ℕ} (m : ℕ) (f : Cube n → ℝ) : ℝ :=
  bucketMean fun j : Fin m => bucketMean fun h : Fin n → Fin m =>
    bucketMean fun x => bucketCut (f x) (f (bucketFlip h j x))

theorem bucket_fixed_hash {n m : ℕ} (h : Fin n → Fin m) (f : Cube n → ℝ) :
    bucketMean (fun a => averageSensitivity (fun y => f (bucketVertex h y a))) =
      ∑ j : Fin m, bucketMean (fun x => bucketCut (f x) (f (bucketFlip h j x))) := by
  simp_rw [bucket_sensitivity]
  rw [bucketMean_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [bucketMean_comm]
  simp_rw [bucketVertex_flip]
  let u := fun x => bucketCut (f x) (f (bucketFlip h j x))
  calc
    _ = bucketMean (fun _ : Cube m => bucketMean u) := by
      apply congrArg bucketMean
      funext y
      exact bucketMean_equiv (bucketVertexEquiv h y) u
    _ = _ := bucketMean_const _

theorem bucket_identity {n m : ℕ} (hm : 0 < m) (f : Cube n → ℝ) :
    bucketMean (fun h : Fin n → Fin m => bucketMean (fun a =>
      averageSensitivity (fun y => f (bucketVertex h y a)))) = m * bucketNS m f := by
  simp_rw [bucket_fixed_hash]
  rw [bucketMean_sum]
  unfold bucketNS
  conv_rhs => rw [bucketMean]
  rw [Fintype.card_fin]
  have hz : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

#check Fintype.piFinset
#check Fintype.card_piFinset
#check Finset.card_pi
#check MvPolynomial.totalDegree_le_iff
#check MvPolynomial.totalDegree_monomial
#check MvPolynomial.support_sum
#check MvPolynomial.eval_monomial
#check MvPolynomial.as_sum
#check Finsupp.mapDomain
#check Finsupp.prod_mapDomain_index
#check Finsupp.sum_mapDomain_index
#check one_add_mul_le_pow
end



end Problem
