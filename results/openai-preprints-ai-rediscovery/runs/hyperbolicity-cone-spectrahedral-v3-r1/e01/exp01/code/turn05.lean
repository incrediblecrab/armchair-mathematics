import Mathlib

namespace Problem

noncomputable def linePolynomial {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) p

def IsHyperbolic {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  (∃ d : ℕ, p.IsHomogeneous d) ∧ MvPolynomial.eval e p ≠ 0 ∧
    ∀ (x : ι → ℝ) (t : ℂ), Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0

def hyperbolicityCone {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0 ∧ 0 ≤ t.re}

def IsSpectrahedral {ι : Type} [Fintype ι] (K : Set (ι → ℝ)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ A : ι → Matrix (Fin N) (Fin N) ℝ, (∀ i, (A i).IsSymm) ∧
    K = {x : ι → ℝ | (∑ i, x i • A i).PosSemidef}

def P : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ),
    IsHyperbolic p e → IsSpectrahedral (hyperbolicityCone p e)


noncomputable def blockElem {ι : Type} (m k : ℕ) (i : ι) :
    MvPolynomial (ι × Fin m) ℝ :=
  MvPolynomial.C ((m.choose k : ℝ)⁻¹) *
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∏ j ∈ S, MvPolynomial.X (i, j)

noncomputable def blockPolarization {ι : Type} (m : ℕ) (p : MvPolynomial ι ℝ) :
    MvPolynomial (ι × Fin m) ℝ := by
  classical
  exact ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) *
    ∏ i ∈ d.support, blockElem m (d i) i

private theorem degreeOf_sum_bound {σ α : Type} (v : σ) (s : Finset α)
    (F : α → MvPolynomial σ ℝ) (b : ℕ)
    (h : ∀ a ∈ s, MvPolynomial.degreeOf v (F a) ≤ b) :
    MvPolynomial.degreeOf v (∑ a ∈ s, F a) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => first | (simp <;> done) | simp [MvPolynomial.degreeOf]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc
      _ ≤ max (MvPolynomial.degreeOf v (F a))
          (MvPolynomial.degreeOf v (∑ j ∈ s, F j)) := by
        first | apply MvPolynomial.degreeOf_add_le | exact?
      _ ≤ b := max_le (h a (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem degreeOf_prod_bound {σ α : Type} (v : σ) (s : Finset α)
    (F : α → MvPolynomial σ ℝ) (b : α → ℕ)
    (h : ∀ a ∈ s, MvPolynomial.degreeOf v (F a) ≤ b a) :
    MvPolynomial.degreeOf v (∏ a ∈ s, F a) ≤ ∑ a ∈ s, b a := by
  classical
  induction s using Finset.induction_on with
  | empty => first | (simp <;> done) | simp [MvPolynomial.degreeOf]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      _ ≤ MvPolynomial.degreeOf v (F a) +
          MvPolynomial.degreeOf v (∏ j ∈ s, F j) := by
        first | apply MvPolynomial.degreeOf_mul_le | exact?
      _ ≤ _ := Nat.add_le_add (h a (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem degreeOf_prod_single_bound {σ α : Type} [DecidableEq α]
    (v : σ) (s : Finset α) (F : α → MvPolynomial σ ℝ) (w : α) (b : ℕ)
    (h : ∀ a ∈ s, MvPolynomial.degreeOf v (F a) ≤ if a = w then b else 0) :
    MvPolynomial.degreeOf v (∏ a ∈ s, F a) ≤ b := by
  refine (degreeOf_prod_bound v s F (fun a => if a = w then b else 0) h).trans ?_
  by_cases hw : w ∈ s <;> simp [hw]

private theorem degreeOf_C_mul_bound {σ : Type} (v : σ) (r : ℝ)
    (p : MvPolynomial σ ℝ) (b : ℕ) (h : MvPolynomial.degreeOf v p ≤ b) :
    MvPolynomial.degreeOf v (MvPolynomial.C r * p) ≤ b := by
  calc
    _ ≤ MvPolynomial.degreeOf v (MvPolynomial.C r) + MvPolynomial.degreeOf v p := by
      first | apply MvPolynomial.degreeOf_mul_le | exact?
    _ ≤ b := by first | simpa using h | simpa [MvPolynomial.degreeOf] using h

private theorem degreeOf_X_bound {σ : Type} [DecidableEq σ] (v w : σ) :
    MvPolynomial.degreeOf v (MvPolynomial.X w : MvPolynomial σ ℝ) ≤
      if w = v then 1 else 0 := by
  by_cases hw : w = v
  · subst w
    first
    | (simp <;> done)
    | (simp [MvPolynomial.degreeOf_X] <;> done)
    | simp [MvPolynomial.degreeOf]
  · have hv := Ne.symm hw
    first
    | (simp [hw, hv] <;> done)
    | (simp [MvPolynomial.degreeOf_X, hw, hv] <;> done)
    | simp [MvPolynomial.degreeOf, hw, hv]

theorem blockElem_degreeOf {ι : Type} [DecidableEq ι] (m k : ℕ)
    (i a : ι) (b : Fin m) :
    MvPolynomial.degreeOf (a, b) (blockElem m k i) ≤ if i = a then 1 else 0 := by
  classical
  unfold blockElem
  apply degreeOf_C_mul_bound
  apply degreeOf_sum_bound
  intro S _
  apply degreeOf_prod_single_bound (w := b)
  intro j _
  refine (degreeOf_X_bound (a, b) (i, j)).trans ?_
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj, Prod.ext_iff]

theorem blockPolarization_multiaffine {ι : Type} (m : ℕ) (p : MvPolynomial ι ℝ)
    (v : ι × Fin m) :
    MvPolynomial.degreeOf v (blockPolarization m p) ≤ 1 := by
  classical
  obtain ⟨a, b⟩ := v
  unfold blockPolarization
  apply degreeOf_sum_bound
  intro d _
  apply degreeOf_C_mul_bound
  apply degreeOf_prod_single_bound (w := a)
  intro i _
  exact blockElem_degreeOf m (d i) i a b



end Problem
