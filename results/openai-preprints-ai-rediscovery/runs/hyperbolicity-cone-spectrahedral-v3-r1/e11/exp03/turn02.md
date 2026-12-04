```lean
open scoped BigOperators
open Matrix

namespace TriPath

structure Rep {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) where
  S : Type
  [finiteS : Fintype S]
  idx : S → ℕ
  hinj : Function.Injective idx
  T : S → S → ((ι → ℝ) →ₗ[ℝ] ℝ)
  r : S → ((ι → ℝ) →ₗ[ℝ] ℝ)
  b : S → ℝ
  w : (ι → ℝ) → S → ℝ
  upper : ∀ i j, idx j ≤ idx i → T i j = 0
  state : ∀ y i, w y i = b i + ∑ j, T i j y * w y j
  output : ∀ y, MvPolynomial.eval (e + y) p =
    MvPolynomial.eval e p + ∑ j, r j y * w y j

attribute [instance] Rep.finiteS

noncomputable def constRep {ι : Type} (e : ι → ℝ) (a : ℝ) :
    Rep (MvPolynomial.C a) e where
  S := Empty
  idx := Empty.elim
  hinj := fun i => nomatch i
  T := Empty.elim
  r := Empty.elim
  b := Empty.elim
  w := fun _ => Empty.elim
  upper := fun i => nomatch i
  state := fun _ i => nomatch i
  output := by simp

noncomputable def addRep {ι : Type} {p q : MvPolynomial ι ℝ} {e : ι → ℝ}
    (A : Rep p e) (B : Rep q e) : Rep (p + q) e where
  S := A.S ⊕ B.S
  idx := Sum.elim (fun i => 2 * A.idx i) (fun i => 2 * B.idx i + 1)
  hinj := by
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (A.hinj (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (B.hinj (by omega))
  T := Sum.elim (fun i => Sum.elim (A.T i) (fun _ => 0))
    (fun i => Sum.elim (fun _ => 0) (B.T i))
  r := Sum.elim A.r B.r
  b := Sum.elim A.b B.b
  w := fun y => Sum.elim (A.w y) (B.w y)
  upper := by
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at *
    · exact A.upper i j (by omega)
    · exact B.upper i j (by omega)
  state := by
    rintro y (i|i) <;> simp [Fintype.sum_sum_type, A.state y i, B.state y i] <;> done
  output := by
    intro y
    simp only [map_add, A.output y, B.output y, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    ring

noncomputable def mulXRep {ι : Type} {p : MvPolynomial ι ℝ} {e : ι → ℝ}
    (A : Rep p e) (k : ι) : Rep (p * MvPolynomial.X k) e where
  S := Unit ⊕ A.S
  idx := Sum.elim (fun _ => 0) (fun i => A.idx i + 1)
  hinj := by
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · omega
    · omega
    · exact congrArg Sum.inr (A.hinj (by omega))
  T := Sum.elim (fun _ => Sum.elim (fun _ => 0) A.r)
    (fun i => Sum.elim (fun _ => 0) (A.T i))
  r := Sum.elim (fun _ => LinearMap.proj k) (fun i => e k • A.r i)
  b := Sum.elim (fun _ => MvPolynomial.eval e p) A.b
  w := fun y => Sum.elim (fun _ => MvPolynomial.eval (e + y) p) (A.w y)
  upper := by
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at *
    · omega
    · exact A.upper i j (by omega)
  state := by
    rintro y (i|i)
    · simpa [Fintype.sum_sum_type] using A.output y
    · simpa [Fintype.sum_sum_type] using A.state y i
  output := by
    intro y
    simp [Fintype.sum_sum_type, LinearMap.proj_apply, Pi.add_apply, Finset.mul_sum,
      ← mul_assoc]
    rw [A.output y]
    ring_nf
    <;> simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]

theorem exists_rep {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Nonempty (Rep p e) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨constRep e a⟩
  | add p q hp hq => exact ⟨addRep hp.some hq.some⟩
  | mul_X p k hp => exact ⟨mulXRep hp.some k⟩

end TriPath

#check Matrix.IsUpperTriangular
#check LinearOrder.lift'
#check Matrix.replicateCol_mul_replicateRow
#check Matrix.det_smul
#check Polynomial.funext
#check Polynomial.eval_charpoly
#check Matrix.eval_charpoly
#check Polynomial.eq_of_infinite_eval_eq
#check Polynomial.eq_of_infinite_isRoot
#check Matrix.det_X_sub_C
#check Polynomial.Splits.sum_roots_eq_nextCoeff
```
