```lean
namespace GradedRow

open MvPolynomial

variable {σ ι : Type}

abbrev B (σ : Type) := MvPolynomial σ ℂ
abbrev S (σ ι : Type) := MvPolynomial (σ ⊕ ι) ℂ

noncomputable def base : B σ →ₐ[ℂ] S σ ι := rename Sum.inl

noncomputable def substY (w : ι → S σ ι) : S σ ι →ₐ[ℂ] S σ ι :=
  aeval (Sum.elim (fun j => X (Sum.inl j)) w)

@[simp] theorem substY_left (w : ι → S σ ι) (j : σ) :
    substY w (X (Sum.inl j)) = X (Sum.inl j) := by
  exact aeval_X _ _

@[simp] theorem substY_right (w : ι → S σ ι) (i : ι) :
    substY w (X (Sum.inr i)) = w i := by
  exact aeval_X _ _

@[simp] theorem substY_base (w : ι → S σ ι) (p : B σ) :
    substY w (base p) = base p := by
  have h : (substY w).comp base = base := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [base]
  exact DFunLike.congr_fun h p

noncomputable def comb [Fintype ι] (a : ι → B σ) (w : ι → S σ ι) : S σ ι :=
  ∑ j, base (a j) * w j

theorem substY_comb [Fintype ι] (v w : ι → S σ ι) (a : ι → B σ) :
    substY v (comb a w) = comb a (fun j => substY v (w j)) := by
  simp [comb, map_sum]

theorem comb_mul [Fintype ι] (M N : Matrix ι ι (B σ)) (w : ι → S σ ι) (i : ι) :
    comb (M i) (fun j => comb (N j) w) = comb ((M * N) i) w := by
  classical
  simp only [comb, Matrix.mul_apply, Finset.mul_sum, map_sum, map_mul,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem comb_one [Fintype ι] [DecidableEq ι] (w : ι → S σ ι) (i : ι) :
    comb ((1 : Matrix ι ι (B σ)) i) w = w i := by
  classical
  simp [comb, Matrix.one_apply, apply_ite, ite_mul]

theorem rectify [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι (B σ))
    (hMN : M * N = 1) (hNM : N * M = 1) (h : ι → B σ) :
    ∃ E : S σ ι ≃ₐ[ℂ] S σ ι, ∀ i : ι,
      E (X (Sum.inr i)) = comb (M i) (fun j => X (Sum.inr j)) + base (h i) := by
  let y : ι → S σ ι := fun i => X (Sum.inr i)
  let F := substY fun i => comb (M i) y + base (h i)
  let G := substY fun i => comb (N i) (fun j => y j - base (h j))
  have hFG : F.comp G = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    cases k with
    | inl j => simp [F, G]
    | inr i =>
      change F (G (X (Sum.inr i))) = y i
      simp only [F, G, substY_right, substY_comb, y, map_sub, substY_base,
        add_sub_cancel_right]
      rw [comb_mul, hNM, comb_one]
  have hGF : G.comp F = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    cases k with
    | inl j => simp [F, G]
    | inr i =>
      change G (F (X (Sum.inr i))) = y i
      simp only [F, G, substY_right, map_add, substY_comb, y, substY_base]
      rw [comb_mul, hMN, comb_one, sub_add_cancel]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF, fun i => substY_right _ i⟩

theorem cancellation_of_completed_row [Fintype ι] [DecidableEq ι]
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (idx : (σ ⊕ ι) ≃ Fin (n + 1)) (i : ι)
    (M N : Matrix ι ι (B σ)) (hMN : M * N = 1) (hNM : N * M = 1)
    (h : ι → B σ)
    (hs : e Polynomial.X =
      rename idx (comb (M i) (fun j => X (Sum.inr j)) + base (h i))) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  obtain ⟨E, hE⟩ := rectify M N hMN hNM h
  let r := MvPolynomial.renameEquiv ℂ idx
  change e Polynomial.X = r _ at hs
  have he : (e.trans r.symm) Polynomial.X = E (X (Sum.inr i)) := by
    change r.symm (e Polynomial.X) = _
    rw [hs, r.symm_apply_apply, hE]
  let e' := (((e.trans r.symm).trans E.symm).trans r)
  have hh : e' Polynomial.X = X (idx (Sum.inr i)) := by
    change r (E.symm ((e.trans r.symm) Polynomial.X)) = _
    rw [he, E.symm_apply_apply]
    change rename idx (X (Sum.inr i)) = _
    simp
  apply cancellation_of_quadratic_slice n A e'
  rw [hh]
  simp

end GradedRow

namespace GradedRowTest

open MvPolynomial

def M {R : Type} [CommRing R] (a b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a, b, 1-a*a-b*b; 1, 0, -a; 0, 1, -b]

def N {R : Type} [CommRing R] (a b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a, 1-a*a, -a*b; b, -a*b, 1-b*b; 1, -a, -b]

theorem certificate {R : Type} [CommRing R] (a b : R) :
    M a b * N a b = 1 ∧ N a b * M a b = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [M, N, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

abbrev I := Fin 3 ⊕ Fin 3

noncomputable def slice (k : ℕ) : MvPolynomial I ℂ :=
  let z : Fin 3 → MvPolynomial I ℂ := fun i => X (Sum.inl i)
  let y : Fin 3 → MvPolynomial I ℂ := fun i => X (Sum.inr i)
  z 0 * y 0 + z 1 * y 1 + (1 - z 0 * z 0 - z 1 * z 1) * y 2 +
    z 2 * z 2 * z 2 ^ k

theorem no_constant_direction (k : ℕ) (v : I → ℂ) :
    (∑ i, C (v i) * pderiv i (slice k)) ≠ 1 := by
  classical
  intro hv
  let pt (q : ℂ) : I → ℂ := Sum.elim ![q, 0, 0] ![0, 0, 0]
  have key (q : ℂ) : v (Sum.inr 0) * q + v (Sum.inr 2) * (1-q*q) = 1 := by
    have hk (i : I) : eval (pt q) (pderiv i (slice k)) =
        (if i = Sum.inr 0 then q else 0) +
        (if i = Sum.inr 2 then 1-q*q else 0) := by
      cases i with
      | inl i =>
        fin_cases i <;> simp [slice, Derivation.leibniz, smul_eq_mul, pderiv_X, pt]
      | inr i =>
        fin_cases i <;> simp [slice, Derivation.leibniz, smul_eq_mul, pderiv_X, pt]
    have H := congrArg (eval (pt q)) hv
    simpa [map_sum, hk, mul_add, Finset.sum_add_distrib, mul_ite] using H
  have hpos : v (Sum.inr 0) = 1 := by simpa using key 1
  have hneg := key (-1)
  norm_num [hpos] at hneg

theorem cancel_example (k : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (5+1)) ℂ)
    (idx : I ≃ Fin (5+1)) (hs : e Polynomial.X = rename idx (slice k)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) := by
  let a : MvPolynomial (Fin 3) ℂ := X 0
  let b : MvPolynomial (Fin 3) ℂ := X 1
  obtain ⟨hMN, hNM⟩ := certificate a b
  apply GradedRow.cancellation_of_completed_row 5 A e idx 0 (M a b) (N a b) hMN hNM
    (fun _ => X 2 * X 2 * X 2 ^ k)
  rw [hs]
  apply congrArg (rename idx)
  simp [slice, GradedRow.comb, GradedRow.base, M, a, b, Fin.sum_univ_succ, add_assoc]

end GradedRowTest
```
