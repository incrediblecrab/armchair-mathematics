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
```
