```lean
namespace GradedJet

open MvPolynomial

variable {I : Type}

inductive Form (w : I → ℕ) : ℕ → MvPolynomial I ℂ → Prop where
  | c (a : ℂ) : Form w 0 (C a)
  | x (i : I) : Form w (w i) (X i)
  | z (k : ℕ) : Form w k 0
  | plus {k p q} : Form w k p → Form w k q → Form w k (p + q)
  | times {k l p q} : Form w k p → Form w l q → Form w (k+l) (p*q)

theorem of_support (w : I → ℕ) (k : ℕ) (p : MvPolynomial I ℂ)
    (h : ∀ u ∈ p.support, (u.sum fun i m => m * w i) = k) : Form w k p := by
  classical
  have xp (i : I) (m : ℕ) : Form w (m * w i) ((X i)^m) := by
    induction m with
    | zero => simpa using Form.c (w := w) 1
    | succ m ih => simpa [Nat.succ_mul, pow_succ] using Form.times ih (Form.x i)
  have prod (u : I →₀ ℕ) (s : Finset I) :
      Form w (∑ i ∈ s, u i * w i) (∏ i ∈ s, (X i)^(u i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using Form.c (w := w) 1
    | @insert i s hi ih => simpa [hi] using Form.times (xp i (u i)) ih
  have mon (u : I →₀ ℕ) (a : ℂ) :
      Form w (u.sum fun i m => m * w i) (monomial u a) := by
    simpa [monomial_eq, Finsupp.prod, Finsupp.sum] using
      Form.times (Form.c (w := w) a) (prod u u.support)
  have sm (s : Finset (I →₀ ℕ)) (hs : s ⊆ p.support) :
      Form w k (∑ u ∈ s, monomial u (p.coeff u)) := by
    induction s using Finset.induction_on with
    | empty => simpa using Form.z (w := w) k
    | @insert u s hu ih =>
      rw [Finset.sum_insert hu]
      apply Form.plus
      · rw [← h u (hs (Finset.mem_insert_self _ _))]
        exact mon u _
      · exact ih ((Finset.subset_insert _ _).trans hs)
  conv => arg 3; rw [p.as_sum]
  exact sm _ (by rfl)

noncomputable def origin (w : I → ℕ) :
    MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial {j // w j = 0} ℂ :=
  aeval fun j => if h : w j = 0 then X ⟨j,h⟩ else 0

noncomputable def sp (w : I → ℕ) : MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ :=
  (rename Subtype.val).comp (origin w)

noncomputable def erase (w : I → ℕ) (d : ℕ) :
    MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ :=
  aeval fun i => if w i = d then 0 else X i

theorem origin_nonzero (w : I → ℕ) (i : I) (h : w i ≠ 0) : origin w (X i) = 0 := by
  simp [origin, h]

theorem vanish {R : Type} [CommRing R] [Algebra ℂ R] {w : I → ℕ}
    (F : MvPolynomial I ℂ →ₐ[ℂ] R) (hF : ∀ i, w i ≠ 0 → F (X i) = 0)
    {k p} (hp : Form w k p) : k ≠ 0 → F p = 0 := by
  induction hp with
  | c => simp
  | x i => exact hF i
  | z => simp
  | plus hp hq ih jh => intro hk; simp [ih hk, jh hk]
  | @times k l p q hp hq ih jh =>
    intro h
    by_cases hk : k = 0
    · have hl : l ≠ 0 := by omega
      simp [jh hl]
    · simp [ih hk]

theorem mismatch {R : Type} [CommRing R] [Algebra ℂ R] {w : I → ℕ}
    (F : MvPolynomial I ℂ →ₐ[ℂ] R) (hF : ∀ i, w i ≠ 0 → F (X i) = 0)
    (i : I) {k p} (hp : Form w k p) : k ≠ w i → F (pderiv i p) = 0 := by
  classical
  induction hp with
  | c => simp
  | x j =>
    intro h
    have hji : j ≠ i := fun e => h (congrArg w e)
    simp [pderiv_X, Pi.single_apply, hji, Ne.symm hji]
  | z => simp
  | plus hp hq ih jh => intro h; simp [ih h, jh h]
  | @times k l p q hp hq ih jh =>
    intro h
    have h₁ : F p = 0 ∨ F (pderiv i q) = 0 := by
      by_cases hk : k = 0
      · exact Or.inr (jh (by omega))
      · exact Or.inl (vanish F hF hp hk)
    have h₂ : F q = 0 ∨ F (pderiv i p) = 0 := by
      by_cases hl : l = 0
      · exact Or.inr (ih (by omega))
      · exact Or.inl (vanish F hF hq hl)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      simp [Derivation.leibniz, smul_eq_mul, h₁, h₂]

theorem unimodular [Fintype I] (w : I → ℕ) {d p} (hp : Form w d p)
    (b : I → MvPolynomial I ℂ) (hb : (∑ i, b i * pderiv i p) = 1) :
    (∑ i ∈ Finset.univ.filter (fun i => w i = d),
      origin w (b i) * origin w (pderiv i p)) = 1 := by
  classical
  have H := congrArg (origin w) hb
  simp only [map_sum, map_mul, map_one] at H
  rw [← H]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hh : d ≠ w i := fun he => hn (Finset.mem_filter.mpr ⟨hi, he.symm⟩)
  rw [mismatch _ (origin_nonzero w) i hp hh, mul_zero]

theorem fix {w : I → ℕ} (F : MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ)
    {k p} (hp : Form w k p) : (∀ i, w i ≤ k → F (X i) = X i) → F p = p := by
  induction hp with
  | c a => intro _; exact F.commutes a
  | x i => exact fun hh => hh i le_rfl
  | z => simp
  | plus hp hq ih jh => intro h; simp [ih h, jh h]
  | @times k l p q hp hq ih jh =>
    intro h
    rw [map_mul, ih (fun i hi => h i (by omega)), jh (fun i hi => h i (by omega))]

theorem erase_lt {w : I → ℕ} {k d p} (hp : Form w k p) (h : k < d) :
    erase w d p = p := by
  apply fix _ hp
  intro i hi
  have hh : w i ≠ d := by omega
  simp [erase, hh]

theorem sp_zero {w : I → ℕ} {p} (hp : Form w 0 p) : sp w p = p := by
  apply fix _ hp
  intro i hi
  have hh : w i = 0 := by omega
  simp [sp, origin, hh]

theorem sp_pos {w : I → ℕ} {k p} (hp : Form w k p) (h : k ≠ 0) :
    sp w p = 0 := by
  simp [sp, vanish _ (origin_nonzero w) hp h]

noncomputable def jet [Fintype I] (w : I → ℕ) (d : ℕ) (p : MvPolynomial I ℂ) :=
  ∑ i ∈ Finset.univ.filter (fun i => w i = d), sp w (pderiv i p) * X i

theorem jet_mul [Fintype I] (w : I → ℕ) (d : ℕ) (p q : MvPolynomial I ℂ) :
    jet w d (p*q) = sp w p * jet w d q + sp w q * jet w d p := by
  simp only [jet, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] <;> ac_rfl

theorem split [Fintype I] {w : I → ℕ} {d : ℕ} (hd : 0 < d) {k p}
    (hp : Form w k p) : k = d → p = erase w d p + jet w d p := by
  classical
  induction hp with
  | c a => omega
  | x j =>
    intro hj
    simp [erase, hj, jet, pderiv_X, Pi.single_apply, apply_ite, ite_mul]
  | z => simp [jet]
  | plus hp hq ih jh =>
    intro h
    have hj : ∀ p q : MvPolynomial I ℂ,
        jet w d (p+q) = jet w d p + jet w d q := by
      intros
      simp [jet, add_mul, Finset.sum_add_distrib]
    rw [map_add, hj]
    linear_combination ih h + jh h
  | @times k l p q hp hq ih jh =>
    intro he
    rw [map_mul, jet_mul]
    by_cases hk : k = 0
    · subst k
      have hl : l = d := by omega
      rw [sp_zero hp, sp_pos hq (by omega), erase_lt hp hd, zero_mul, add_zero,
        ← mul_add, ← jh hl]
    · by_cases hl : l = 0
      · subst l
        have hkd : k = d := by omega
        rw [sp_zero hq, sp_pos hp hk, erase_lt hq hd, zero_mul, zero_add,
          mul_comm q (jet w d p), ← add_mul, ← ih hkd]
      · rw [sp_pos hp hk, sp_pos hq hl, erase_lt hp (by omega), erase_lt hq (by omega)]
        simp

theorem homogeneous_slice_certificate {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (w : Fin (n+1) → ℕ) (d : ℕ) (hd : 0 < d)
    (hw : ∀ u ∈ (e Polynomial.X).support, (u.sum fun i m => m * w i) = d) :
    e Polynomial.X = erase w d (e Polynomial.X) + jet w d (e Polynomial.X) ∧
    ∃ b : Fin (n+1) → MvPolynomial {j // w j = 0} ℂ,
      (∑ i ∈ Finset.univ.filter (fun i => w i = d),
        b i * origin w (pderiv i (e Polynomial.X))) = 1 := by
  have hp := of_support w d _ hw
  obtain ⟨a, ha⟩ := qc_slice e
  exact ⟨split hd hp rfl, fun i => origin w (a i), unimodular w hp a ha⟩

end GradedJet
```
