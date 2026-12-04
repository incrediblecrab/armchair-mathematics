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
    rw [monomial_eq]
    first
    | simpa only [zero_add, Finsupp.prod, Finsupp.sum] using
        Form.times (Form.c (w := w) a) (prod u u.support)
    | simpa only [add_zero, Finsupp.prod, Finsupp.sum] using
        Form.times (prod u u.support) (Form.c (w := w) a)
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

noncomputable def cut (J : I → Prop) [DecidablePred J] :
    MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ :=
  aeval fun i => if J i then 0 else X i

@[simp] theorem cut_X (J : I → Prop) [DecidablePred J] (i : I) :
    cut J (X i) = if J i then 0 else X i := aeval_X _ _

noncomputable def erase (w : I → ℕ) (d : ℕ) :
    MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ :=
  cut fun i => w i = d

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
    simp [pderiv_X, hji]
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
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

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

theorem map_cut (J : I → Prop) [DecidablePred J]
    (F : MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ)
    (hF : ∀ i, ¬ J i → F (X i) = X i) (p : MvPolynomial I ℂ) :
    F (cut J p) = cut J p := by
  have H : F.comp (cut J) = cut J := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : J i <;> simp [AlgHom.comp_apply, hi, hF]
  exact DFunLike.congr_fun H p

noncomputable def shMap (J : I → Prop) [DecidablePred J] (b : I → MvPolynomial I ℂ) :
    MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ :=
  aeval fun i => if J i then X i + cut J (b i) else X i

theorem shMap_X (J : I → Prop) [DecidablePred J] (b : I → MvPolynomial I ℂ) (i : I) :
    shMap J b (X i) = if J i then X i + cut J (b i) else X i := aeval_X _ _

theorem shMap_cut (J : I → Prop) [DecidablePred J] (b : I → MvPolynomial I ℂ)
    (p : MvPolynomial I ℂ) : shMap J b (cut J p) = cut J p :=
  map_cut J (shMap J b) (fun i hi => by simp [shMap_X, hi]) p

noncomputable def shear (J : I → Prop) [DecidablePred J] (b : I → MvPolynomial I ℂ) :
    MvPolynomial I ℂ ≃ₐ[ℂ] MvPolynomial I ℂ :=
  AlgEquiv.ofAlgHom (shMap J b) (shMap J (fun i => -b i)) (by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : J i <;>
      simp [AlgHom.comp_apply, shMap_X, hi, shMap_cut, add_assoc]) (by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : J i <;>
      simp [AlgHom.comp_apply, shMap_X, hi, shMap_cut, add_assoc])

@[simp] theorem shear_X (J : I → Prop) [DecidablePred J] (b : I → MvPolynomial I ℂ) (i : I) :
    shear J b (X i) = if J i then X i + cut J (b i) else X i := shMap_X J b i

theorem cancellation_of_homogeneous_spare {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (w : Fin (n+1) → ℕ) (d : ℕ) (hd : 0 < d)
    (hw : ∀ u ∈ (e Polynomial.X).support, (u.sum fun i m => m * w i) = d)
    (t : Fin (n+1)) (ht0 : w t ≠ 0) (htd : w t ≠ d) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let B0 := MvPolynomial {j // w j = 0} ℂ
  let P0 := MvPolynomial (Fin (n+1)) ℂ
  let r : B0 →ₐ[ℂ] P0 := rename Subtype.val
  let J := fun i => w i = d
  let T := fun i => i = t
  letI : DecidablePred J := fun i => Nat.decEq (w i) d
  let s := Finset.univ.filter J
  let p := e Polynomial.X
  let a := fun i => origin w (pderiv i p)
  let f : P0 := ∑ i ∈ s, r (a i) * X i
  let h := cut J p
  obtain ⟨splitP, b, hb⟩ := homogeneous_slice_certificate e w d hd hw
  have hp : p = h + f := splitP
  change (∑ i ∈ s, b i * a i) = 1 at hb
  have hrow : (∑ i ∈ s, r (a i) * r (b i)) = 1 := by
    calc
      _ = r (∑ i ∈ s, b i * a i) := by
        simp only [map_sum, map_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = 1 := by rw [hb, map_one]
  have aux (F : P0 →ₐ[ℂ] P0) (hf : ∀ i, w i = 0 → F (X i) = X i) (g : B0) :
      F (r g) = r g := by
    have H : F.comp r = r := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, r, rename_X]
      exact hf j.val j.property
    exact DFunLike.congr_fun H g
  have tj : ¬ J t := htd
  have jz (i) (hi : w i = 0) : ¬ J i := by change w i ≠ d; omega
  have tz (i) (hi : w i = 0) : ¬ T i := by rintro rfl; exact ht0 hi
  have cbT (g : B0) : cut T (r g) = r g :=
    aux (cut T) (fun i hi => by simp [tz i hi]) g
  have cbJ (g : B0) : cut J (r g) = r g :=
    aux (cut J) (fun i hi => by simp [jz i hi]) g
  have cf : cut T f = f := by
    dsimp only [f]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hj : J i := (Finset.mem_filter.mp hi).2
    have ht : ¬ T i := by rintro rfl; exact tj hj
    simp [cbT, ht]
  have ch : cut J h = h :=
    map_cut J (cut J) (fun i hi => by simp [hi]) p
  let U := shear T (fun _ => f)
  let V := shear J (fun i => r (b i) * (h - X t))
  have Ux : U (X t) = X t + f := by
    change shear T _ (X t) = _
    rw [shear_X, if_pos (show T t from rfl), cf]
  have Vx : V (X t) = X t := by simp [V, tj]
  have Vb (g : B0) : V (r g) = r g :=
    aux V.toAlgHom (fun i hi => by change V (X i) = X i; simp [V, jz i hi]) g
  have Vy (i) (hi : J i) : V (X i) = X i + r (b i) * (h - X t) := by
    simp [V, hi, cbJ, ch, tj]
  have Vf : V f = f + (h - X t) := by
    dsimp only [f]
    rw [map_sum]
    calc
      _ = ∑ i ∈ s, (r (a i) * X i + (r (a i) * r (b i)) * (h - X t)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_mul, Vb, Vy i ((Finset.mem_filter.mp hi).2), mul_add, mul_assoc]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrow, one_mul]
  let E := U.trans V
  have HE : E (X t) = e Polynomial.X := by
    change V (U (X t)) = p
    rw [Ux, map_add, Vx, Vf]
    exact (by abel : X t + (f + (h - X t)) = h + f).trans hp.symm
  have HX : (e.trans E.symm) Polynomial.X = X t := by
    change E.symm (e Polynomial.X) = X t
    rw [← HE, E.symm_apply_apply]
  apply cancellation_of_quadratic_slice n A (e.trans E.symm)
  rw [HX]
  simp

end GradedJet
```
