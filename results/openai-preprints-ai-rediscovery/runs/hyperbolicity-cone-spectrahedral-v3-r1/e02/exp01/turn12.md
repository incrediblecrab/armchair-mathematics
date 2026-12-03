```lean
noncomputable def splitLift {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) : MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some p +
    MvPolynomial.C (m : ℝ)⁻¹ * (MvPolynomial.X none - MvPolynomial.X (some i)) *
      MvPolynomial.rename some (MvPolynomial.pderiv i p)

theorem splitLift_diag {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) :
    MvPolynomial.rename (fun o : Option ι => o.elim i id) (splitLift i m p) = p := by
  simp [splitLift, MvPolynomial.rename_rename, Function.comp_def]
  exact MvPolynomial.rename_id_apply p

theorem splitLift_expansion {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) :
    splitLift i m p = ∑ s ∈ p.support, splitLift i m (MvPolynomial.monomial s (p.coeff s)) := by
  conv_lhs => rw [p.as_sum]
  simp only [splitLift, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

open MvPolynomial in
theorem splitLift_monomial {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (s : ι →₀ ℕ) (a : ℝ) :
    let c := (m : ℝ)⁻¹ * (a * (s i : ℝ))
    splitLift i m (monomial s a) =
      monomial (s.mapDomain some) (a - c) +
      monomial (Finsupp.single none 1 + (s - Finsupp.single i 1).mapDomain some) c := by
  dsimp only
  simp only [splitLift, pderiv_monomial, rename_monomial, mul_assoc, sub_mul, X,
    monomial_mul, one_mul, mul_sub, C_mul_monomial]
  by_cases hk : s i = 0
  · simp [hk]
  have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (by omega)
  have he : Finsupp.single (some i) 1 + (s - Finsupp.single i 1).mapDomain some =
      s.mapDomain some := by
    calc
      _ = (Finsupp.single i 1 + (s - Finsupp.single i 1)).mapDomain some := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      _ = _ := by rw [add_tsub_cancel_of_le hle]
  rw [he, map_sub]
  abel

def splitBudget {ι : Type} [DecidableEq ι] (i : ι) (d : ι → ℕ) : Option ι → ℕ
  | none => 1
  | some j => if j = i then d i - 1 else d j

theorem split_monomial_degree {σ : Type} (s : σ →₀ ℕ) (a : ℝ) (j : σ) :
    ((MvPolynomial.monomial s a).degreeOf j) ≤ s j := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro t ht
  exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)) ▸ le_rfl

theorem split_some_exp {ι : Type} (s : ι →₀ ℕ) (k : ι) :
    s.mapDomain some (some k) = s k := by
  let f : ι ↪ Option ι := ⟨some, Option.some_injective ι⟩
  change s.mapDomain f (f k) = s k
  rw [← Finsupp.embDomain_eq_mapDomain]
  simp

theorem split_none_exp {ι : Type} (s : ι →₀ ℕ) :
    s.mapDomain some none = 0 := Finsupp.mapDomain_notin_range _ _ (by simp)

open MvPolynomial in
theorem splitLift_degree {ι : Type} [DecidableEq ι] (i : ι) (d : ι → ℕ)
    (p : MvPolynomial ι ℝ) (hd : ∀ j, p.degreeOf j ≤ d j) (hi : 0 < d i) (j : Option ι) :
    (splitLift i (d i) p).degreeOf j ≤ splitBudget i d j := by
  classical
  rw [splitLift_expansion]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro s hs
  have h (k : ι) : s k ≤ d k := (le_degreeOf_of_mem_support k hs).trans (hd k)
  rw [splitLift_monomial]
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · by_cases he : s i = d i
    · have hne : (d i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
      have hz : p.coeff s - (d i : ℝ)⁻¹ * (p.coeff s * (s i : ℝ)) = 0 := by
        rw [he]
        field_simp [hne] <;> ring
      simp [hz]
    · apply (split_monomial_degree _ _ _).trans
      cases j with
      | none => rw [split_none_exp]; exact Nat.zero_le _
      | some k =>
        rw [split_some_exp]
        by_cases hk : k = i
        · subst k
          have hlt : s i < d i := lt_of_le_of_ne (h i) he
          simpa [splitBudget] using (show s i ≤ d i - 1 by omega)
        · simpa [splitBudget, hk] using h k
  · apply (split_monomial_degree _ _ _).trans
    cases j with
    | none => simp [splitBudget, split_none_exp]
    | some k =>
      by_cases hk : k = i
      · subst k
        simpa [splitBudget, Finsupp.tsub_apply, split_some_exp] using Nat.sub_le_sub_right (h i) 1
      · simpa [splitBudget, hk, Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hk,
          split_some_exp] using h k

theorem split_degree_weight {ι : Type} (s : ι →₀ ℕ) :
    Finsupp.degree s = Finsupp.weight (1 : ι → ℕ) s := by
  first
  | simpa [Finsupp.degree_apply, Finsupp.weight_apply]
  | induction s using Finsupp.induction <;> simp_all [map_add, Finsupp.degree_single,
      Finsupp.weight_single]

open MvPolynomial in
theorem splitLift_homogeneous {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    {p : MvPolynomial ι ℝ} {D : ℕ} (hp : p.IsHomogeneous D) :
    (splitLift i m p).IsHomogeneous D := by
  classical
  rw [splitLift_expansion]
  apply IsHomogeneous.sum
  intro s hs
  have hdeg : Finsupp.degree s = D := (split_degree_weight s).trans (hp (mem_support_iff.mp hs))
  rw [splitLift_monomial]
  apply IsHomogeneous.add
  · exact isHomogeneous_monomial _ ((Finsupp.degree_mapDomain _ _).trans hdeg)
  · by_cases hi : s i = 0
    · simp [hi, isHomogeneous_zero]
    · apply isHomogeneous_monomial
      have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (by omega)
      have hd := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
      simpa only [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain] using hd.trans hdeg

theorem splitBudget_decrease {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (d : ι → ℕ)
    (hi : 1 < d i) :
    (∑ j, (splitBudget i d j - 1)) < ∑ j, (d j - 1) := by
  rw [Fintype.sum_option]
  simp only [splitBudget, Nat.sub_self, zero_add]
  apply Finset.sum_lt_sum
  · intro j hj
    by_cases h : j = i <;> simp [h]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp
    omega

def splitStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ v : ι → ℂ, (∀ j, 0 < (v j).im) → MvPolynomial.eval₂Hom Complex.ofRealHom v p ≠ 0

theorem split_iter_aux
    (step : ∀ {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ) (p : MvPolynomial ι ℝ),
      splitStable p → 0 < m → p.degreeOf i ≤ m → splitStable (splitLift i m p))
    (D n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (d : ι → ℕ),
      splitStable p → p.IsHomogeneous D → (∀ j, p.degreeOf j ≤ d j) →
      (∑ j, (d j - 1)) = n →
      ∃ (J : Type) (_ : Fintype J) (f : J → ι) (Q : MvPolynomial J ℝ),
        MvPolynomial.rename f Q = p ∧ splitStable Q ∧ Q.IsHomogeneous D ∧
        ∀ j, Q.degreeOf j ≤ 1 := by
  classical
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro ι _ p d hs hh hd hn
  by_cases hb : ∀ j, d j ≤ 1
  · exact ⟨ι, inferInstance, id, p, MvPolynomial.rename_id_apply _, hs, hh,
      fun j => (hd j).trans (hb j)⟩
  push_neg at hb
  obtain ⟨i, hi⟩ := hb
  have hm : 0 < d i := by omega
  let d' := splitBudget i d
  let q := splitLift i (d i) p
  have hlt : (∑ j, (d' j - 1)) < n := by
    rw [← hn]
    exact splitBudget_decrease i d hi
  obtain ⟨J, instJ, f, Q, hQ, hS, hH, hD⟩ :=
    ih _ hlt (Option ι) q d' (step i _ p hs hm (hd i)) (splitLift_homogeneous i _ hh)
      (splitLift_degree i d p hd hm) rfl
  refine ⟨J, instJ, (fun o : Option ι => o.elim i id) ∘ f, Q, ?_, hS, hH, hD⟩
  rw [← MvPolynomial.rename_rename, hQ]
  exact splitLift_diag i _ p

noncomputable def splitSlice {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ) :
    MvPolynomial ι ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun j => if j = i then Polynomial.X else Polynomial.C (v j))

theorem splitSlice_eval {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) (z : ℂ) :
    (splitSlice i v p).eval z =
      MvPolynomial.eval₂Hom Complex.ofRealHom (Function.update v i z) p := by
  induction p using MvPolynomial.induction_on
  · simp [splitSlice]
  · rename_i p q hp hq
    simp only [map_add, Polynomial.eval_add, hp, hq]
  · rename_i p j hp
    have hX : (splitSlice i v (MvPolynomial.X j)).eval z =
        MvPolynomial.eval₂Hom Complex.ofRealHom (Function.update v i z) (MvPolynomial.X j) := by
      by_cases h : j = i
      · subst j
        simp [splitSlice]
      · simp [splitSlice, h, Function.update]
    simp only [map_mul, Polynomial.eval_mul, hp, hX]
```
