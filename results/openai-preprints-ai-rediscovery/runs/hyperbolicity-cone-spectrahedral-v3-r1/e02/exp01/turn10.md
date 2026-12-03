```lean
theorem split_sq_sum {ι : Type} [Fintype ι] (a : ι → ℝ) {m : ℝ}
    (hm : 0 < m) (hn : (Fintype.card ι : ℝ) ≤ m) :
    (∑ i, a i) ^ 2 ≤ m * ∑ i, (a i) ^ 2 := by
  classical
  let u := (∑ i, a i) / m
  have hu : u * m = ∑ i, a i := div_mul_cancel₀ _ hm.ne'
  have hv : 0 ≤ ∑ i, ((a i) ^ 2 - a i * (2 * u) + u ^ 2) :=
    Finset.sum_nonneg fun i _ => by nlinarith only [sq_nonneg (a i - u)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hu] at hv
  have hv' : u ^ 2 * m ≤ ∑ i, (a i) ^ 2 := by
    nlinarith only [hv, mul_le_mul_of_nonneg_right hn (sq_nonneg u)]
  calc
    _ = (u * m) ^ 2 := by rw [hu]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hv' hm.le]

theorem split_normSq_sum {ι : Type} [Fintype ι] (b : ι → ℂ) {m : ℝ}
    (hm : 0 < m) (hn : (Fintype.card ι : ℝ) ≤ m) :
    Complex.normSq (∑ i, b i) ≤ m * ∑ i, Complex.normSq (b i) := by
  classical
  have hr : (∑ i, b i).re = ∑ i, (b i).re := by simp
  have hi : (∑ i, b i).im = ∑ i, (b i).im := by simp
  rw [Complex.normSq_apply, hr, hi]
  simp only [Complex.normSq_apply, ← sq, Finset.sum_add_distrib, mul_add]
  exact add_le_add (split_sq_sum (fun i => (b i).re) hm hn)
    (split_sq_sum (fun i => (b i).im) hm hn)

theorem split_reciprocal_bound (z a : ℂ) (ha : a.im ≤ 0) :
    z.im * Complex.normSq (z - a)⁻¹ ≤ -((z - a)⁻¹).im := by
  have h : z.im ≤ (z - a).im := by rw [Complex.sub_im]; linarith
  have hh := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Complex.normSq_nonneg (z - a)))
  simpa [Complex.inv_im, Complex.normSq_inv, div_eq_mul_inv, ← neg_mul] using hh

theorem split_log_sum_ne {ι : Type} [Fintype ι] (a : ι → ℂ)
    (ha : ∀ i, (a i).im ≤ 0) {m : ℝ} (hm : 0 < m)
    (hn : (Fintype.card ι : ℝ) ≤ m) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    (m : ℂ) + (w - z) * (∑ i, (z - a i)⁻¹) ≠ 0 := by
  classical
  let b := fun i => (z - a i)⁻¹
  let S := ∑ i, b i
  change (m : ℂ) + (w - z) * S ≠ 0
  have hsum : z.im * ∑ i, Complex.normSq (b i) ≤ -S.im := by
    simp only [S, Complex.im_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => split_reciprocal_bound z (a i) (ha i)
  have hbound : z.im * Complex.normSq S ≤ m * -S.im := by
    nlinarith only [mul_le_mul_of_nonneg_left (split_normSq_sum b hm hn) hz.le,
      mul_le_mul_of_nonneg_left hsum hm.le]
  intro he
  by_cases hS : S = 0
  · simpa [hS, hm.ne'] using he
  have hsolve : w = z - (m : ℂ) / S := by
    field_simp [hS]
    linear_combination he
  have hle := (le_div_iff₀ (Complex.normSq_pos.mpr hS)).2 hbound
  rw [hsolve, Complex.sub_im] at hw
  have hd : ((m : ℂ) / S).im = m * -S.im / Complex.normSq S := by
    simp [div_eq_mul_inv, Complex.inv_im, mul_assoc]
  rw [hd] at hw
  linarith

theorem split_list_derivative (l : List ℂ) (z : ℂ) (h : ∀ a ∈ l, z ≠ a) :
    let q : Polynomial ℂ := (l.map (fun a => Polynomial.X - Polynomial.C a)).prod
    q.derivative.eval z = q.eval z * (l.map (fun a => (z - a)⁻¹)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hne := sub_ne_zero.mpr (h a (by simp))
    have hr := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    dsimp only at hr ⊢
    simp [Polynomial.derivative_mul, hr] <;> field_simp [hne]

theorem split_root_list (q : Polynomial ℂ)
    (hq : ∀ u : ℂ, 0 < u.im → q.eval u ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → ℂ), n = q.natDegree ∧ (∀ i, (a i).im ≤ 0) ∧
      ∀ z : ℂ, 0 < z.im →
        q.derivative.eval z = q.eval z * ∑ i, (z - a i)⁻¹ := by
  classical
  let l := q.roots.toList
  have hq0 : q ≠ 0 := by
    intro he
    exact hq Complex.I (by simp) (by simp [he])
  have him (b : ℂ) (hb : b ∈ l) : b.im ≤ 0 := by
    by_contra! h
    exact hq b h ((Polynomial.mem_roots hq0).mp (by simpa [l] using hb))
  refine ⟨l.length, l.get, ?_, fun i => him _ (List.get_mem _ _), ?_⟩
  · simpa [l] using (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  intro z hz
  let r : Polynomial ℂ := (l.map (fun b => Polynomial.X - Polynomial.C b)).prod
  have hf : q = Polynomial.C q.leadingCoeff * r := by
    convert (IsAlgClosed.splits q).eq_prod_roots using 2 <;> simp [r, l]
  have hr : r.derivative.eval z = r.eval z * (l.map (fun b => (z - b)⁻¹)).sum :=
    split_list_derivative l z (by
      intro b hb he
      exact (not_lt_of_ge (him b hb)) (he ▸ hz))
  have hs : (l.map (fun b => (z - b)⁻¹)).sum = ∑ i, (z - l.get i)⁻¹ := by
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  calc
    q.derivative.eval z = q.leadingCoeff * r.derivative.eval z := by
      conv_lhs => rw [hf]
      simp [Polynomial.derivative_mul]
    _ = (Polynomial.C q.leadingCoeff * r).eval z * ∑ i, (z - l.get i)⁻¹ := by
      simp only [hr, hs, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
    _ = _ := by rw [← hf]

theorem split_eval_ne_zero (q : Polynomial ℂ) (m : ℕ) (hm : 0 < m)
    (hn : q.natDegree ≤ m) (hq : ∀ u : ℂ, 0 < u.im → q.eval u ≠ 0)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    q.eval z + (w - z) * q.derivative.eval z / (m : ℂ) ≠ 0 := by
  obtain ⟨n, a, hn', ha, hd⟩ := split_root_list q hq
  have hcard : (Fintype.card (Fin n) : ℝ) ≤ (m : ℝ) := by
    rw [Fintype.card_fin, hn']
    exact_mod_cast hn
  have hs := split_log_sum_ne a ha (m := (m : ℝ)) (by exact_mod_cast hm) hcard z w hz hw
  push_cast at hs
  rw [hd z hz]
  intro h
  apply mul_ne_zero (hq z hz) hs
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he := congrArg (fun c : ℂ => c * (m : ℂ)) h
  simp only [add_mul, div_mul_cancel₀ _ hm', zero_mul] at he
  linear_combination he

noncomputable def splitSlice {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ) :
    MvPolynomial ι ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun j => if j = i then Polynomial.X else Polynomial.C (v j))

theorem splitSlice_degree {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) : (splitSlice i v p).natDegree ≤ p.degreeOf i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  change Polynomial.natDegree (MvPolynomial.eval₂ _ _ _) ≤ _
  rw [MvPolynomial.eval₂_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [RingHom.comp_apply, Polynomial.natDegree_C, zero_add, Finsupp.prod]
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ j ∈ s.support, if j = i then s i else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = i
      · simp [hj]
      · simp only [if_neg hj, ← Polynomial.C_pow, Polynomial.natDegree_C, le_refl]
    _ ≤ s i := by by_cases hi : s i = 0 <;> simp [hi]
    _ ≤ _ := MvPolynomial.le_degreeOf_of_mem_support i hs

theorem splitSlice_eval {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) (z : ℂ) :
    (splitSlice i v p).eval z =
      MvPolynomial.eval₂Hom Complex.ofRealHom (Function.update v i z) p := by
  induction p using MvPolynomial.induction_on
  · simp [splitSlice]
  · rename_i p q hp hq
    simp only [map_add, Polynomial.eval_add, hp, hq]
  · rename_i p j hp
    simp only [map_mul, Polynomial.eval_mul, hp]
    congr 1
    by_cases h : j = i <;> simp [splitSlice, h, Function.update]

theorem splitSlice_pderiv {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) :
    splitSlice i v (MvPolynomial.pderiv i p) = (splitSlice i v p).derivative := by
  induction p using MvPolynomial.induction_on
  · simp [splitSlice]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p j hp
    have hX : splitSlice i v (MvPolynomial.pderiv i (MvPolynomial.X j)) =
        (splitSlice i v (MvPolynomial.X j)).derivative := by
      by_cases h : j = i
      · subst j
        simp [splitSlice, MvPolynomial.pderiv_X]
      · simp [splitSlice, MvPolynomial.pderiv_X, h, Ne.symm h]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hX,
      Polynomial.derivative_mul] <;> ring

noncomputable def splitLift {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) : MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some p +
    MvPolynomial.C (m : ℝ)⁻¹ * (MvPolynomial.X none - MvPolynomial.X (some i)) *
      MvPolynomial.rename some (MvPolynomial.pderiv i p)

theorem splitLift_eval {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) (v : Option ι → ℂ) :
    MvPolynomial.eval₂Hom Complex.ofRealHom v (splitLift i m p) =
      let q := splitSlice i (v ∘ some) p
      q.eval (v (some i)) + (v none - v (some i)) * q.derivative.eval (v (some i)) / (m : ℂ) := by
  have he (f : MvPolynomial ι ℝ) :
      MvPolynomial.eval₂Hom Complex.ofRealHom v (MvPolynomial.rename some f) =
        MvPolynomial.eval₂Hom Complex.ofRealHom (v ∘ some) f := by
    change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ _ _ _
    rw [MvPolynomial.eval₂_rename]
  have hs (f : MvPolynomial ι ℝ) :
      (splitSlice i (v ∘ some) f).eval (v (some i)) =
        MvPolynomial.eval₂Hom Complex.ofRealHom (v ∘ some) f := by
    rw [splitSlice_eval]
    have hu : Function.update (v ∘ some) i (v (some i)) = v ∘ some := by
      ext j
      by_cases h : j = i <;> simp [h, Function.update]
    rw [hu]
  dsimp only
  rw [← splitSlice_pderiv, hs, hs]
  simp only [splitLift, map_add, map_mul, map_sub, he]
  simp [div_eq_mul_inv] <;> ring

def splitStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ v : ι → ℂ, (∀ j, 0 < (v j).im) → MvPolynomial.eval₂Hom Complex.ofRealHom v p ≠ 0

theorem splitLift_stable {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) (hp : splitStable p) (hm : 0 < m) (hd : p.degreeOf i ≤ m) :
    splitStable (splitLift i m p) := by
  intro v hv
  rw [splitLift_eval]
  apply split_eval_ne_zero _ m hm ((splitSlice_degree i (v ∘ some) p).trans hd) _ _ _
    (hv (some i)) (hv none)
  intro z hz
  rw [splitSlice_eval]
  apply hp
  intro j
  by_cases h : j = i
  · simpa [h, Function.update] using hz
  · simpa [h, Function.update] using hv (some j)

#check Finsupp.mapDomain_apply
#check Finsupp.degree
#check Finsupp.weight
```

