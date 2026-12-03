```lean
open MvPolynomial
open Finset.HasAntidiagonal

inductive LiftOp (V : Type) (t : ℕ) where
  | var (v : V)
  | scalar
  | add (a b : Fin t)
  | mul (a b : Fin t)

def predGate {s : ℕ} (t : Fin s) (i : Fin t.val) : Fin s :=
  ⟨i.val, i.isLt.trans t.isLt⟩

def LiftOp.Realizes {F V : Type} [CommSemiring F] {t : ℕ}
    (o : LiftOp V t) (h : Fin t → MvPolynomial V F) (p : MvPolynomial V F) : Prop :=
  match o with
  | .var v => p = X v
  | .scalar => ∃ c, p = C c
  | .add a b => p = h a + h b
  | .mul a b => p = h a * h b

theorem extract_liftOps {F V : Type} [CommSemiring F] {p : MvPolynomial V F}
    {s : ℕ} (hp : Computes p s) :
    ∃ (l : Fin s → MvPolynomial V F) (o : ∀ t : Fin s, LiftOp V t.val) (k : Fin s),
      (∀ t, (o t).Realizes (fun a => l (predGate t a)) (l t)) ∧ l k = p := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let L : Fin s → MvPolynomial V F := fun t => l t.val
  have hex (t : Fin s) : ∃ o : LiftOp V t.val, o.Realizes (fun a => L (predGate t a)) (L t) := by
    rcases hl t.val t.isLt with ⟨v, h⟩ | ⟨c, h⟩ | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
    · exact ⟨.var v, h⟩
    · exact ⟨.scalar, c, h⟩
    · exact ⟨.add ⟨a, ha⟩ ⟨b, hb⟩, h⟩
    · exact ⟨.mul ⟨a, ha⟩ ⟨b, hb⟩, h⟩
  exact ⟨L, fun t => (hex t).choose, ⟨k, hk⟩, fun t => (hex t).choose_spec, hout⟩

noncomputable def LiftOp.positive {k V W : Type} [CommSemiring k] {t : ℕ}
    (o : LiftOp V t) (x : V → W) (h : Fin t → ℕ → MvPolynomial W k)
    (j : ℕ) : MvPolynomial W k :=
  match o with
  | .var v => if j = 1 then X (x v) else 0
  | .scalar => 0
  | .add a b => h a j + h b j
  | .mul a b => ∑ ab ∈ antidiagonal j, h a ab.1 * h b ab.2

noncomputable def liftLayer {k V W : Type} [CommSemiring k] {s : ℕ}
    (o : ∀ t : Fin s, LiftOp V t.val) (x : V → W) (z : Fin s → W)
    (t : Fin s) (j : ℕ) : MvPolynomial W k :=
  if j = 0 then X (z t)
  else (o t).positive x (fun i a => liftLayer o x z (predGate t i) a) j
termination_by t.val
decreasing_by exact i.isLt

theorem layer_pair_budget (t j a b : ℕ) (hj : 0 < j) (hab : a + b = j) :
    (if a = 0 then 1 else t*a) + (if b = 0 then 1 else t*b) ≤ (t+1)*j := by
  subst j
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  split_ifs <;> omega

theorem liftLayer_degree {k V W : Type} [CommSemiring k] [Nontrivial k] {s : ℕ}
    (o : ∀ t : Fin s, LiftOp V t.val) (x : V → W) (z : Fin s → W)
    (t : Fin s) (j : ℕ) :
    (liftLayer (k := k) o x z t j).totalDegree ≤
      if j = 0 then 1 else (t.val+1)*j := by
  rw [liftLayer]
  split_ifs with hj
  · simp
  have ih (a : Fin t.val) (b : ℕ) :
      (liftLayer (k := k) o x z (predGate t a) b).totalDegree ≤
        if b = 0 then 1 else t.val*b := by
    refine (liftLayer_degree o x z (predGate t a) b).trans ?_
    split_ifs
    · rfl
    · exact Nat.mul_le_mul_right _ a.isLt
  have ht : t.val*j ≤ (t.val+1)*j := Nat.mul_le_mul_right _ (Nat.le_succ _)
  cases o t with
  | var v =>
    simp only [LiftOp.positive]
    split_ifs with h
    · subst j
      simp
    · simp
  | scalar => simp [LiftOp.positive]
  | add a b =>
    apply (totalDegree_add _ _).trans
    exact max_le ((by simpa [hj] using ih a j : _ ≤ t.val*j).trans ht)
      ((by simpa [hj] using ih b j : _ ≤ t.val*j).trans ht)
  | mul a b =>
    apply totalDegree_finsetSum_le
    intro ab hab
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (ih a ab.1) (ih b ab.2)).trans
      (layer_pair_budget _ _ _ _ (Nat.pos_of_ne_zero hj) (by simpa using hab)))
termination_by t.val
decreasing_by exact a.isLt

noncomputable def degreeMarker {F V : Type} [CommSemiring F] :
    MvPolynomial V F →ₐ[F] Polynomial (MvPolynomial V F) :=
  aeval (fun v => Polynomial.C (X v) * Polynomial.X)

@[simp] theorem degreeMarker_X {F V : Type} [CommSemiring F] (v : V) :
    degreeMarker (X v : MvPolynomial V F) = Polynomial.C (X v) * Polynomial.X :=
  aeval_X _ _

@[simp] theorem degreeMarker_C {F V : Type} [CommSemiring F] (c : F) :
    degreeMarker (C c : MvPolynomial V F) = Polynomial.C (C c) := by
  rw [degreeMarker, aeval_C]
  rfl

theorem degreeMarker_zero {F V : Type} [CommSemiring F] (p : MvPolynomial V F) :
    (degreeMarker p).coeff 0 = C (constantCoeff p) := by
  induction p using MvPolynomial.induction_on <;> simp_all [Polynomial.coeff_mul]

theorem degreeMarker_eval_one {F V : Type} [CommSemiring F] (p : MvPolynomial V F) :
    (degreeMarker p).eval 1 = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem degreeMarker_bound {F V : Type} [CommSemiring F] [Nontrivial F] (p : MvPolynomial V F) :
    (degreeMarker p).natDegree ≤ p.totalDegree := by
  classical
  calc
    (degreeMarker p).natDegree =
        (∑ d ∈ p.support, degreeMarker (monomial d (p.coeff d))).natDegree := by
      rw [← map_sum, ← p.as_sum]
    _ ≤ p.totalDegree := Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => by
      rw [degreeMarker, aeval_monomial]
      change (Polynomial.C (C (p.coeff d)) * _).natDegree ≤ _
      refine le_trans (by apply Polynomial.natDegree_mul_le) ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine le_trans ?_ (le_totalDegree hd)
      change (∏ v ∈ d.support, (Polynomial.C (X v : MvPolynomial V F) * Polynomial.X) ^ d v).natDegree ≤
        ∑ v ∈ d.support, d v
      refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum ?_)
      intro v _
      refine le_trans (by apply Polynomial.natDegree_pow_le) ?_
      calc
        _ ≤ d v * 1 := Nat.mul_le_mul_left _ (le_trans (by apply Polynomial.natDegree_mul_le) (by simp))
        _ = _ := Nat.mul_one _

theorem degreeMarker_recover {F V : Type} [CommSemiring F] [Nontrivial F]
    (p : MvPolynomial V F) {d : ℕ} (hd : p.totalDegree ≤ d) :
    ∑ j ∈ Finset.range (d+1), (degreeMarker p).coeff j = p := by
  calc
    _ = ∑ j ∈ Finset.range ((degreeMarker p).natDegree+1), (degreeMarker p).coeff j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ((degreeMarker_bound p).trans hd)))
      intro i _ hi
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp only [Finset.mem_range] at hi
      omega
    _ = (degreeMarker p).eval 1 := by simp [Polynomial.eval_eq_sum_range]
    _ = p := degreeMarker_eval_one p

noncomputable def liftSpecialize {k F V : Type} [CommSemiring k] [CommSemiring F]
    (φ : k →+* F) {s : ℕ} (l : Fin s → MvPolynomial V F) :
    MvPolynomial (V ⊕ Fin s) k →+* MvPolynomial V F :=
  eval₂Hom (C.comp φ) (Sum.elim X fun t => C (constantCoeff (l t)))

theorem liftLayer_specialize {k F V : Type} [CommSemiring k] [CommSemiring F]
    (φ : k →+* F) {s : ℕ} (o : ∀ t : Fin s, LiftOp V t.val)
    (l : Fin s → MvPolynomial V F)
    (ho : ∀ t, (o t).Realizes (fun a => l (predGate t a)) (l t))
    (t : Fin s) (j : ℕ) :
    liftSpecialize φ l (liftLayer o Sum.inl Sum.inr t j) = (degreeMarker (l t)).coeff j := by
  rw [liftLayer]
  split_ifs with hj
  · subst j
    simp [liftSpecialize, degreeMarker_zero]
  have ih (a : Fin t.val) (b : ℕ) := liftLayer_specialize φ o l ho (predGate t a) b
  have hg := ho t
  cases he : o t with
  | var v =>
    rw [he] at hg
    change l t = X v at hg
    rw [hg, degreeMarker_X]
    simp only [LiftOp.positive]
    split_ifs with h <;> simp_all [liftSpecialize, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  | scalar =>
    rw [he] at hg
    obtain ⟨c, hc⟩ := hg
    simp [LiftOp.positive, hc, Polynomial.coeff_C, hj]
  | add a b =>
    rw [he] at hg
    change l t = l (predGate t a) + l (predGate t b) at hg
    simp only [LiftOp.positive, hg, map_add, Polynomial.coeff_add, ih]
  | mul a b =>
    rw [he] at hg
    change l t = l (predGate t a) * l (predGate t b) at hg
    simp only [LiftOp.positive, hg, map_mul, Polynomial.coeff_mul, map_sum, ih]
termination_by t.val
decreasing_by exact a.isLt
```
