import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


-- from e01/library/l00
theorem computes_rename {R V W : Type} [CommSemiring R] (h : V → W)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (rename h p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => rename h (l i), ?_, k, hk, congrArg (rename h) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · exact Or.inl ⟨h v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))

-- from e01/library/l01
theorem eval_rename_inl_zero {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0))
      (rename (Sum.inl : V → V ⊕ Fin 0) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

-- from e01/library/l02
theorem eval_zero_as_rename {R V : Type} [CommSemiring R]
    (q : MvPolynomial (V ⊕ Fin 0) R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) q =
      rename (Sum.elim id Fin.elim0 : V ⊕ Fin 0 → V) q := by
  induction q using MvPolynomial.induction_on <;> simp_all
  case mul_X p v ih =>
    cases v with
    | inl j => rfl
    | inr i => exact Fin.elim0 i

-- from e01/library/l03
theorem vp_iff_zero_witness {F : Type} [CommSemiring F] (f : Family F) :
    f ∈ VP F ↔ ∃ g : ∀ n, MvPolynomial (f.vars n ⊕ Fin 0) F,
      ({ vars := fun n => f.vars n ⊕ Fin 0, poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = ∑ e : Fin 0 → Bool,
          aeval (Sum.elim X fun i => if e i then 1 else 0) (g n) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun n => rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n), ?_, ?_⟩
    · refine ⟨a, fun n => ?_⟩
      obtain ⟨hv, hd, hs⟩ := ha n
      refine ⟨?_, ?_, computes_rename _ hs⟩
      · simpa using hv
      · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
    · intro n
      simp only [eval_rename_inl_zero, Fintype.sum_unique]
  · rintro ⟨g, ⟨a, ha⟩, he⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    have hn := he n
    simp only [eval_zero_as_rename, Fintype.sum_unique] at hn
    rw [hn]
    refine ⟨?_, ?_, computes_rename _ hs⟩
    · simpa using hv
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd

-- from e01/library/l04
theorem vp_subset_vnp (F : Type) [CommSemiring F] : VP F ⊆ VNP F := by
  intro f hf
  obtain ⟨g, hg, he⟩ := (vp_iff_zero_witness f).mp hf
  exact ⟨fun _ => 0, g, hg, he⟩

-- from e01/library/l05
theorem notP_iff_field_eq : ¬ P ↔ ∃ (F : Type) (_ : Field F), VP F = VNP F := by
  classical
  simp only [P, Classical.not_forall]
  constructor
  · rintro ⟨F, inst, hn⟩
    let : Field F := inst
    refine ⟨F, inst, Set.Subset.antisymm (vp_subset_vnp F) ?_⟩
    by_contra h
    exact hn ⟨vp_subset_vnp F, h⟩
  · rintro ⟨F, inst, he⟩
    let : Field F := inst
    refine ⟨F, inst, ?_⟩
    rw [he]
    exact fun h => h.2 (fun _ hx => hx)

-- from e01/library/l06
noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

-- from e01/library/l07
theorem plugBits_monomial_falseAt {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (i : Fin r) (hi : d (.inr i) ≠ 0) (he : e i = false) :
    plugBits e (monomial d c) = 0 := by
  classical
  unfold plugBits
  rw [aeval_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
  simp [he, hi]

-- from e01/library/l08
theorem sum_plugBits_monomial {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) :
    (∑ e : Fin r → Bool, plugBits e (monomial d c)) =
      if ∀ i, d (.inr i) ≠ 0 then plugBits (fun _ => true) (monomial d c) else 0 := by
  classical
  by_cases hd : ∀ i, d (.inr i) ≠ 0
  · rw [if_pos hd]
    apply Finset.sum_eq_single (fun _ => true)
    · intro e _ he
      by_cases h : ∀ i, e i = true
      · exact (he (funext h)).elim
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact plugBits_monomial_falseAt d c e i (hd i) (by cases h' : e i <;> simp_all)
    · simp
  · rw [if_neg hd]
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    let flip (e : Fin r → Bool) := Function.update e i (!e i)
    apply Finset.sum_ninvolution flip
    · intro e
      have hsame : plugBits (flip e) (monomial d c) = plugBits e (monomial d c) := by
        unfold plugBits
        rw [aeval_monomial, aeval_monomial]
        congr 1
        apply Finset.prod_congr rfl
        rintro (v | j) hj
        · rfl
        · have hji : j ≠ i := by
            intro h
            subst j
            exact Finsupp.mem_support_iff.mp hj hi
          simp [flip, Function.update_of_ne hji]
      rw [hsame, CharTwo.add_self_eq_zero]
    · intro e _ h
      have hh := congrFun h i
      cases hb : e i <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext j
      by_cases h : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne h]

-- from e01/library/l09
theorem sum_plugBits_eq_support_sum {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (coeff d p)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (coeff d p)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (coeff d p)

-- from e01/library/l10
theorem arity_le_exponent_sum {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) : r ≤ d.sum (fun _ n => n) := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hd i)
  calc
    r = t.card := hc.symm
    _ ≤ d.support.card := Finset.card_le_card hs
    _ = ∑ _v ∈ d.support, 1 := by simp
    _ ≤ ∑ v ∈ d.support, d v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ = d.sum (fun _ n => n) := rfl

-- from e01/library/l11
theorem sum_plugBits_zero_of_degree_lt {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [sum_plugBits_eq_support_sum]
  apply Finset.sum_eq_zero
  intro d hd
  apply if_neg
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

namespace BoolML

noncomputable section

variable {R V W : Type} {r : ℕ}

def diag [CommSemiring R] :
    MvPolynomial (V ⊕ W) R →ₐ[R] Polynomial (MvPolynomial V R) :=
  aeval (Sum.elim (fun v => Polynomial.C (X v)) (fun _ => Polynomial.X))

@[simp] theorem diag_C [CommSemiring R] (c : R) :
    diag (V := V) (W := W) (C c) = Polynomial.C (C c) := by
  rw [diag, aeval_C]
  rfl

@[simp] theorem diag_X_right [CommSemiring R] (w : W) :
    diag (R := R) (V := V) (X (.inr w)) = Polynomial.X := by simp [diag]

@[simp] theorem diag_lift [CommSemiring R] (p : MvPolynomial V R) :
    diag (rename (Sum.inl : V → V ⊕ W) p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on <;> simp_all [diag]

def factor [CommRing R] (b : Bool) (i : Fin r) : MvPolynomial (V ⊕ Fin r) R :=
  if b then X (.inr i) else 1 - X (.inr i)

def table [CommRing R] (f : (Fin r → Bool) → MvPolynomial V R) :
    MvPolynomial (V ⊕ Fin r) R :=
  ∑ e, rename Sum.inl (f e) * ∏ i, factor (e i) i

def bitEval [CommSemiring R] (w : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun i => if w i then 1 else 0)

@[simp] theorem bitEval_lift [CommSemiring R] (w : Fin r → Bool) (p : MvPolynomial V R) :
    bitEval w (rename Sum.inl p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [bitEval]

theorem bitEval_factor [CommRing R] (w : Fin r → Bool) (b : Bool) (i : Fin r) :
    bitEval (R := R) (V := V) w (factor b i) = if b = w i then 1 else 0 := by
  cases b <;> cases h : w i <;> simp [factor, bitEval, h]

theorem bitEval_table [CommRing R] (f : (Fin r → Bool) → MvPolynomial V R)
    (w : Fin r → Bool) : bitEval w (table f) = f w := by
  classical
  rw [table, map_sum, Finset.sum_eq_single w]
  · simp [map_prod, bitEval_factor]
  · intro e _ he
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ w i := Function.ne_iff.mp he
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [bitEval_factor, if_neg hi]), mul_zero]
  · simp

def point [CommSemiring R] (t : R) : MvPolynomial (V ⊕ W) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun _ => C t)

@[simp] theorem point_lift [CommSemiring R] (t : R) (p : MvPolynomial V R) :
    point t (rename (Sum.inl : V → V ⊕ W) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [point]

theorem midpoint_factor [CommRing R] {t : R} (ht : 2*t = 1) (b : Bool) (i : Fin r) :
    point (V := V) t (factor b i) = C t := by
  have he : 1-t = t := by linear_combination -ht
  cases b
  · simpa [factor, point] using congrArg (C : R →+* MvPolynomial V R) he
  · simp [factor, point]

theorem midpoint_sum [CommRing R] {t : R} (ht : 2*t = 1)
    (f : (Fin r → Bool) → MvPolynomial V R) :
    point t (table f) * C (2 : R)^r = ∑ e, f e := by
  classical
  rw [table, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp only [map_mul, point_lift, map_prod, midpoint_factor ht, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_comm t (2 : R), ht, map_one, one_pow, mul_one]

theorem coeff_prod_linear {A I : Type} [CommRing A] [IsDomain A]
    (s : Finset I) (a : I → A) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff s.card = 1 := by
  classical
  let p (u : Finset I) : Polynomial A := ∏ i ∈ u, (Polynomial.X + Polynomial.C (a i))
  have hm (u : Finset I) : (p u).Monic := by
    apply Polynomial.monic_prod_of_monic
    intro i _
    exact Polynomial.monic_X_add_C _
  have hd (u : Finset I) : (p u).natDegree = u.card := by
    induction u using Finset.induction_on with
    | empty => simp [p]
    | @insert i u hi ih =>
      rw [show p (insert i u) = (Polynomial.X + Polynomial.C (a i)) * p u by simp [p, hi],
        Polynomial.natDegree_mul (Polynomial.monic_X_add_C _).ne_zero (hm u).ne_zero,
        Polynomial.natDegree_X_add_C, ih, Finset.card_insert_of_notMem hi, Nat.add_comm]
  change (p s).coeff s.card = 1
  rw [← hd s]
  exact hm s

theorem charTwo_diag_factor [CommRing R] [CharP R 2] (b : Bool) (i : Fin r) :
    diag (V := V) (R := R) (factor b i) =
      Polynomial.X + Polynomial.C (if b then (0 : MvPolynomial V R) else 1) := by
  cases b
  · simp only [factor, Bool.false_eq_true, ↓reduceIte, map_sub, map_one, diag_X_right]
    have h := CharTwo.add_self_eq_zero (Polynomial.X : Polynomial (MvPolynomial V R))
    linear_combination -h
  · simp [factor]

theorem coeff_sum {A I : Type} [Semiring A] (s : Finset I) (p : I → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Polynomial.coeff_add]

theorem charTwo_top_sum [Field R] [CharP R 2] (f : (Fin r → Bool) → MvPolynomial V R) :
    (diag (table f)).coeff r = ∑ e, f e := by
  classical
  simp only [table, map_sum, map_mul, diag_lift, map_prod, charTwo_diag_factor,
    coeff_sum, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro e _
  have h := coeff_prod_linear (A := MvPolynomial V R) (Finset.univ : Finset (Fin r))
    (fun i => if e i then 0 else 1)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [h, mul_one]

def oldVar : V ⊕ Fin r → (V ⊕ Fin r) ⊕ Fin r :=
  Sum.elim (fun v => .inl (.inl v)) Sum.inr

def kernel [CommRing R] (i : Fin r) : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) R :=
  let y := X (Sum.inr i)
  let z := X (Sum.inl (Sum.inr i))
  (1-y)*(1-z) + y*z

def tableVerifier [CommRing R] (q : MvPolynomial (V ⊕ Fin r) R) :
    MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) R :=
  rename oldVar q * ∏ i, kernel i

theorem bitEval_old [CommSemiring R] (w : Fin r → Bool) (q : MvPolynomial (V ⊕ Fin r) R) :
    bitEval w (rename oldVar q) = rename Sum.inl (bitEval w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [bitEval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    cases v with
    | inl v => simp [map_mul, hp, oldVar, bitEval]
    | inr i => cases h : w i <;> simp [map_mul, hp, oldVar, bitEval, h]

theorem bitEval_kernel [CommRing R] (w : Fin r → Bool) (i : Fin r) :
    bitEval (R := R) (V := V ⊕ Fin r) w (kernel i) = factor (w i) i := by
  cases h : w i <;> simp [bitEval, factor, kernel, h]

theorem tableVerifier_sum [CommRing R] (q : MvPolynomial (V ⊕ Fin r) R) :
    table (fun e => bitEval e q) = ∑ e, bitEval e (tableVerifier q) := by
  classical
  simp only [table, tableVerifier, map_mul, bitEval_old, map_prod, bitEval_kernel]

end
end BoolML



end Problem
