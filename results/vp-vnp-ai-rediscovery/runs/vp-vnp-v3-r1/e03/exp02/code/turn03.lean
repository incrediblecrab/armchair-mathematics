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



end Problem
