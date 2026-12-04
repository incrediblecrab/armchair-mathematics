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

namespace BudgetQE

theorem intCast_eq_zero_iff_abs {R : Type} [Ring R] (p : ℕ) [CharP R p] (z : ℤ) :
    (z : R) = 0 ↔ p ∣ z.natAbs := by
  cases z with
  | ofNat n => simpa using CharP.cast_eq_zero_iff R p n
  | negSucc n =>
    calc
      ((Int.negSucc n : ℤ) : R) = 0 ↔ -((n : R) + 1) = 0 := by
        rw [Int.cast_negSucc, Nat.cast_succ]
      _ ↔ ((n : R) + 1) = 0 := neg_eq_zero
      _ ↔ p ∣ (Int.negSucc n).natAbs := by
        simpa [Nat.cast_succ] using CharP.cast_eq_zero_iff R p (n + 1)

inductive ClosedTest where
  | atom (z : ℤ)
  | neg (t : ClosedTest)
  | conj (t u : ClosedTest)

def ClosedTest.interp (a : ℤ → Prop) : ClosedTest → Prop
  | .atom z => a z
  | .neg t => ¬ t.interp a
  | .conj t u => t.interp a ∧ u.interp a

def inChar (p : ℕ) (t : ClosedTest) : Prop :=
  t.interp (fun z => p ∣ z.natAbs)

theorem interp_iff_inChar (R : Type) [Ring R] (p : ℕ) [CharP R p] (t : ClosedTest) :
    t.interp (fun z => (z : R) = 0) ↔ inChar p t := by
  induction t with
  | atom z => exact intCast_eq_zero_iff_abs p z
  | neg t ih => exact not_congr ih
  | conj t u ht hu => exact and_congr ht hu

def exceptionsProduct : ClosedTest → ℕ
  | .atom z => if z.natAbs = 0 then 1 else z.natAbs
  | .neg t => exceptionsProduct t
  | .conj t u => exceptionsProduct t * exceptionsProduct u

theorem exceptionsProduct_ne_zero (t : ClosedTest) : exceptionsProduct t ≠ 0 := by
  induction t with
  | atom z => by_cases h : z.natAbs = 0 <;> simp [exceptionsProduct, h]
  | neg t ih => exact ih
  | conj t u ht hu => exact Nat.mul_ne_zero ht hu

theorem agrees_off_product (p : ℕ) (t : ClosedTest) :
    (¬ p ∣ exceptionsProduct t) → (inChar p t ↔ inChar 0 t) := by
  induction t with
  | atom z =>
    intro h
    change (p ∣ z.natAbs) ↔ (0 ∣ z.natAbs)
    by_cases hz : z.natAbs = 0
    · simp [hz]
    · have hn : ¬ p ∣ z.natAbs := by simpa [exceptionsProduct, hz] using h
      simp [hz, hn]
  | neg t ih => exact fun h => not_congr (ih h)
  | conj t u ht hu =>
    intro h
    exact and_congr (ht (fun hd => h (dvd_mul_of_dvd_left hd _)))
      (hu (fun hd => h (dvd_mul_of_dvd_right hd _)))

theorem finite_prime_patch_iff (q : ℕ → ClosedTest) :
    ((∃ m, ¬ inChar 0 (q m)) ∧ ∀ p : ℕ, p.Prime → ∃ m, ¬ inChar p (q m)) ↔
    ∃ m₀ B : ℕ, ¬ inChar 0 (q m₀) ∧
      ∀ p ∈ (exceptionsProduct (q m₀)).primeFactors, ∃ m ≤ B, ¬ inChar p (q m) := by
  classical
  constructor
  · rintro ⟨⟨m₀, h₀⟩, hp⟩
    let T := (exceptionsProduct (q m₀)).primeFactors
    have hex (p : ↥T) : ∃ m, ¬ inChar p.val (q m) :=
      hp p.val (Nat.prime_of_mem_primeFactors p.property)
    choose w hw using hex
    refine ⟨m₀, Finset.univ.sup w, h₀, ?_⟩
    intro p hmem
    let i : ↥T := ⟨p, hmem⟩
    exact ⟨w i, Finset.le_sup (f := w) (Finset.mem_univ i), hw i⟩
  · rintro ⟨m₀, B, h₀, patches⟩
    refine ⟨⟨m₀, h₀⟩, ?_⟩
    intro p hp
    by_cases hd : p ∣ exceptionsProduct (q m₀)
    · have hmem : p ∈ (exceptionsProduct (q m₀)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hd, exceptionsProduct_ne_zero _⟩
      obtain ⟨m, _, hm⟩ := patches p hmem
      exact ⟨m, hm⟩
    · exact ⟨m₀, fun hm => h₀ ((agrees_off_product p (q m₀) hd).mp hm)⟩

theorem coeff_map_at {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) (p : MvPolynomial V A) (d : V →₀ ℕ) :
    (MvPolynomial.map u p).coeff d = u (p.coeff d) := by
  exact?

theorem specialized_eq_iff {V F A B : Type} [DecidableEq V]
    [CommSemiring A] [CommSemiring B] [CommSemiring F] (u : A →+* F) (v : B →+* F)
    (p : MvPolynomial V A) (q : MvPolynomial V B) :
    MvPolynomial.map u p = MvPolynomial.map v q ↔
      ∀ d ∈ p.support ∪ q.support, u (p.coeff d) = v (q.coeff d) := by
  classical
  constructor
  · intro h d _
    simpa only [coeff_map_at] using congrArg (fun t : MvPolynomial V F => t.coeff d) h
  · intro h
    ext d
    rw [coeff_map_at, coeff_map_at]
    by_cases hd : d ∈ p.support ∪ q.support
    · exact h d hd
    · have hp : d ∉ p.support := fun hc => hd (Finset.mem_union_left _ hc)
      have hq : d ∉ q.support := fun hc => hd (Finset.mem_union_right _ hc)
      rw [MvPolynomial.notMem_support_iff.mp hp, MvPolynomial.notMem_support_iff.mp hq,
        map_zero, map_zero]

theorem specialized_degree_iff {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) (p : MvPolynomial V A) (m : ℕ) :
    (MvPolynomial.map u p).totalDegree ≤ m ↔
      ∀ d ∈ p.support, m < d.sum (fun _ n => n) → u (p.coeff d) = 0 := by
  classical
  constructor
  · intro h d _ hhi
    by_contra hn
    have hd : d ∈ (MvPolynomial.map u p).support :=
      MvPolynomial.mem_support_iff.mpr (by rwa [coeff_map_at])
    exact (Nat.not_le_of_lt hhi) ((MvPolynomial.le_totalDegree hd).trans h)
  · intro h
    apply Finset.sup_le
    intro d hd
    by_contra! hhi
    have hn := MvPolynomial.mem_support_iff.mp hd
    rw [coeff_map_at] at hn
    have horig : d ∈ p.support := MvPolynomial.mem_support_iff.mpr (fun hz => by
      simp [hz] at hn)
    exact hn (h d horig hhi)

noncomputable def bitSum {V A : Type} [CommSemiring A] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) A) : MvPolynomial V A :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

theorem map_bitSum {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) {r : ℕ} (p : MvPolynomial (V ⊕ Fin r) A) :
    MvPolynomial.map u (bitSum p) = bitSum (MvPolynomial.map u p) := by
  classical
  unfold bitSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
    cases i with
    | inl v => simp
    | inr j => cases he : e j <;> simp [he]

end BudgetQE



end Problem
