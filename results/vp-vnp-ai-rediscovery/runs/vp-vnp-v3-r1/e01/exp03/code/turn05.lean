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


noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem computes_plugBits {V : Type} {r s : ℕ}
    {p : MvPolynomial (V ⊕ Fin r) (ZMod 2)} (hp : Computes p s) (e : Fin r → Bool) :
    Computes (plugBits e p) s := by
  rcases hp with ⟨l, hl, k, hk, hout⟩
  refine ⟨fun i => plugBits e (l i), ?_, k, hk, congrArg (plugBits e) hout⟩
  intro a ha
  rcases hl a ha with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, plugBits]⟩
    | inr i =>
      refine Or.inr (Or.inl ⟨if e i then 1 else 0, ?_⟩)
      cases h : e i <;> simp [hv, plugBits, h]
  · exact Or.inr (Or.inl ⟨c, by simp [hc, plugBits]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hij]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hij]⟩))

private def GoodGate {R V : Type} [CommSemiring R] (l : ℕ → MvPolynomial V R) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem goodGate_shift {R V : Type} [CommSemiring R] {l L : ℕ → MvPolynomial V R}
    {b k : ℕ} (h : GoodGate l k) (hL : ∀ i ≤ k, L (b + i) = l i) :
    GoodGate L (b + k) := by
  rcases h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
  · exact Or.inl ⟨v, (hL k le_rfl).trans hv⟩
  · exact Or.inr (Or.inl ⟨c, (hL k le_rfl).trans hc⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨b + i, by omega, b + j, by omega, ?_⟩))
    simpa only [hL k le_rfl, hL i hi.le, hL j hj.le] using hij
  · refine Or.inr (Or.inr (Or.inr ⟨b + i, by omega, b + j, by omega, ?_⟩))
    simpa only [hL k le_rfl, hL i hi.le, hL j hj.le] using hij

theorem computes_add_join {R V : Type} [CommSemiring R] {p q : MvPolynomial V R}
    {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (p + q) (s + t + 1) := by
  rcases hp with ⟨l, hl, i, hi, hpi⟩
  rcases hq with ⟨m, hm, j, hj, hqj⟩
  let L : ℕ → MvPolynomial V R := fun k =>
    if k < s then l k else if k < s + t then m (k - s) else p + q
  have h₁ (a : ℕ) (ha : a < s) : L a = l a := if_pos ha
  have h₂ (a : ℕ) (ha : a < t) : L (s + a) = m a := by
    have hx : ¬ s + a < s := by omega
    have hy : s + a < s + t := by omega
    simp [L, hx, hy]
  have hout : L (s + t) = p + q := by
    have hx : ¬ s + t < s := by omega
    simp [L, hx]
  refine ⟨L, ?_, s + t, by omega, hout⟩
  intro k hk
  by_cases hs : k < s
  · have hg := goodGate_shift (l := l) (L := L) (b := 0) (k := k) (hl k hs)
        (fun a ha => by simpa only [Nat.zero_add] using h₁ a (by omega))
    simpa only [Nat.zero_add, GoodGate] using hg
  · by_cases ht : k < s + t
    · have hsmall : k - s < t := by omega
      have heq : s + (k - s) = k := by omega
      have hg := goodGate_shift (l := m) (L := L) (b := s) (k := k - s) (hm _ hsmall)
        (fun a ha => h₂ a (by omega))
      simpa only [heq, GoodGate] using hg
    · have heq : k = s + t := by omega
      subst k
      refine Or.inr (Or.inr (Or.inl ⟨i, by omega, s + j, by omega, ?_⟩))
      rw [hout, h₁ i hi, h₂ j hj, hpi, hqj]

theorem computes_finset_sum {R V I : Type} [CommSemiring R] (u : Finset I)
    (f : I → MvPolynomial V R) (s : ℕ) (h : ∀ i, Computes (f i) s) :
    Computes (∑ i ∈ u, f i) (1 + u.card * (s + 1)) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
    refine ⟨fun _ => 0, ?_, 0, by decide, rfl⟩
    intro k _
    exact Or.inr (Or.inl ⟨0, by simp⟩)
  | @insert i t hi ih =>
    have hsize : 1 + (insert i t).card * (s + 1) = s + (1 + t.card * (s + 1)) + 1 := by
      simp [hi, Nat.add_mul] <;> omega
    rw [Finset.sum_insert hi, hsize]
    exact computes_add_join (h i) ih

theorem computes_sum_plugBits {V : Type} {r s : ℕ}
    {p : MvPolynomial (V ⊕ Fin r) (ZMod 2)} (hp : Computes p s) :
    Computes (∑ e : Fin r → Bool, plugBits e p) (1 + 2 ^ r * (s + 1)) := by
  classical
  simpa using computes_finset_sum (Finset.univ : Finset (Fin r → Bool))
    (fun e => plugBits e p) s (computes_plugBits hp)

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

private theorem plugBits_fullSupport_constant_of_degree_le {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2)
    (hdeg : d.sum (fun _ n => n) ≤ r) (hall : ∀ i, d (.inr i) ≠ 0) :
    plugBits (fun _ => true) (monomial d c) = C c := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hall i)
  have hcard : d.support.card ≤ r := calc
    d.support.card = ∑ _v ∈ d.support, (1 : ℕ) := by simp
    _ ≤ ∑ v ∈ d.support, d v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ ≤ r := hdeg
  have heq : t = d.support := Finset.eq_of_subset_of_card_le hs (by omega)
  calc
    _ = C c * 1 := by
      unfold plugBits
      rw [aeval_monomial]
      congr 1
      apply Finset.prod_eq_one
      intro v hv
      have ht : v ∈ t := by rwa [heq]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      simp
    _ = _ := mul_one _

theorem computes_sum_plugBits_one_gate_of_degree_le {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree ≤ r) :
    Computes (∑ e : Fin r → Bool, plugBits e p) 1 := by
  classical
  let c : ZMod 2 := ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then coeff d p else 0
  have heq : (∑ e : Fin r → Bool, plugBits e p) = C c := by
    rw [sum_plugBits_eq_support_sum]
    dsimp only [c]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : ∀ i, d (.inr i) ≠ 0
    · simp only [if_pos h]
      exact plugBits_fullSupport_constant_of_degree_le d (coeff d p) ((le_totalDegree hd).trans hp) h
    · simp [h]
  refine ⟨fun _ => C c, ?_, 0, by decide, heq.symm⟩
  intro k _
  exact Or.inr (Or.inl ⟨c, rfl⟩)



end Problem
