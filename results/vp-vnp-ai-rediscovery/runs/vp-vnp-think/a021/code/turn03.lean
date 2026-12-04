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

-- library carried over from vp-vnp-v3-r1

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

namespace OddFiber

private abbrev Step {R V : Type} [CommSemiring R]
    (l : ℕ → MvPolynomial V R) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ c : R, l k = C c) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem copyStep {R V : Type} [CommSemiring R]
    {l u : ℕ → MvPolynomial V R} {b s : ℕ}
    (hl : ∀ j < s, Step l j) (hu : ∀ j < s, u (b + j) = l j)
    (j : ℕ) (hj : j < s) : Step u (b + j) := by
  rcases hl j hj with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, k, hk, ha⟩ | ⟨i, hi, k, hk, hm⟩
  · exact Or.inl ⟨v, (hu j hj).trans hv⟩
  · exact Or.inr (Or.inl ⟨c, (hu j hj).trans hc⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨b + i, by omega, b + k, by omega, ?_⟩))
    simpa only [hu j hj, hu i (hi.trans hj), hu k (hk.trans hj)] using ha
  · refine Or.inr (Or.inr (Or.inr ⟨b + i, by omega, b + k, by omega, ?_⟩))
    simpa only [hu j hj, hu i (hi.trans hj), hu k (hk.trans hj)] using hm

private theorem joinAdd {R V : Type} [CommSemiring R]
    {p q : MvPolynomial V R} {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (p + q) (s + t + 1) := by
  obtain ⟨l, hl, i, hi, hout⟩ := hp
  obtain ⟨m, hm, j, hj, mout⟩ := hq
  let u : ℕ → MvPolynomial V R := fun k =>
    if k < s then l k else if k < s + t then m (k - s) else p + q
  have left (a : ℕ) (ha : a < s) : u a = l a := by simp [u, ha]
  have right (a : ℕ) (ha : a < t) : u (s + a) = m a := by
    simp [u, show ¬ s + a < s by omega, show s + a < s + t by omega]
  have last : u (s + t) = p + q := by simp [u, show ¬ s + t < s by omega]
  refine ⟨u, ?_, s + t, by omega, last⟩
  intro k hk
  by_cases h₁ : k < s
  · have h₀ (a : ℕ) (ha : a < s) : u (0 + a) = l a := by simpa using left a ha
    simpa only [Nat.zero_add] using copyStep hl h₀ k h₁
  by_cases h₂ : k < s + t
  · have he : s + (k - s) = k := by omega
    simpa only [he] using copyStep hm right (k - s) (by omega)
  have he : k = s + t := by omega
  subst k
  refine Or.inr (Or.inr (Or.inl ⟨i, by omega, s + j, by omega, ?_⟩))
  rw [last, left i hi, right j hj, hout, mout]

private theorem sumTapes {R V I : Type} [CommSemiring R] (p : I → MvPolynomial V R)
    (s : ℕ) (t : Finset I) :
    (∀ i ∈ t, Computes (p i) s) →
      Computes (∑ i ∈ t, p i) (1 + t.card * (s + 1)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
    exact ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by decide, rfl⟩
  | @insert a t ha ih =>
    intro hg
    have h := joinAdd (hg a (Finset.mem_insert_self _ _))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hb : 1 + (t.card + 1) * (s + 1) = s + (1 + t.card * (s + 1)) + 1 := by ring
    simpa [ha, hb] using h

private theorem plugTape {V : Type} {r s : ℕ}
    {p : MvPolynomial (V ⊕ Fin r) (ZMod 2)} (hp : Computes p s) (e : Fin r → Bool) :
    Computes (plugBits e p) s := by
  obtain ⟨l, hl, i, hi, hout⟩ := hp
  refine ⟨fun k => plugBits e (l k), ?_, i, hi, congrArg (plugBits e) hout⟩
  intro k hk
  rcases hl k hk with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨a, ha, b, hb, hadd⟩ | ⟨a, ha, b, hb, hmul⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, plugBits]⟩
    | inr j =>
      refine Or.inr (Or.inl ⟨if e j then 1 else 0, ?_⟩)
      cases he : e j <;> simp [hv, plugBits, he]
  · exact Or.inr (Or.inl ⟨c, by simp [hc, plugBits]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by simp [hmul]⟩))

noncomputable def oddValues {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) : Finset (MvPolynomial V (ZMod 2)) := by
  classical
  let w := fun e : Fin r → Bool => plugBits e p
  exact (Finset.univ.image w).filter fun z =>
    (Finset.univ.filter fun e => w e = z).card % 2 = 1

theorem computes_of_odd_fibers {V : Type} {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : Computes p s) :
    Computes (∑ e : Fin r → Bool, plugBits e p) (1 + (oddValues p).card * (s + 1)) := by
  classical
  let E := Fin r → Bool
  let w : E → MvPolynomial V (ZMod 2) := fun e => plugBits e p
  let t := Finset.univ.image w
  have ht (e : E) : w e ∈ t := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  have parity (z : MvPolynomial V (ZMod 2)) (n : ℕ) :
      n • z = if n % 2 = 1 then z else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ih]
      by_cases h : n % 2 = 1
      · simp [h, show (n + 1) % 2 ≠ 1 by omega, CharTwo.add_self_eq_zero]
      · simp [h, show (n + 1) % 2 = 1 by omega]
  have hsum : (∑ e : E, w e) = ∑ z ∈ oddValues p, z := by
    calc
      _ = ∑ e : E, ∑ z ∈ t, if w e = z then z else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        symm
        calc
          _ = (if w e = w e then w e else 0) :=
            Finset.sum_eq_single (w e)
              (fun z _ hz => by simp [Ne.symm hz]) (fun h => (h (ht e)).elim)
          _ = _ := by simp
      _ = ∑ z ∈ t, ∑ e : E, if w e = z then z else 0 := Finset.sum_comm
      _ = ∑ z ∈ t, if (Finset.univ.filter fun e => w e = z).card % 2 = 1 then z else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.sum_filter, Finset.sum_const, parity]
      _ = _ := by unfold oddValues; rw [Finset.sum_filter]
  change Computes (∑ e : E, w e) _
  rw [hsum]
  apply sumTapes (fun z => z)
  intro z hz
  change z ∈ t.filter (fun v => (Finset.univ.filter fun e => w e = v).card % 2 = 1) at hz
  obtain ⟨e, _, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
  exact he ▸ plugTape hp e

end OddFiber



end Problem
