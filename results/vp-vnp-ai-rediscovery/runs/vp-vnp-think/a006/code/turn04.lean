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

theorem symbolic_decoder_yields_fixed_rule {F : Type} [Field F] {r m s d : ℕ}
    (z : Fin m → Fin r → Polynomial F)
    (D : MvPolynomial (Fin m) (Polynomial F))
    (rule : ∀ q : MvPolynomial (Unit ⊕ Fin r) F, Computes q (s + 2) →
      q.totalDegree ≤ d + 1 →
      MvPolynomial.eval (fun k => aeval
        (Sum.elim (fun _ : Unit => (Polynomial.X : Polynomial F)) (z k)) q) D =
        ∑ e : Fin r → Bool, aeval
          (Sum.elim (fun _ : Unit => (Polynomial.X : Polynomial F))
            (fun i => Polynomial.C (if e i then (1 : F) else 0))) q) :
    ∃ w : Fin m → F, ∀ p : MvPolynomial (Fin r) F, Computes p s →
      p.totalDegree ≤ d →
      (∑ k, w k * MvPolynomial.eval (fun i => (z k i).coeff 0) p) =
        ∑ e : Fin r → Bool,
          MvPolynomial.eval (fun i => if e i then (1 : F) else 0) p := by
  classical
  have mul0 (u v : Polynomial F) :
      (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
    first | exact Polynomial.mul_coeff_zero u v | simp [Polynomial.coeff_mul]
  have tail0 (u : Polynomial F) : (u * Polynomial.X).coeff 0 = 0 := by
    simp [mul0]
  have tail1 (u : Polynomial F) : (u * Polynomial.X).coeff 1 = u.coeff 0 := by
    first | exact Polynomial.coeff_mul_X u 0 | simp [Polynomial.coeff_mul]

  have jet (Q : MvPolynomial (Fin m) (Polynomial F)) :
      ∃ a b : F, ∃ w : Fin m → F, ∀ v : Fin m → Polynomial F,
        (MvPolynomial.eval (fun i => v i * Polynomial.X) Q).coeff 0 = a ∧
        (MvPolynomial.eval (fun i => v i * Polynomial.X) Q).coeff 1 =
          b + ∑ i, w i * (v i).coeff 0 := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      exact ⟨c.coeff 0, c.coeff 1, fun _ => 0, fun v => by simp⟩
    | add Q R hQ hR =>
      obtain ⟨a, b, w, hw⟩ := hQ
      obtain ⟨c, t, u, hu⟩ := hR
      refine ⟨a + c, b + t, fun i => w i + u i, fun v => ?_⟩
      constructor
      · simp only [map_add, Polynomial.coeff_add, (hw v).1, (hu v).1]
      · simp only [map_add, Polynomial.coeff_add, (hw v).2, (hu v).2,
          add_mul, Finset.sum_add_distrib]
        abel
    | mul_X Q i hQ =>
      obtain ⟨a, b, w, hw⟩ := hQ
      refine ⟨0, 0, fun j => if j = i then a else 0, fun v => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, ← mul_assoc, tail0, tail1,
        mul0, (hw v).1] <;> simp [ite_mul]

  obtain ⟨a, b, w, hw⟩ := jet D
  have zeroCircuit : Computes (0 : MvPolynomial (Unit ⊕ Fin r) F) (s + 2) :=
    ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by omega, rfl⟩
  have zeroDecode : MvPolynomial.eval (fun _ : Fin m => (0 : Polynomial F)) D = 0 := by
    simpa using rule 0 zeroCircuit (by simp)
  have hb : b = 0 := by
    have h := (hw (fun _ => 0)).2
    simp only [zero_mul, zeroDecode] at h
    simpa using h.symm

  let sub (v : Fin r → Polynomial F) : Unit ⊕ Fin r → Polynomial F :=
    Sum.elim (fun _ => Polynomial.X) v
  have renamed (v : Fin r → Polynomial F) (p : MvPolynomial (Fin r) F) :
      aeval (sub v) (rename (Sum.inr : Fin r → Unit ⊕ Fin r) p) = aeval v p := by
    induction p using MvPolynomial.induction_on <;> simp_all [sub]
  have scalar (v : Fin r → Polynomial F) (p : MvPolynomial (Fin r) F) :
      (aeval v p).coeff 0 = MvPolynomial.eval (fun i => (v i).coeff 0) p := by
    induction p using MvPolynomial.induction_on <;>
      simp_all [Polynomial.algebraMap_eq]

  refine ⟨w, ?_⟩
  intro p hs hd
  let u := rename (Sum.inr : Fin r → Unit ⊕ Fin r) p
  let x : MvPolynomial (Unit ⊕ Fin r) F := X (.inl ())
  let q := u * x
  have hu : Computes u s := computes_rename _ hs
  have hq : Computes q (s + 2) := by
    obtain ⟨l, hl, j, hj, hout⟩ := hu
    let l' (k : ℕ) := if k < s then l k else if k = s then x else q
    have old {k : ℕ} (hk : k < s) : l' k = l k := if_pos hk
    have hx : l' s = x := by simp [l']
    have last : l' (s + 1) = q := by
      simp [l', show ¬s + 1 < s by omega]
    refine ⟨l', ?_, s + 1, by omega, last⟩
    intro k hk
    by_cases h : k < s
    · rcases hl k h with ⟨i, hi⟩ | ⟨c, hc⟩ |
          ⟨i, hi, t, ht, he⟩ | ⟨i, hi, t, ht, he⟩
      · exact Or.inl ⟨i, (old h).trans hi⟩
      · exact Or.inr (Or.inl ⟨c, (old h).trans hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, t, ht, by
          simpa only [old h, old (hi.trans h), old (ht.trans h)] using he⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, t, ht, by
          simpa only [old h, old (hi.trans h), old (ht.trans h)] using he⟩))
    · rcases (show k = s ∨ k = s + 1 by omega) with rfl | rfl
      · exact Or.inl ⟨.inl (), hx⟩
      · refine Or.inr (Or.inr (Or.inr ⟨j, by omega, s, by omega, ?_⟩))
        rw [last, old hj, hout, hx] <;> rfl
  have hdq : q.totalDegree ≤ d + 1 := by
    apply (MvPolynomial.totalDegree_mul u x).trans
    apply Nat.add_le_add
    · exact (MvPolynomial.totalDegree_rename_le _ _).trans hd
    · simp [x]
  have scaled (v : Fin r → Polynomial F) :
      aeval (sub v) q = aeval v p * Polynomial.X := by
    simp only [q, u, x, map_mul, renamed, aeval_X] <;> rfl
  let bit (e : Fin r → Bool) (i : Fin r) := Polynomial.C (if e i then (1 : F) else 0)
  have bit0 (e : Fin r → Bool) (i : Fin r) :
      (bit e i).coeff 0 = if e i then (1 : F) else 0 := by
    cases h : e i <;> simp [bit, h]
  have H := rule q hq hdq
  change MvPolynomial.eval (fun k => aeval (sub (z k)) q) D =
    ∑ e : Fin r → Bool, aeval (sub (bit e)) q at H
  simp only [scaled] at H
  calc
    _ = (MvPolynomial.eval (fun k => aeval (z k) p * Polynomial.X) D).coeff 1 := by
      simpa only [scalar, hb, zero_add] using ((hw (fun k => aeval (z k) p)).2).symm
    _ = _ := by
      rw [H]
      have hsum (t : Finset (Fin r → Bool)) :
          (∑ e ∈ t, aeval (bit e) p * Polynomial.X).coeff 1 =
            ∑ e ∈ t, MvPolynomial.eval (fun i => if e i then (1 : F) else 0) p := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert e t he ih =>
          simp only [Finset.sum_insert he, Polynomial.coeff_add, ih, tail1, scalar, bit0]
      exact hsum Finset.univ



end Problem
