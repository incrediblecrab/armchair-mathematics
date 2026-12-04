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

/-- A fixed weighted sum of evaluations needs at least `2^r` nodes to implement
Boolean summation, even if it only has to work on linear-size, degree-`2*r`
circuits. The nodes need not be Boolean. -/
theorem boolean_sum_fixed_eval_lower_bound {F : Type} [Field F] {r m : ℕ}
    (z : Fin m → Fin r → F) (w : Fin m → F)
    (rule : ∀ p : MvPolynomial (Fin r) F, Computes p (7 * r + 1) →
      p.totalDegree ≤ 2 * r →
      (∑ k, w k * MvPolynomial.eval (z k) p) =
        ∑ e : Fin r → Bool,
          MvPolynomial.eval (fun i => if e i then (1 : F) else 0) p) :
    2 ^ r ≤ m := by
  classical
  let fac (i : Fin r) (b : Bool) : MvPolynomial (Fin r) F :=
    if b then X i else 1 + X i * C (-1 : F)
  have appendPair (p : MvPolynomial (Fin r) F) (s : ℕ) (i : Fin r)
      (a b : Bool) (hs : Computes p s) :
      Computes (p * (fac i a * fac i b)) (s + 7) := by
    obtain ⟨l, hl, u, hu, hout⟩ := hs
    let block : ℕ → MvPolynomial (Fin r) F
      | 0 => X i
      | 1 => C (-1)
      | 2 => X i * C (-1)
      | 3 => 1
      | 4 => fac i false
      | 5 => fac i a * fac i b
      | _ => p * (fac i a * fac i b)
    let l' (k : ℕ) := if k < s then l k else block (k - s)
    have old {k : ℕ} (hk : k < s) : l' k = l k := if_pos hk
    have newGate (j : ℕ) : l' (s + j) = block j := by
      have hn : ¬ s + j < s := by omega
      simp [l', hn]
    let pos (c : Bool) := if c then s else s + 4
    have hpos (c : Bool) : l' (pos c) = fac i c := by
      cases c
      · exact newGate 4
      · exact newGate 0
    have hlt (c : Bool) : pos c < s + 5 := by
      cases c <;> simp [pos] <;> omega
    refine ⟨l', ?_, s + 6, by omega, newGate 6⟩
    intro k hk
    by_cases h : k < s
    · rcases hl k h with ⟨j, hj⟩ | ⟨c, hc⟩ | ⟨v, hv, t, ht, he⟩ | ⟨v, hv, t, ht, he⟩
      · exact Or.inl ⟨j, (old h).trans hj⟩
      · exact Or.inr (Or.inl ⟨c, (old h).trans hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨v, hv, t, ht, by
          simpa only [old h, old (hv.trans h), old (ht.trans h)] using he⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v, hv, t, ht, by
          simpa only [old h, old (hv.trans h), old (ht.trans h)] using he⟩))
    · have hk' : k = s ∨ k = s + 1 ∨ k = s + 2 ∨ k = s + 3 ∨
          k = s + 4 ∨ k = s + 5 ∨ k = s + 6 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨i, newGate 0⟩
      · exact Or.inr (Or.inl ⟨-1, newGate 1⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨s, by omega, s + 1, by omega, ?_⟩))
        change l' (s + 2) = l' (s + 0) * l' (s + 1)
        rw [newGate 2, newGate 0, newGate 1]
      · exact Or.inr (Or.inl ⟨1, by simpa [block] using newGate 3⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨s + 3, by omega, s + 2, by omega, ?_⟩))
        rw [newGate 4, newGate 3, newGate 2]
      · refine Or.inr (Or.inr (Or.inr ⟨pos a, hlt a, pos b, hlt b, ?_⟩))
        rw [newGate 5, hpos a, hpos b]
      · refine Or.inr (Or.inr (Or.inr ⟨u, by omega, s + 5, by omega, ?_⟩))
        rw [newGate 6, old hu, hout, newGate 5]
  have degFac (i : Fin r) (b : Bool) : (fac i b).totalDegree ≤ 1 := by
    cases b
    · change (1 + X i * C (-1 : F) : MvPolynomial (Fin r) F).totalDegree ≤ 1
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · simp
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · simp [fac]
  let test (a b : Fin r → Bool) (t : Finset (Fin r)) :=
    ∏ i ∈ t, fac i (a i) * fac i (b i)
  have testBudget (a b : Fin r → Bool) (t : Finset (Fin r)) :
      Computes (test a b t) (7 * t.card + 1) ∧
        (test a b t).totalDegree ≤ 2 * t.card := by
    induction t using Finset.induction_on with
    | empty =>
      constructor
      · have hc : Computes (1 : MvPolynomial (Fin r) F) 1 :=
          ⟨fun _ => 1, fun _ _ => Or.inr (Or.inl ⟨1, by simp⟩), 0, by decide, rfl⟩
        simpa [test] using hc
      · simp [test]
    | @insert i t hi ih =>
      obtain ⟨hs, hd⟩ := ih
      have hp : test a b (insert i t) =
          test a b t * (fac i (a i) * fac i (b i)) := by
        simp [test, hi, mul_comm]
      have hcard : (insert i t).card = t.card + 1 := by simp [hi]
      rw [hp, hcard]
      constructor
      · rw [show 7 * (t.card + 1) + 1 = (7 * t.card + 1) + 7 by omega]
        exact appendPair _ _ i _ _ hs
      · have h₁ := MvPolynomial.totalDegree_mul (test a b t) (fac i (a i) * fac i (b i))
        have h₂ := MvPolynomial.totalDegree_mul (fac i (a i)) (fac i (b i))
        have h₃ := degFac i (a i)
        have h₄ := degFac i (b i)
        omega
  let point (e : Fin r → Bool) (i : Fin r) : F := if e i then 1 else 0
  let atom (a : Fin r → Bool) := ∏ i, fac i (a i)
  have evalAtom (a e : Fin r → Bool) :
      MvPolynomial.eval (point e) (atom a) = if a = e then 1 else 0 := by
    have hf (i : Fin r) : MvPolynomial.eval (point e) (fac i (a i)) =
        if a i = e i then 1 else 0 := by
      cases ha : a i <;> cases he : e i <;> simp [point, fac, ha, he]
    simp only [atom, map_prod, hf]
    by_cases h : a = e
    · simp [h]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ e i := by
        by_contra! hall
        exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  let v (a : Fin r → Bool) (k : Fin m) := MvPolynomial.eval (z k) (atom a)
  have gram (a b : Fin r → Bool) :
      ∑ k, v a k * (w k * v b k) = if a = b then 1 else 0 := by
    obtain ⟨hs, hd⟩ := testBudget a b Finset.univ
    have hp : test a b Finset.univ = atom a * atom b := by
      simp only [test, atom, Finset.prod_mul_distrib]
    calc
      _ = ∑ k, w k * MvPolynomial.eval (z k) (test a b Finset.univ) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [v, hp, map_mul]
        ring
      _ = ∑ e : Fin r → Bool, MvPolynomial.eval (point e) (test a b Finset.univ) :=
        rule _ (by simpa using hs) (by simpa using hd)
      _ = if a = b then 1 else 0 := by
        simp only [hp, map_mul, evalAtom]
        rw [Finset.sum_eq_single a]
        · by_cases h : a = b
          · simp [h]
          · simp [h, Ne.symm h]
        · intro e _ he
          simp [Ne.symm he]
        · simp
  have li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hz (b : Fin r → Bool) : c b = 0 := by
      have hk (k : Fin m) : ∑ a, c a * v a k = 0 := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          using congrFun hc k
      calc
        c b = ∑ a : Fin r → Bool, c a * (if a = b then 1 else 0) := by simp [mul_ite]
        _ = ∑ a, c a * (∑ k, v a k * (w k * v b k)) := by simp_rw [gram]
        _ = ∑ k, (∑ a, c a * v a k) * (w k * v b k) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ = 0 := by simp [hk]
    first | exact hz | exact funext hz
  have hh : Fintype.card (Fin r → Bool) ≤ Module.finrank F (Fin m → F) := by
    first | exact li.fintype_card_le_finrank | exact?
  first | simpa using hh | simpa [Module.finrank_pi] using hh



end Problem
