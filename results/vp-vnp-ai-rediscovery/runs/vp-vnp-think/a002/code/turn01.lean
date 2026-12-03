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

private theorem append_affine_factor {F V : Type} [CommSemiring F]
    {p : MvPolynomial V F} {s : ℕ} (hp : Computes p s) (v : V) (a b : F) :
    Computes (p * (C a * X v + C b)) (s + 6) := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let tail : ℕ → MvPolynomial V F
    | 0 => X v
    | 1 => C a
    | 2 => C b
    | 3 => C a * X v
    | 4 => C a * X v + C b
    | _ => p * (C a * X v + C b)
  let L (i : ℕ) := if i < s then l i else tail (i - s)
  have old {i : ℕ} (hi : i < s) : L i = l i := by simp [L, hi]
  have fresh (j : ℕ) : L (s + j) = tail j := by
    have hj : ¬ s + j < s := by omega
    simp [L, hj]
  have hzero : L s = tail 0 := fresh 0
  refine ⟨L, ?_, s + 5, by omega, fresh 5⟩
  intro i hi
  by_cases his : i < s
  · rcases hl i his with ⟨z, hz⟩ | ⟨c, hc⟩ | ⟨u, hu, w, hw, he⟩ | ⟨u, hu, w, hw, he⟩
    · exact Or.inl ⟨z, (old his).trans hz⟩
    · exact Or.inr (Or.inl ⟨c, (old his).trans hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, w, hw, by
        simpa only [old his, old (lt_trans hu his), old (lt_trans hw his)] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, w, hw, by
        simpa only [old his, old (lt_trans hu his), old (lt_trans hw his)] using he⟩))
  · have cases_i : i = s ∨ i = s+1 ∨ i = s+2 ∨ i = s+3 ∨ i = s+4 ∨ i = s+5 := by omega
    rcases cases_i with h | h | h | h | h | h <;> subst i
    · exact Or.inl ⟨v, hzero⟩
    · exact Or.inr (Or.inl ⟨a, fresh 1⟩)
    · exact Or.inr (Or.inl ⟨b, fresh 2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨s+1, by omega, s, by omega, by
        rw [fresh 3, fresh 1, hzero]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨s+3, by omega, s+2, by omega, by
        rw [fresh 4, fresh 3, fresh 2]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, s+4, by omega, by
        rw [fresh 5, old hk, hout, fresh 4]⟩))

/-- Even on linear-size, degree-at-most-`r` factors, computing the Boolean
sum of a product by separated terms requires at least `2^r` terms.
Neither summary function is assumed linear. -/
theorem boolean_product_sum_separation_rank {F : Type} [Field F] (r k : ℕ)
    (u v : Fin k → MvPolynomial (Fin r) F → F)
    (h : ∀ p q : MvPolynomial (Fin r) F,
      Computes p (1 + 6*r) → p.totalDegree ≤ r →
      Computes q (1 + 6*r) → q.totalDegree ≤ r →
      (∑ e : Fin r → Bool,
        MvPolynomial.eval (fun i => if e i then 1 else 0) (p * q)) =
        ∑ j : Fin k, u j p * v j q) :
    2 ^ r ≤ k := by
  classical
  let fac (b : Bool) (i : Fin r) : MvPolynomial (Fin r) F :=
    C (if b then (1 : F) else -1) * X i + C (if b then (0 : F) else 1)
  have dmul (p q : MvPolynomial (Fin r) F) :
      (p * q).totalDegree ≤ p.totalDegree + q.totalDegree := by
    first | exact MvPolynomial.totalDegree_mul _ _ | exact?
  have dadd (p q : MvPolynomial (Fin r) F) :
      (p + q).totalDegree ≤ max p.totalDegree q.totalDegree := by
    first | exact MvPolynomial.totalDegree_add _ _ | exact?
  have dfac (b : Bool) (i : Fin r) : (fac b i).totalDegree ≤ 1 := by
    dsimp only [fac]
    refine (dadd _ _).trans (max_le ?_ ?_)
    · exact (dmul _ _).trans (by simp)
    · simp
  have build (e : Fin r → Bool) (t : Finset (Fin r)) :
      Computes (∏ i ∈ t, fac (e i) i) (1 + 6*t.card) ∧
        (∏ i ∈ t, fac (e i) i).totalDegree ≤ t.card := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, Nat.mul_zero, Nat.add_zero]
      refine ⟨?_, by simp⟩
      exact ⟨fun _ => 1, fun _ _ => Or.inr (Or.inl ⟨1, by simp⟩), 0, by decide, rfl⟩
    | @insert i t hi ih =>
      obtain ⟨hc, hd⟩ := ih
      rw [Finset.prod_insert hi]
      constructor
      · have hs : 1 + 6*(insert i t).card = 1 + 6*t.card + 6 := by
          simp [hi, Nat.mul_add, Nat.mul_succ, Nat.add_assoc]
        rw [hs, mul_comm (fac (e i) i) (∏ j ∈ t, fac (e j) j)]
        exact append_affine_factor hc i (if e i then 1 else -1) (if e i then 0 else 1)
      · have H := (dmul (fac (e i) i) (∏ j ∈ t, fac (e j) j)).trans
            (Nat.add_le_add (dfac (e i) i) hd)
        simpa [hi, Nat.add_comm] using H
  let D (e : Fin r → Bool) : MvPolynomial (Fin r) F := ∏ i, fac (e i) i
  have small (e : Fin r → Bool) :
      Computes (D e) (1 + 6*r) ∧ (D e).totalDegree ≤ r := by
    simpa [D] using build e Finset.univ
  let x (e : Fin r → Bool) (i : Fin r) : F := if e i then 1 else 0
  have efac (e : Fin r → Bool) (b : Bool) (i : Fin r) :
      MvPolynomial.eval (x e) (fac b i) = if e i = b then 1 else 0 := by
    cases hb : e i <;> cases b <;> simp [fac, x, hb]
  have ed (t a : Fin r → Bool) :
      MvPolynomial.eval (x t) (D a) = if t = a then 1 else 0 := by
    simp only [D, map_prod, efac]
    by_cases hta : t = a
    · subst a
      simp
    · rw [if_neg hta]
      obtain ⟨i, hi⟩ : ∃ i, t i ≠ a i := by
        by_contra! hh
        exact hta (funext hh)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have orth (a b : Fin r → Bool) :
      (∑ t : Fin r → Bool, MvPolynomial.eval (x t) (D a * D b)) =
        if a = b then 1 else 0 := by
    simp only [map_mul, ed]
    rw [Finset.sum_eq_single a]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  let A : Matrix (Fin r → Bool) (Fin k) F := fun a j => u j (D a)
  let B : Matrix (Fin k) (Fin r → Bool) F := fun j b => v j (D b)
  have hAB : A * B = 1 := by
    apply Matrix.ext
    intro a b
    have hab := h (D a) (D b) (small a).1 (small a).2 (small b).1 (small b).2
    simpa only [Matrix.mul_apply, Matrix.one_apply, A, B] using
      hab.symm.trans (orth a b)
  calc
    2 ^ r = (1 : Matrix (Fin r → Bool) (Fin r → Bool) F).rank := by simp
    _ = (A * B).rank := by rw [hAB]
    _ ≤ A.rank := by
      first | exact Matrix.rank_mul_le_left _ _ | exact Matrix.rank_mul_le_right _ _ | exact?
    _ ≤ Fintype.card (Fin k) := by
      first | exact Matrix.rank_le_card_width A | exact?
    _ = k := Fintype.card_fin _



end Problem
