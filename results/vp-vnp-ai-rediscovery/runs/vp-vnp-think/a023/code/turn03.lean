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

namespace AffineClause

def bitVal {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

def row {R : Type*} [CommRing R] (ω z a b c : R) : R :=
  let L := fun t => 1 + (ω - 1) * t
  L z * L z * L (z+a) * L (z+b) * L (z+c) *
    L (z+a+b) * L (z+a+c) * L (z+b+c) * L (z+a+b+c)

theorem sum_row {R : Type*} [CommRing R] [CharP R 2]
    (ω : R) (hω : ω ^ 2 + ω = 1) (a b c : Bool) :
    (∑ z : Bool, row ω (bitVal z) (bitVal a) (bitVal b) (bitVal c)) =
      if a || b || c then 1 else 0 := by
  have h3 : ω ^ 3 = 1 := by
    calc
      ω ^ 3 = ω ^ 2 * ω := by ring
      _ = (ω ^ 2 + ω) * ω + ω ^ 2 := by
        rw [add_mul, ← pow_two ω, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 := by rw [hω, one_mul, add_comm, hω]
  have hfalse : 1 + ω ^ 9 = 0 := by
    calc
      1 + ω ^ 9 = 1 + (ω ^ 3) ^ 3 := by ring
      _ = 0 := by rw [h3, one_pow, CharTwo.add_self_eq_zero]
  have htrue : ω ^ 4 + ω ^ 5 = 1 := by
    calc
      _ = ω ^ 3 * ω + ω ^ 3 * ω ^ 2 := by ring
      _ = 1 := by rw [h3, one_mul, one_mul, add_comm, hω]
  have hL : 1 + (ω - 1) = ω := by abel
  cases a <;> cases b <;> cases c <;>
    simp [row, bitVal, CharTwo.add_self_eq_zero, hL] <;>
    first | linear_combination hfalse | linear_combination htrue

theorem weighted_cnf_sum {E J R : Type*} [Fintype E] [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2] (ω : R) (hω : ω ^ 2 + ω = 1)
    (a b c : E → J → Bool) (weight : E → R) :
    (∑ e : E, ∑ z : J → Bool, weight e *
      ∏ j, row ω (bitVal (z j)) (bitVal (a e j)) (bitVal (b e j)) (bitVal (c e j))) =
    ∑ e : E, if ∀ j, (a e j || b e j || c e j) = true then weight e else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = weight e * ∏ j, ∑ z : Bool,
        row ω (bitVal z) (bitVal (a e j)) (bitVal (b e j)) (bitVal (c e j)) := by
      rw [Fintype.prod_sum, Finset.mul_sum]
    _ = weight e * ∏ j, (if a e j || b e j || c e j then (1 : R) else 0) := by
      simp only [sum_row ω hω]
    _ = _ := by
      by_cases h : ∀ j, (a e j || b e j || c e j) = true
      · simp [h]
      · obtain ⟨j, hj⟩ := Classical.not_forall.mp h
        rw [if_neg h]
        apply mul_eq_zero_of_right
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

def lin3 {R : Type*} [CommRing R] (u a b c : R) : R :=
  a + u * b + u ^ 2 * c

/-- The cubic norm realizes a clause with three linear factors and no
auxiliary bits. The identity also holds in polynomial algebras. -/
theorem norm_clause {R : Type*} [CommRing R] [CharP R 2]
    (u : R) (hu : u ^ 3 = u + 1) (a b c : Bool) :
    lin3 u (bitVal a) (bitVal b) (bitVal c) *
      lin3 (u ^ 2) (bitVal a) (bitVal b) (bitVal c) *
      lin3 (u ^ 4) (bitVal a) (bitVal b) (bitVal c) =
      if a || b || c then 1 else 0 := by
  have htwo : (2 : R) = 0 := by
    calc
      (2 : R) = 1 + 1 := by ring
      _ = 0 := CharTwo.add_self_eq_zero _
  have sqAdd (v w : R) : (v + w) ^ 2 = v ^ 2 + w ^ 2 := by
    simp [add_sq, htwo]
  have hbit (x : Bool) : (bitVal x : R) ^ 2 = bitVal x := by
    cases x <;> simp [bitVal]
  have hs (v : R) :
      (lin3 v (bitVal a) (bitVal b) (bitVal c)) ^ 2 =
        lin3 (v ^ 2) (bitVal a) (bitVal b) (bitVal c) := by
    simp only [lin3, sqAdd, mul_pow, hbit]
  have hnorm :
      lin3 u (bitVal a) (bitVal b) (bitVal c) *
        lin3 (u ^ 2) (bitVal a) (bitVal b) (bitVal c) *
        lin3 (u ^ 4) (bitVal a) (bitVal b) (bitVal c) =
        (lin3 u (bitVal a) (bitVal b) (bitVal c)) ^ 7 := by
    simp only [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hs (u ^ 2), ← hs u]
    ring
  rw [hnorm]
  have h4 : u ^ 4 = u ^ 2 + u := by
    calc
      _ = u * u ^ 3 := by ring
      _ = _ := by rw [hu]; ring
  have h5 : u ^ 5 = 1 + u + u ^ 2 := by
    calc
      _ = u * u ^ 4 := by ring
      _ = u ^ 3 + u ^ 2 := by rw [h4]; ring
      _ = _ := by rw [hu]; ring
  have h6 : u ^ 6 = u ^ 2 + 1 := by
    calc
      _ = (u ^ 3) ^ 2 := by ring
      _ = _ := by rw [hu, sqAdd, one_pow]
  have h7 : u ^ 7 = 1 := by
    calc
      _ = u * u ^ 6 := by ring
      _ = u ^ 3 + u := by rw [h6]; ring
      _ = (u + u) + 1 := by rw [hu]; ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
  have hpow (k : ℕ) : (u ^ k) ^ 7 = 1 := by
    rw [← pow_mul, Nat.mul_comm k 7, pow_mul, h7, one_pow]
  cases a <;> cases b <;> cases c
  · simp [lin3, bitVal]
  · simpa [lin3, bitVal] using hpow 2
  · simpa [lin3, bitVal] using hpow 1
  · simpa [lin3, bitVal, h4, add_comm] using hpow 4
  · simp [lin3, bitVal]
  · simpa [lin3, bitVal, h6, add_comm] using hpow 6
  · simpa [lin3, bitVal, hu, add_comm] using hpow 3
  · simpa [lin3, bitVal, h5, add_comm, add_left_comm, add_assoc] using hpow 5

theorem exists_norm_parameter :
    ∃ u : AlgebraicClosure (ZMod 2), u ^ 3 = u + 1 := by
  let K := AlgebraicClosure (ZMod 2)
  let p : Polynomial K := Polynomial.X ^ 3 - (Polynomial.X + 1)
  have hn : p.natDegree = 3 := by
    dsimp [p]
    compute_degree!
  have hp : p ≠ 0 := by
    intro hz
    simp [hz] at hn
  obtain ⟨u, hu⟩ : ∃ u : K, p.IsRoot u := by
    apply IsAlgClosed.exists_root
    all_goals norm_num [Polynomial.degree_eq_natDegree hp, hn, hp]
  refine ⟨u, sub_eq_zero.mp ?_⟩
  simpa [Polynomial.IsRoot, p] using hu

end AffineClause



end Problem
