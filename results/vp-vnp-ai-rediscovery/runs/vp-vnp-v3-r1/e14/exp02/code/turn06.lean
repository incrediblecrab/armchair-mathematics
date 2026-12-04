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

namespace WireJet

abbrev A (V : Type) := MvPolynomial V (ZMod 2)
abbrev T (V : Type) := Polynomial (A V)

noncomputable def scale {V : Type} : A V →ₐ[ZMod 2] T V :=
  aeval (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)

theorem unscale {V : Type} (p : A V) : (scale p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change (Polynomial.eval 1 (scale (MvPolynomial.C c))) = _
    simp [scale, Polynomial.algebraMap_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    simp [scale]

theorem scale_monomial {V : Type} (d : V →₀ ℕ) (c : ZMod 2) :
    ∃ a : A V, scale (monomial d c) =
      Polynomial.C a * Polynomial.X ^ (d.sum fun _ n => n) := by
  classical
  refine ⟨MvPolynomial.C c * ∏ v ∈ d.support, MvPolynomial.X v ^ d v, ?_⟩
  have hh (s : Finset V) : (∏ v ∈ s, (Polynomial.X : T V) ^ d v) =
      Polynomial.X ^ (∑ v ∈ s, d v) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, pow_add]
  rw [scale, aeval_monomial]
  change Polynomial.C (MvPolynomial.C c) *
    (∏ v ∈ d.support, (Polynomial.C (MvPolynomial.X v) * Polynomial.X) ^ d v) = _
  simp only [mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow,
    hh, Finsupp.sum, mul_assoc]

theorem high_zero {V : Type} (p : A V) (j : ℕ) (hj : p.totalDegree < j) :
    (scale p).coeff j = 0 := by
  classical
  calc
    _ = ∑ d ∈ p.support, (scale (monomial d (p.coeff d))).coeff j := by
      simpa only [map_sum, Polynomial.finset_sum_coeff] using
        congrArg (fun z : A V => (scale z).coeff j) p.as_sum
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨a, ha⟩ := scale_monomial d (p.coeff d)
      have hh := (le_totalDegree hd).trans_lt hj
      simp [ha, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hh.ne, hh.ne']

theorem recover {V : Type} (p : A V) (q : T V) (B : ℕ) (hp : p.totalDegree < B)
    (h : ∀ j < B, (scale p).coeff j = q.coeff j) :
    p = ∑ j ∈ Finset.range B, q.coeff j := by
  classical
  have hs : (scale p).support ⊆ Finset.range B := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra! hn
    exact (Polynomial.mem_support_iff.mp hj) (high_zero p j (hp.trans_le hn))
  calc
    p = (scale p).eval 1 := (unscale p).symm
    _ = ∑ j ∈ (scale p).support, (scale p).coeff j := by
      simp [Polynomial.eval_eq_sum, Polynomial.sum_def]
    _ = ∑ j ∈ Finset.range B, (scale p).coeff j := by
      apply Finset.sum_subset hs
      intro i _ hi
      simpa using hi
    _ = _ := Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj)

abbrev Jet (V : Type) (B : ℕ) := AdjoinRoot ((Polynomial.X : T V) ^ B)

noncomputable def cut (V : Type) (B : ℕ) : T V →+* Jet V B :=
  AdjoinRoot.mk ((Polynomial.X : T V) ^ B)

theorem nilpotent {V : Type} (B : ℕ) :
    (cut V B Polynomial.X) ^ B = 0 := by
  rw [← map_pow]
  exact AdjoinRoot.mk_self _

theorem recover_cut {V : Type} (p : A V) (q : T V) (B : ℕ) (hp : p.totalDegree < B)
    (h : cut V B (scale p) = cut V B q) :
    p = ∑ j ∈ Finset.range B, q.coeff j := by
  apply recover p q B hp
  have hz : cut V B (scale p - q) = 0 := by rw [map_sub, h, sub_self]
  have hi : scale p - q ∈ Ideal.span ({Polynomial.X ^ B} : Set (T V)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hd : (Polynomial.X : T V) ^ B ∣ scale p - q := Ideal.mem_span_singleton.mp hi
  intro j hj
  apply sub_eq_zero.mp
  rw [← Polynomial.coeff_sub]
  first
  | exact (Polynomial.X_pow_dvd_iff.mp hd) j hj
  | obtain ⟨a, ha⟩ := hd
    rw [ha, mul_comm]
    simp [Polynomial.coeff_mul_X_pow', Nat.not_le.mpr hj]

-- The constant term can be tested before applying the quotient map. No
-- characteristic assumption on a quotient algebra needs to be inferred.
private theorem frob {V : Type} (x y : T V) (k : ℕ) :
    (x+y)^(2^k) = x^(2^k) + y^(2^k) := by
  have h2 : (2 : T V) = 0 := by
    simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1 : T V)
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ 2 k, pow_mul, ih, add_sq, h2, zero_mul, add_zero]

theorem assignment_cap {V : Type} {r : ℕ} (e : Fin r → Bool) (k : ℕ)
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    let z := cut V (2^k) (scale (plugBits e p))
    z ^ (2*(2^k)) = z ^ (2^k) := by
  let B := 2^k
  let f := cut V B
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have hpow (z : T V) : (f z)^B = f (z^B) := (map_pow f z B).symm
  have hzero : (f Polynomial.X)^B = 0 := nilpotent B
  have h (q : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
      (f (scale (plugBits e q)))^B = 0 ∨ (f (scale (plugBits e q)))^B = 1 := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      have hc : c = 0 ∨ c = 1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) c
      rcases hc with rfl | rfl <;> simp [hB]
    | add p q hp hq =>
      rw [map_add, map_add, hpow, frob _ _ k, map_add, ← hpow, ← hpow]
      have h11 : (1 : Jet V B) + 1 = 0 := by
        simpa using congrArg f (CharTwo.add_self_eq_zero (1 : T V))
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp,hq,h11]
    | mul_X p v hp =>
      have hv : (f (scale (plugBits e (X v))))^B = 0 ∨
          (f (scale (plugBits e (X v))))^B = 1 := by
        cases v with
        | inl v => exact Or.inl (by simp [plugBits, scale, mul_pow, hzero])
        | inr i => cases he : e i <;> simp [plugBits, he, hB]
      simp only [map_mul, mul_pow]
      rcases hp with hp | hp <;> rcases hv with hv | hv <;> simp [hp,hv]
  change (f (scale (plugBits e p)))^(2*B) = _
  rw [two_mul, pow_add]
  rcases h p with H | H <;> simp [H]

end WireJet



end Problem
