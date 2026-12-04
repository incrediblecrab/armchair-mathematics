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
abbrev Jet (V : Type) (B : ℕ) := AdjoinRoot ((Polynomial.X : T V) ^ B)

noncomputable def scale {V : Type} : A V →ₐ[ZMod 2] T V :=
  aeval (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)

noncomputable def cut (V : Type) (B : ℕ) : T V →+* Jet V B :=
  AdjoinRoot.mk ((Polynomial.X : T V) ^ B)

noncomputable def assign {V : Type} {r : ℕ} (B : ℕ) (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →+* Jet V B :=
  ((cut V B).comp scale.toRingHom).comp (plugBits e).toRingHom

theorem coeffsum {V I : Type} (s : Finset I) (f : I → T V) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

theorem unscale {V : Type} (p : A V) : (scale p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [scale, Polynomial.algebraMap_apply]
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
      simpa only [map_sum, coeffsum] using
        congrArg (fun z : A V => (scale z).coeff j) p.as_sum
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨a, ha⟩ := scale_monomial d (p.coeff d)
      have hh := (le_totalDegree hd).trans_lt hj
      simp [ha, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hh.ne']

def readout {V : Type} (B : ℕ) (q : T V) : A V :=
  ∑ j ∈ Finset.range B, q.coeff j

theorem recover_cut {V : Type} (p : A V) (q : T V) (B : ℕ) (hp : p.totalDegree < B)
    (h : cut V B (scale p) = cut V B q) : p = readout B q := by
  classical
  have hz : cut V B (scale p - q) = 0 := by rw [map_sub, h, sub_self]
  have hi : scale p - q ∈ Ideal.span ({Polynomial.X ^ B} : Set (T V)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hd : (Polynomial.X : T V) ^ B ∣ scale p - q := Ideal.mem_span_singleton.mp hi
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
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      apply sub_eq_zero.mp
      rw [← Polynomial.coeff_sub]
      exact (Polynomial.X_pow_dvd_iff.mp hd) j (Finset.mem_range.mp hj)

private theorem frob {V : Type} (x y : T V) (k : ℕ) :
    (x+y)^(2^k) = x^(2^k) + y^(2^k) := by
  have h2 : (2 : T V) = 0 := by
    simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1 : T V)
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ 2 k, pow_mul, ih, add_sq, h2, zero_mul, add_zero]

theorem one_one (V : Type) (B : ℕ) : (1 : Jet V B) + 1 = 0 := by
  simpa using congrArg (cut V B) (CharTwo.add_self_eq_zero (1 : T V))

theorem assignment_cap {V : Type} {r : ℕ} (e : Fin r → Bool) (k : ℕ)
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (assign (2^k) e p) ^ (2*(2^k)) = (assign (2^k) e p) ^ (2^k) := by
  let B := 2^k
  let f := cut V B
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have hpow (z : T V) : (f z)^B = f (z^B) := (map_pow f z B).symm
  have hzero : (f Polynomial.X)^B = 0 := by
    rw [← map_pow]
    exact AdjoinRoot.mk_self
  have h (q : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
      (f (scale (plugBits e q)))^B = 0 ∨ (f (scale (plugBits e q)))^B = 1 := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      have hc : c = 0 ∨ c = 1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) c
      rcases hc with rfl | rfl <;> simp [hB]
    | add p q hp hq =>
      rw [map_add, map_add, hpow, frob _ _ k, map_add, ← hpow, ← hpow]
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp,hq,one_one]
    | mul_X p v hp =>
      have hv : (f (scale (plugBits e (X v))))^B = 0 ∨
          (f (scale (plugBits e (X v))))^B = 1 := by
        cases v with
        | inl v => exact Or.inl (by simp [plugBits, scale, mul_pow, hzero])
        | inr i => cases he : e i <;> simp [plugBits, he, hB]
      simp only [map_mul, mul_pow]
      rcases hp with hp | hp <;> rcases hv with hv | hv <;> simp [hp,hv]
  change (f (scale (plugBits e p)))^(2*B) = (f (scale (plugBits e p)))^B
  rw [two_mul, pow_add]
  rcases h p with H | H <;> simp [H]

def ix (b : ℕ) (hb : 0 < b) (n : ℕ) : Fin (2*b) :=
  if h : n < b then ⟨n, by omega⟩
  else ⟨b + (n-b)%b, by have := Nat.mod_lt (n-b) hb; omega⟩

theorem pow_ix {R : Type} [Monoid R] (z : R) (b : ℕ) (hb : 0 < b)
    (hz : z ^ (2*b) = z ^ b) (n : ℕ) : z^n = z^(ix b hb n).val := by
  by_cases hn : n < b
  · simp [ix, hn]
  · have hh : z^b * z^b = z^b := by simpa only [two_mul, pow_add] using hz
    have absorb (k : ℕ) : z^b * (z^b)^k = z^b := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, hh]
    have he : n = b + b*((n-b)/b) + (n-b)%b := by
      have := Nat.mod_add_div (n-b) b
      omega
    calc
      z^n = z^(b + b*((n-b)/b) + (n-b)%b) := congrArg (fun k : ℕ => z^k) he
      _ = z^(ix b hb n).val := by
        rw [pow_add, pow_add, pow_mul, absorb]
        simp only [ix, dif_neg hn, pow_add]

end WireJet

namespace WireContract

abbrev Row (R : Type) (K n : ℕ) := Fin n → Fin K → R

def merge {β : Type} {n : ℕ} (f : β → β → β) (z : Fin (n+2) → β) :
    Fin (n+1) → β :=
  Fin.cons (f (z 0) (z (Fin.succ 0))) (fun j => z j.succ.succ)

def split {R : Type} [Zero R] [One R] {K n : ℕ} (red : ℕ → Fin K) (h : Fin K)
    (u : Row R K (n+1)) : Row R K (n+2) :=
  Fin.cons (fun i => if h = i then 1 else 0)
    (Fin.cons (fun j => u 0 (red (h.val + j.val))) (fun j => u j.succ))

def blend {R : Type} [CommSemiring R] {K : ℕ} (red : ℕ → Fin K)
    (v w : Fin K → R) (i : Fin K) : R :=
  ∑ j ∈ Finset.range (i.val+1),
    (i.val.choose j : R) * (v (red j) * w (red (i.val-j)))

inductive Tape : ℕ → Type where
  | out : Tape 1
  | perm {n} (e : Fin n ≃ Fin n) (t : Tape n) : Tape n
  | copy {n} (t : Tape (n+2)) : Tape (n+1)
  | plus {n} (t : Tape (n+1)) : Tape (n+2)
  | times {n} (t : Tape (n+1)) : Tape (n+2)

def Tape.run {α : Type} [Add α] [Mul α] :
    {n : ℕ} → Tape n → (Fin n → α) → α
  | _, .out, z => z 0
  | _, .perm e t, z => t.run (fun j => z (e j))
  | _, .copy t, z => t.run (Fin.cons (z 0) z)
  | _, .plus t, z => t.run (merge (· + ·) z)
  | _, .times t, z => t.run (merge (· * ·) z)

def Tape.contract {R : Type} [CommSemiring R] {K : ℕ} (red : ℕ → Fin K) (one : Fin K) :
    {n : ℕ} → Tape n → Row R K n → R
  | _, .out, u => u 0 one
  | _, .perm e t, u => t.contract red one (fun j => u (e j))
  | _, .copy t, u => ∑ h : Fin K, t.contract red one (split red h u)
  | _, .plus t, u => t.contract red one (merge (blend red) u)
  | _, .times t, u => t.contract red one (merge (· * ·) u)

section
variable {α R Ω : Type} [CommSemiring α] [CommSemiring R] [Fintype Ω]
variable (φ : Ω → α →+* R) {K n : ℕ}

def joint (z : Fin n → α) (o : Ω) (d : Fin n → Fin K) : R :=
  ∏ j, φ o (z j) ^ (d j).val

def term (u : Row R K n) (d : Fin n → Fin K) : R := ∏ j, u j (d j)

def Represents {A : Type} [Fintype A] (z : Fin n → α) (u : A → Row R K n) : Prop :=
  ∀ d, (∑ o, joint φ z o d) = ∑ a, term (u a) d

variable {A : Type} [Fintype A] (red : ℕ → Fin K)
variable (cap : ∀ (o : Ω) (x : α) (j : ℕ), φ o x ^ j = φ o x ^ (red j).val)

include cap in
private theorem copy_ok (z : Fin (n+1) → α) (u : A → Row R K (n+1))
    (ok : Represents φ z u) :
    Represents φ (Fin.cons (z 0) z) (fun a : A × Fin K => split red a.2 (u a.1)) := by
  classical
  intro d
  let i := d 0
  let j := d (Fin.succ 0)
  let ds : Fin n → Fin K := fun b => d b.succ.succ
  let Z (o : Ω) := ∏ b : Fin n, φ o (z b.succ) ^ (ds b).val
  let U (a : A) := ∏ b : Fin n, u a b.succ (ds b)
  have H := ok (Fin.cons (red (i.val+j.val)) ds)
  simp only [joint, term, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at H
  simp only [joint, term, split, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_prod_type]
  change (∑ o, φ o (z 0)^i.val * (φ o (z 0)^j.val * Z o)) =
    ∑ a, ∑ h : Fin K, (if h = i then (1 : R) else 0) *
      (u a 0 (red (h.val + j.val)) * U a)
  calc
    _ = ∑ o, φ o (z 0) ^ (red (i.val+j.val)).val * Z o := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← mul_assoc, ← pow_add, cap o (z 0) (i.val+j.val)]
    _ = ∑ a, u a 0 (red (i.val+j.val)) * U a := H
    _ = _ := by simp [ite_mul]

private theorem times_ok (z : Fin (n+2) → α) (u : A → Row R K (n+2))
    (ok : Represents φ z u) :
    Represents φ (merge (· * ·) z) (fun a => merge (· * ·) (u a)) := by
  intro d
  simpa only [joint, term, merge, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    map_mul, mul_pow, Pi.mul_apply, mul_assoc] using
    ok (Fin.cons (d 0) (Fin.cons (d 0) (fun j => d j.succ)))

include cap in
private theorem plus_ok (z : Fin (n+2) → α) (u : A → Row R K (n+2))
    (ok : Represents φ z u) :
    Represents φ (merge (· + ·) z) (fun a => merge (blend red) (u a)) := by
  classical
  intro d
  let i := d 0
  let ds : Fin n → Fin K := fun b => d b.succ
  let x := z 0
  let y := z (Fin.succ 0)
  let Z (o : Ω) := ∏ b : Fin n, φ o (z b.succ.succ) ^ (ds b).val
  let U (a : A) := ∏ b : Fin n, u a b.succ.succ (ds b)
  let v (a : A) := u a 0
  let w (a : A) := u a (Fin.succ 0)
  let c (j : ℕ) : R := i.val.choose j
  have H (p q : Fin K) :
      (∑ o, φ o x ^ p.val * (φ o y ^ q.val * Z o)) =
        ∑ a, v a p * (w a q * U a) := by
    simpa only [joint, term, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      using ok (Fin.cons p (Fin.cons q ds))
  simp only [joint, term, merge, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add]
  change (∑ o, (φ o x + φ o y)^i.val * Z o) =
    ∑ a, blend red (v a) (w a) i * U a
  calc
    _ = ∑ o, ∑ j ∈ Finset.range (i.val+1), c j *
        (φ o x ^ (red j).val * (φ o y ^ (red (i.val-j)).val * Z o)) := by
      apply Finset.sum_congr rfl
      intro o _
      rw [add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [cap o x j, cap o y (i.val-j)]
      dsimp [c]
      ac_rfl
    _ = ∑ j ∈ Finset.range (i.val+1), ∑ o, c j *
        (φ o x ^ (red j).val * (φ o y ^ (red (i.val-j)).val * Z o)) :=
      Finset.sum_comm
    _ = ∑ j ∈ Finset.range (i.val+1), ∑ a, c j *
        (v a (red j) * (w a (red (i.val-j)) * U a)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← Finset.mul_sum, H]
    _ = ∑ a, ∑ j ∈ Finset.range (i.val+1), c j *
        (v a (red j) * (w a (red (i.val-j)) * U a)) := Finset.sum_comm
    _ = _ := by simp only [blend, Finset.sum_mul, mul_assoc, c]

private theorem perm_ok (e : Fin n ≃ Fin n) (z : Fin n → α) (u : A → Row R K n)
    (ok : Represents φ z u) :
    Represents φ (fun j => z (e j)) (fun a j => u a (e j)) := by
  classical
  intro d
  have hp (o : Ω) : joint φ (fun j => z (e j)) o d =
      joint φ z o (fun j => d (e.symm j)) := by
    unfold joint
    simpa using e.prod_comp (fun j => φ o (z j) ^ (d (e.symm j)).val)
  have ht (a : A) : term (fun j => u a (e j)) d =
      term (u a) (fun j => d (e.symm j)) := by
    unfold term
    simpa using e.prod_comp (fun j => u a j (d (e.symm j)))
  simpa only [hp, ht] using ok (fun j => d (e.symm j))

include cap in
theorem Tape.contract_correct (one : Fin K) (h1 : one.val = 1) (t : Tape n) :
    ∀ (A : Type) [Fintype A] (z : Fin n → α) (u : A → Row R K n),
      Represents φ z u → (∑ o, φ o (t.run z)) = ∑ a, t.contract red one (u a) := by
  induction t with
  | out =>
    intro A _ z u ok
    simpa [Tape.run, Tape.contract, joint, term, h1, Fin.prod_univ_succ] using
      ok (fun _ => one)
  | perm e t ih =>
    intro A _ z u ok
    exact ih A _ _ (perm_ok φ e z u ok)
  | copy t ih =>
    intro A _ z u ok
    simpa only [Tape.run, Tape.contract, Fintype.sum_prod_type] using
      ih (A × Fin K) _ _ (copy_ok φ red cap z u ok)
  | plus t ih =>
    intro A _ z u ok
    exact ih A _ _ (plus_ok φ red cap z u ok)
  | times t ih =>
    intro A _ z u ok
    exact ih A _ _ (times_ok φ z u ok)

end

theorem Tape.contract_map {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {K n : ℕ} (red : ℕ → Fin K) (one : Fin K) (t : Tape n) :
    ∀ u : Row R K n, f (t.contract red one u) =
      t.contract red one (fun j i => f (u j i)) := by
  classical
  induction t with
  | out => intro u; rfl
  | perm e t ih => intro u; exact ih _
  | copy t ih =>
    intro u
    simp only [Tape.contract, map_sum, ih]
    apply Finset.sum_congr rfl
    intro h _
    apply congrArg (t.contract red one)
    funext w i
    refine Fin.cases ?_ (fun w => ?_) w
    · by_cases he : h = i <;> simp [split, he]
    · refine Fin.cases ?_ (fun b => ?_) w <;> rfl
  | plus t ih =>
    intro u
    simp only [Tape.contract, ih]
    apply congrArg (t.contract red one)
    funext w i
    refine Fin.cases ?_ (fun _ => rfl) w
    simp [merge, blend]
  | times t ih =>
    intro u
    simp only [Tape.contract, ih]
    apply congrArg (t.contract red one)
    funext w i
    refine Fin.cases ?_ (fun _ => rfl) w
    exact map_mul f _ _

open WireJet

noncomputable def inputs {V : Type} (r : ℕ) {l : ℕ} (v : Fin l → A V) :
    Fin (r+l) → MvPolynomial (V ⊕ Fin r) (ZMod 2) :=
  Fin.addCases (fun i => X (.inr i)) (fun j => rename Sum.inl (v j))

noncomputable def rows {V : Type} (r K : ℕ) {l : ℕ} (v : Fin l → A V) :
    Row (WireJet.T V) K (r+l) :=
  Fin.addCases (fun _ i => if i.val = 0 then 0 else 1)
    (fun j i => (scale (v j)) ^ i.val)

private theorem assign_bit {V : Type} {r : ℕ} (B : ℕ) (e : Fin r → Bool) (i : Fin r) :
    assign (V := V) B e (X (.inr i)) = if e i then 1 else 0 := by
  cases he : e i <;> simp [assign, plugBits, he]

private theorem assign_visible {V : Type} {r : ℕ} (B : ℕ) (e : Fin r → Bool) (p : A V) :
    assign B e (rename Sum.inl p) = cut V B (scale p) := by
  have H : plugBits e (rename Sum.inl p) = p := by
    induction p using MvPolynomial.induction_on <;> simp_all [plugBits]
  change cut V B (scale (plugBits e (rename Sum.inl p))) = _
  rw [H]

private theorem bit_factor {R : Type} [CommSemiring R] (h11 : (1:R)+1=0)
    {r : ℕ} (d : Fin r → ℕ) :
    (∑ e : Fin r → Bool, ∏ i, (if e i then (1:R) else 0) ^ d i) =
      ∏ i, if d i = 0 then 0 else 1 := by
  classical
  let f (i : Fin r) (b : Bool) : R := (if b then 1 else 0)^d i
  calc
    _ = ∏ i, ∑ b : Bool, f i b := by
      change (∑ e : Fin r → Bool, ∏ i, f i (e i)) = _
      first | exact (Fintype.prod_sum f).symm | rw [Fintype.prod_sum]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : d i = 0 <;> simp [f, Fintype.sum_bool, h, h11]

theorem seed_correct {V : Type} (r K B : ℕ) {l : ℕ} (v : Fin l → A V) :
    Represents (assign B) (inputs r v)
      (fun (_ : Unit) j i => cut V B (rows r K v j i)) := by
  classical
  intro d
  simp only [joint, term, Fintype.sum_unique, Fin.prod_univ_add, inputs, rows,
    Fin.addCases_left, Fin.addCases_right, assign_bit, assign_visible, apply_ite,
    map_zero, map_one, map_pow, ← Finset.sum_mul]
  rw [bit_factor (one_one V B)]

theorem Tape.extract_eq {V : Type} {r l : ℕ} (t : Tape (r+l))
    (v : Fin l → A V) (b : ℕ) (B : ℕ) (hb : 0 < B) (hB : B = 2^b)
    (hd : (∑ e : Fin r → Bool, plugBits e (t.run (inputs r v))).totalDegree < B) :
    (∑ e : Fin r → Bool, plugBits e (t.run (inputs r v))) =
      readout B (t.contract (ix B hb) ⟨1, by omega⟩ (rows r (2*B) v)) := by
  let one : Fin (2*B) := ⟨1, by omega⟩
  have cap (e : Fin r → Bool) (x : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (j : ℕ) :
      (assign B e x)^j = (assign B e x)^(ix B hb j).val := by
    apply pow_ix _ B hb _ j
    subst B
    exact assignment_cap e b x
  apply recover_cut _ _ B hd
  calc
    _ = ∑ e : Fin r → Bool, assign B e (t.run (inputs r v)) := by
      simp only [map_sum, assign, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
    _ = t.contract (ix B hb) one (fun j i => cut V B (rows r (2*B) v j i)) := by
      simpa only [Fintype.sum_unique] using
        (Tape.contract_correct (assign B) (ix B hb) cap one rfl t Unit _ _
          (seed_correct r (2*B) B v))
    _ = _ := (Tape.contract_map (cut V B) (ix B hb) one t (rows r (2*B) v)).symm

end WireContract

namespace WirePool

abbrev A (V : Type) := MvPolynomial V (ZMod 2)
variable {V : Type}

inductive Gate (S : Set (A V)) : A V → Prop where
  | var (v : V) : Gate S (X v)
  | const (a : ZMod 2) : Gate S (C a)
  | add {p q} : p ∈ S → q ∈ S → Gate S (p + q)
  | mul {p q} : p ∈ S → q ∈ S → Gate S (p * q)

theorem Gate.mono {S T : Set (A V)} (hst : S ⊆ T) {p} (h : Gate S p) :
    Gate T p := by
  cases h with
  | var v => exact .var v
  | const a => exact .const a
  | add hp hq => exact .add (hst hp) (hst hq)
  | mul hp hq => exact .mul (hst hp) (hst hq)

def seen (l : ℕ → A V) (n : ℕ) : Set (A V) := {p | ∃ j < n, l j = p}

def Pool (n : ℕ) (S : Set (A V)) : Prop :=
  ∃ l : ℕ → A V, (∀ i < n, Gate (seen l i) (l i)) ∧ S ⊆ seen l n

theorem Pool.shrink {n} {S T : Set (A V)} (h : Pool n S) (ht : T ⊆ S) :
    Pool n T := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨l, hl, ht.trans hs⟩

theorem Pool.append {n} {S : Set (A V)} {p} (h : Pool n S) (hg : Gate S p) :
    Pool (n+1) (insert p S) := by
  classical
  obtain ⟨l, hl, hs⟩ := h
  let l' : ℕ → A V := fun j => if j < n then l j else p
  have keep (i : ℕ) (hi : i ≤ n) : seen l i ⊆ seen l' i := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, hj, if_pos (hj.trans_le hi)⟩
  refine ⟨l', ?_, ?_⟩
  · intro j hj
    by_cases hjn : j < n
    · simpa only [l', if_pos hjn] using (hl j hjn).mono (keep j hjn.le)
    · have he : j = n := by omega
      subst j
      simpa only [l', lt_irrefl, if_false] using hg.mono (hs.trans (keep n le_rfl))
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨n, by omega, if_neg (Nat.lt_irrefl _)⟩
    · obtain ⟨j, hj, hjq⟩ := keep n le_rfl (hs hq)
      exact ⟨j, by omega, hjq⟩

theorem Pool.pad {s t} {S : Set (A V)} (h : Pool s S) (hle : s ≤ t) : Pool t S := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact (ih.append (.const 0)).shrink (Set.subset_insert _ _)

theorem Pool.computes {n} {S : Set (A V)} (h : Pool n S) {p} (hp : p ∈ S) :
    Computes p n := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hp⟩
  intro i hi
  generalize he : l i = q at *
  have hg : Gate (seen l i) q := he ▸ hl i hi
  cases hg with
  | var v => exact Or.inl ⟨v, rfl⟩
  | const a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | add ha hb =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, rfl⟩))
  | mul ha hb =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, rfl⟩))

def Build (cost : ℕ) (S T : Set (A V)) : Prop :=
  ∀ (n : ℕ) (B : Set (A V)), S ⊆ B → Pool n B → Pool (n+cost) (B ∪ T)

theorem Build.cheap {S T : Set (A V)} (ht : T ⊆ S) : Build 0 S T := by
  intro n B hB hn
  exact hn.shrink (Set.union_subset (fun _ hx => hx) (ht.trans hB))

theorem Build.gate {S : Set (A V)} {p} (hg : Gate S p) : Build 1 S {p} := by
  intro n B hB hn
  apply (hn.append (hg.mono hB)).shrink
  rintro q (hq | hq)
  · exact Set.mem_insert_of_mem _ hq
  · exact Set.mem_insert_iff.mpr (Or.inl hq)

theorem Build.adjust {s t} {S T S' T' : Set (A V)} (h : Build s S T)
    (hc : s ≤ t) (hs : S ⊆ S') (ht : T' ⊆ T) : Build t S' T' := by
  intro n B hB hn
  exact ((h n B (hs.trans hB) hn).shrink (Set.union_subset_union_right B ht)).pad
    (Nat.add_le_add_left hc n)

theorem Build.seq {a b} {S T U : Set (A V)} (h : Build a S T)
    (g : Build b (S ∪ T) U) : Build (a+b) S (T ∪ U) := by
  intro n B hB hn
  simpa only [Nat.add_assoc, Set.union_assoc] using
    g (n+a) (B ∪ T) (Set.union_subset_union_left T hB) (h n B hB hn)

theorem Build.both {a b} {S T U : Set (A V)} (h : Build a S T)
    (g : Build b S U) : Build (a+b) S (T ∪ U) :=
  h.seq (g.adjust le_rfl Set.subset_union_left (fun _ hx => hx))

theorem Build.bin {a b} {S : Set (A V)} {p q z : A V}
    (h : Build a S {p}) (g : Build b S {q})
    (op : ∀ B : Set (A V), p ∈ B → q ∈ B → Gate B z) :
    Build (a+b+1) S {z} := by
  have hh := h.both g
  have hpq : Gate (S ∪ ({p} ∪ {q})) z :=
    op _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  exact (hh.seq (Build.gate hpq)).adjust le_rfl (fun _ hx => hx) Set.subset_union_right

theorem Build.collect {I : Type} {S : Set (A V)} (t : Finset I)
    (p : I → A V) (c : ℕ) (h : ∀ i ∈ t, Build c S {p i}) :
    Build (t.card*c) S (p '' (↑t : Set I)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    apply Build.adjust (Build.cheap (S := S) (T := ∅) (by simp)) (by simp)
      (fun _ hx => hx)
    simp
  | @insert i t hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    apply (h₁.both h₂).adjust (by simp [hi, Nat.succ_mul, Nat.add_comm]) (fun _ hx => hx)
    rintro _ ⟨j, hj, rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl rfl
    · exact Or.inr ⟨_, hj, rfl⟩

theorem Build.sum {I : Type} {S : Set (A V)} (t : Finset I)
    (p : I → A V) (c : ℕ) (h : ∀ i ∈ t, Build c S {p i}) :
    Build (1+t.card*(c+1)) S {∑ i ∈ t, p i} := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (Build.gate (Gate.const (V := V) (S := S) 0))
  | @insert i t hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hg := h₁.bin h₂ (fun _ hp hq => Gate.add hp hq)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul]
    exact hg.adjust (by omega) (fun _ hx => hx) (fun _ hx => hx)

end WirePool

namespace WireContract

open WireJet
open WirePool (Build Pool Gate)
variable {V : Type} {K n B : ℕ}

private theorem readout_sum {I : Type} (s : Finset I) (f : I → WireJet.T V) :
    readout B (∑ i ∈ s, f i) = ∑ i ∈ s, readout B (f i) := by
  simp only [readout, coeffsum]
  exact Finset.sum_comm

def Holds (S : Set (WireJet.A V)) (B : ℕ) (u : Row (WireJet.T V) K n) : Prop :=
  ∀ w i j, j < B → (u w i).coeff j ∈ S

def mc (B : ℕ) := 1 + B*2
def ac (K B : ℕ) := 1 + K*((1+mc B+1)+1)

private theorem mul_entry {S : Set (WireJet.A V)} (p q : WireJet.T V) (j : ℕ) (hj : j < B)
    (hp : ∀ a < B, p.coeff a ∈ S) (hq : ∀ a < B, q.coeff a ∈ S) :
    Build (mc B) S {(p*q).coeff j} := by
  classical
  rw [Polynomial.coeff_mul]
  have card : (Finset.antidiagonal j).card = j+1 := by simp
  have h (ab : ℕ × ℕ) (hab : ab ∈ Finset.antidiagonal j) :
      Build 1 S {p.coeff ab.1 * q.coeff ab.2} := by
    have he : ab.1 + ab.2 = j := Finset.mem_antidiagonal.mp hab
    exact WirePool.Build.gate (.mul (hp _ (by omega)) (hq _ (by omega)))
  apply (WirePool.Build.sum (Finset.antidiagonal j)
    (fun ab : ℕ × ℕ => p.coeff ab.1 * q.coeff ab.2) 1 h).adjust
      (by rw [card]; dsimp [mc]; omega) (fun _ hx => hx) (fun _ hx => hx)

private theorem add_entry {S : Set (WireJet.A V)} (red : ℕ → Fin K) (v w : Fin K → WireJet.T V)
    (i : Fin K) (j : ℕ) (hj : j < B)
    (hv : ∀ i a, a < B → (v i).coeff a ∈ S) (hw : ∀ i a, a < B → (w i).coeff a ∈ S) :
    Build (ac K B) S {(blend red v w i).coeff j} := by
  classical
  rw [blend, coeffsum]
  have h (a : ℕ) : Build (1+mc B+1) S
      {((i.val.choose a : WireJet.T V) * (v (red a) * w (red (i.val-a)))).coeff j} := by
    let c := i.val.choose a
    have hc : (i.val.choose a : WireJet.T V) = Polynomial.C (c : WireJet.A V) := by simp [c]
    rw [hc, Polynomial.coeff_C_mul]
    have hconst : Build 1 S {(c : WireJet.A V)} := by
      simpa using (WirePool.Build.gate (WirePool.Gate.const (S := S) (c : ZMod 2)))
    exact hconst.bin (mul_entry _ _ j hj (hv _) (hw _)) (fun _ hp hq => .mul hp hq)
  apply (WirePool.Build.sum (Finset.range (i.val+1)) _ _ (fun a _ => h a)).adjust
    ?_ (fun _ hx => hx) (fun _ hx => hx)
  simp only [Finset.card_range, ac]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _

private def cells (B : ℕ) (v : Fin K → WireJet.T V) : Set (WireJet.A V) :=
  Set.range fun ij : Fin K × Fin B => (v ij.1).coeff ij.2.val

private theorem advance {S : Set (WireJet.A V)} (v : Fin K → WireJet.T V)
    (u : Row (WireJet.T V) K n) (h0 : (0 : WireJet.A V) ∈ S) (h1 : (1 : WireJet.A V) ∈ S)
    (hu : Holds S B u) {c rest : ℕ} {p : WireJet.A V}
    (h : ∀ i (j : Fin B), Build c S {(v i).coeff j.val})
    (next : ∀ (U : Set (WireJet.A V)), 0 ∈ U → 1 ∈ U →
      Holds U B (Fin.cons v u) → Build rest U {p}) :
    Build ((K*B)*c+rest) S {p} := by
  classical
  have hc : Build ((K*B)*c) S (cells B v) := by
    simpa [cells] using WirePool.Build.collect (Finset.univ : Finset (Fin K × Fin B))
      (fun ij => (v ij.1).coeff ij.2.val) c (fun ij _ => h ij.1 ij.2)
  have hn := next (S ∪ cells B v) (Or.inl h0) (Or.inl h1) (by
    intro w i j hj
    refine Fin.cases ?_ (fun b => ?_) w
    · exact Or.inr ⟨(i,⟨j,hj⟩),rfl⟩
    · exact Or.inl (hu b i j hj))
  exact (hc.seq hn).adjust le_rfl (fun _ hx => hx) Set.subset_union_right

def Tape.gas (K B : ℕ) : {n : ℕ} → Tape n → ℕ
  | _, .out => 1+B
  | _, .perm _ t => t.gas K B
  | _, .copy t => 1+K*(t.gas K B+1)
  | _, .plus t => (K*B)*ac K B + t.gas K B
  | _, .times t => (K*B)*mc B + t.gas K B

theorem Tape.contract_build (red : ℕ → Fin K) (one : Fin K) (t : Tape n) (B : ℕ) :
    ∀ (u : Row (WireJet.T V) K n) (S : Set (WireJet.A V)), 0 ∈ S → 1 ∈ S → Holds S B u →
      Build (t.gas K B) S {readout B (t.contract red one u)} := by
  classical
  induction t with
  | out =>
    intro u S _ _ hu
    simpa [Tape.gas, Tape.contract, readout] using WirePool.Build.sum (Finset.range B)
      (fun j => (u 0 one).coeff j) 0 (fun j hj =>
        WirePool.Build.cheap (Set.singleton_subset_iff.mpr (hu 0 one j (Finset.mem_range.mp hj))))
  | perm e t ih =>
    intro u S h0 h1 hu
    exact ih _ S h0 h1 (fun w => hu (e w))
  | copy t ih =>
    intro u S h0 h1 hu
    simp only [Tape.contract, readout_sum, Tape.gas]
    have hh (h : Fin K) : Holds S B (split red h u) := by
      intro w i j hj
      refine Fin.cases ?_ (fun w => ?_) w
      · change ((if h = i then (1 : WireJet.T V) else 0).coeff j) ∈ S
        by_cases he : h = i <;> by_cases hjz : j = 0 <;>
          simp [he, hjz, Polynomial.coeff_one, h0, h1]
      · refine Fin.cases ?_ (fun b => ?_) w
        · exact hu 0 _ j hj
        · exact hu b.succ _ j hj
    simpa only [Finset.card_univ, Fintype.card_fin] using WirePool.Build.sum Finset.univ
      (fun h => readout B (t.contract red one (split red h u))) (t.gas K B)
      (fun h _ => ih _ S h0 h1 (hh h))
  | plus t ih =>
    intro u S h0 h1 hu
    apply advance (blend red (u 0) (u (Fin.succ 0))) (fun j => u j.succ.succ) h0 h1
      (fun w => hu w.succ.succ)
    · intro i j
      exact add_entry red _ _ i j.val j.isLt (hu 0) (hu (Fin.succ 0))
    · exact ih _
  | times t ih =>
    intro u S h0 h1 hu
    apply advance ((u 0) * (u (Fin.succ 0))) (fun j => u j.succ.succ) h0 h1
      (fun w => hu w.succ.succ)
    · intro i j
      exact mul_entry _ _ j.val j.isLt (hu 0 i) (hu (Fin.succ 0) i)
    · exact ih _

def Tape.copies : {n : ℕ} → Tape n → ℕ
  | _, .out => 0
  | _, .perm _ t => t.copies
  | _, .copy t => t.copies+1
  | _, .plus t => t.copies
  | _, .times t => t.copies

def Tape.steps : {n : ℕ} → Tape n → ℕ
  | _, .out => 0
  | _, .perm _ t => t.steps
  | _, .copy t => t.steps+1
  | _, .plus t => t.steps+1
  | _, .times t => t.steps+1

def overhead (K B : ℕ) := 1+B + (1+K) + (K*B)*ac K B + (K*B)*mc B

theorem Tape.gas_bound (t : Tape n) (K B : ℕ) (hK : 0 < K) :
    t.gas K B ≤ ((t.steps+1)*overhead K B)*K^t.copies := by
  let C := overhead K B
  change t.gas K B ≤ ((t.steps+1)*C)*K^t.copies
  have hinit : 1+B ≤ C := by dsimp [C, overhead]; omega
  have hcopy : 1+K ≤ C := by dsimp [C, overhead]; omega
  have hplus : K*B*ac K B ≤ C := by dsimp [C, overhead]; omega
  have htimes : K*B*mc B ≤ C := by dsimp [C, overhead]; omega
  induction t with
  | out => simpa [Tape.gas, Tape.steps, Tape.copies] using hinit
  | perm e t ih => exact ih
  | copy t ih =>
    have hp : 1 ≤ K^t.copies := pow_pos hK _
    have hdom : 1+K ≤ C*K^t.copies*K := by
      calc
        _ ≤ C := hcopy
        _ = C*1*1 := by simp
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left C hp) hK
    change 1+K*(t.gas K B+1) ≤ _
    calc
      _ ≤ 1+K*(((t.steps+1)*C)*K^t.copies+1) := by gcongr
      _ = (((t.steps+1)*C)*K^t.copies)*K + (1+K) := by ring
      _ ≤ (((t.steps+1)*C)*K^t.copies)*K + C*K^t.copies*K :=
        Nat.add_le_add_left hdom _
      _ = _ := by simp only [Tape.steps, Tape.copies, pow_succ]; ring
  | plus t ih =>
    have hp : 1 ≤ K^t.copies := pow_pos hK _
    have hdom : K*B*ac K B ≤ C*K^t.copies :=
      hplus.trans (by simpa using Nat.mul_le_mul_left C hp)
    calc
      _ ≤ C*K^t.copies + ((t.steps+1)*C)*K^t.copies := Nat.add_le_add hdom ih
      _ = _ := by simp only [Tape.steps, Tape.copies]; ring
  | times t ih =>
    have hp : 1 ≤ K^t.copies := pow_pos hK _
    have hdom : K*B*mc B ≤ C*K^t.copies :=
      htimes.trans (by simpa using Nat.mul_le_mul_left C hp)
    calc
      _ ≤ C*K^t.copies + ((t.steps+1)*C)*K^t.copies := Nat.add_le_add hdom ih
      _ = _ := by simp only [Tape.steps, Tape.copies]; ring

theorem Tape.extract_from_pool {r l : ℕ} (t : Tape (r+l)) (v : Fin l → WireJet.A V)
    (b B : ℕ) (hb : 0 < B) (hB : B = 2^b)
    (hd : (∑ e : Fin r → Bool, plugBits e (t.run (inputs r v))).totalDegree < B)
    (S : Set (WireJet.A V)) {s : ℕ} (hs : Pool s S) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (hu : Holds S B (rows r (2*B) v)) :
    Computes (∑ e : Fin r → Bool, plugBits e (t.run (inputs r v)))
      (s + ((t.steps+1)*overhead (2*B) B)*(2*B)^t.copies) := by
  rw [t.extract_eq v b B hb hB hd]
  let one : Fin (2*B) := ⟨1, by omega⟩
  have H := (t.contract_build (ix B hb) one B (rows r (2*B) v) S h0 h1 hu)
    s S (fun _ hx => hx) hs
  exact (H.pad (Nat.add_le_add_left (t.gas_bound (2*B) B (by omega)) s)).computes
    (Or.inr rfl)

end WireContract



end Problem
