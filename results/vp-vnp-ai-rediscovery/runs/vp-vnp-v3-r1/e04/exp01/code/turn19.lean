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

namespace UniversalVerifier

structure Weights (I A : Type) where
  bias : ℕ → A
  input : ℕ → I → A
  lin : ℕ → ℕ → A
  quad : ℕ → ℕ → ℕ → A

def Weights.transport {I A B : Type} (w : Weights I A) (φ : A → B) : Weights I B where
  bias t := φ (w.bias t)
  input t v := φ (w.input t v)
  lin t i := φ (w.lin t i)
  quad t i j := φ (w.quad t i j)

def newLayer {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) (t : ℕ) (H : ℕ → ℕ → A) (k : ℕ) : A :=
  (if k = 0 then ∑ v, w.input t v * x v else 0) +
    (∑ i ∈ Finset.range t, w.lin t i * H i k) +
    ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
      w.quad t i j * ∑ a ∈ Finset.range k, H i a * H j (k - 1 - a)

def history {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) : ℕ → ℕ → ℕ → A
  | 0 => fun _ _ => 0
  | t + 1 => fun i k =>
      if i = t then newLayer w x t (history w x t) k else history w x t i k

def readout {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (w : Weights I A) (x : I → A) (sel : Fin s → A) : A :=
  ∑ t : Fin s, sel t * (w.bias t + ∑ k ∈ Finset.range d, history w x s t k)

theorem readout_onehot {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (w : Weights I A) (x : I → A) (o : Fin s) :
    readout s d w x (fun t => if t = o then 1 else 0) =
      w.bias o + ∑ k ∈ Finset.range d, history w x s o k := by
  classical
  unfold readout
  rw [Finset.sum_eq_single o]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem history_map {I A B : Type} [Fintype I] [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (w : Weights I A) (x : I → A) (t i k : ℕ) :
    φ (history w x t i k) =
      history (w.transport φ) (fun v => φ (x v)) t i k := by
  induction t generalizing i k with
  | zero => simp [history]
  | succ t ih =>
    by_cases hi : i = t
    · subst i
      by_cases hk : k = 0 <;>
        simp [history, newLayer, Weights.transport, hk, map_sum, ih]
    · simp [history, hi, ih]

noncomputable def scaleInputs {I R : Type} [CommSemiring R] :
    MvPolynomial I R →+* Polynomial (MvPolynomial I R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)

@[simp] theorem scaleInputs_C {I R : Type} [CommSemiring R] (a : R) :
    scaleInputs (MvPolynomial.C a : MvPolynomial I R) =
      Polynomial.C (MvPolynomial.C a) := by simp [scaleInputs]

@[simp] theorem scaleInputs_X {I R : Type} [CommSemiring R] (i : I) :
    scaleInputs (MvPolynomial.X i : MvPolynomial I R) =
      Polynomial.C (MvPolynomial.X i) * Polynomial.X := by simp [scaleInputs]

theorem scaleInputs_eval_one {I R : Type} [CommSemiring R] (p : MvPolynomial I R) :
    (scaleInputs p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [Polynomial.eval_add, hp, hq]
  | mul_X p v hp => simp [Polynomial.eval_mul, hp]

theorem scaleInputs_coeff_zero {I R : Type} [CommSemiring R] (p : MvPolynomial I R) :
    (scaleInputs p).coeff 0 = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [Polynomial.mul_coeff_zero]

theorem scaleInputs_monomial {I R : Type} [CommSemiring R] (d : I →₀ ℕ) (a : R) :
    scaleInputs (monomial d a) =
      Polynomial.C (monomial d a) * Polynomial.X ^ d.sum (fun _ n => n) := by
  classical
  rw [scaleInputs, MvPolynomial.eval₂Hom_monomial]
  change Polynomial.C (C a) *
      (∏ i ∈ d.support, (Polynomial.C (X i) * Polynomial.X) ^ d i) =
    Polynomial.C (monomial d a) * Polynomial.X ^ (∑ i ∈ d.support, d i)
  rw [MvPolynomial.monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow,
    Finset.prod_pow_eq_pow_sum, mul_assoc]

theorem polyCoeff_sum {I A : Type} [CommSemiring A] (s : Finset I)
    (f : I → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp [hj, ih]

theorem scaleInputs_high_coeff {I R : Type} [CommSemiring R] (p : MvPolynomial I R)
    {k : ℕ} (hk : p.totalDegree < k) : (scaleInputs p).coeff k = 0 := by
  classical
  calc
    _ = (scaleInputs (∑ d ∈ p.support, monomial d (p.coeff d))).coeff k :=
      congrArg (fun q : MvPolynomial I R => (scaleInputs q).coeff k) p.as_sum
    _ = 0 := by
      rw [map_sum, polyCoeff_sum]
      apply Finset.sum_eq_zero
      intro d hd
      have hne : d.sum (fun _ n => n) ≠ k := ne_of_lt ((le_totalDegree hd).trans_lt hk)
      simp [scaleInputs_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Ne.symm hne]

theorem reconstruct {I R : Type} [CommSemiring R] (p : MvPolynomial I R)
    (m : ℕ) (hd : p.totalDegree ≤ m) :
    C (constantCoeff p) + ∑ k ∈ Finset.range m, (scaleInputs p).coeff (k + 1) = p := by
  classical
  have he : (∑ j ∈ Finset.range (m + 1),
      Polynomial.monomial j ((scaleInputs p).coeff j)) = scaleInputs p := by
    apply Polynomial.ext
    intro k
    rw [polyCoeff_sum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hk : k < m + 1
    · simp [Finset.sum_ite_eq', hk]
    · have hz := scaleInputs_high_coeff p (k := k) (by omega)
      simp [Finset.sum_ite_eq', hk, hz]
  let φ := Polynomial.evalRingHom (1 : MvPolynomial I R)
  calc
    _ = ∑ j ∈ Finset.range (m + 1), (scaleInputs p).coeff j := by
      rw [Finset.sum_range_succ', scaleInputs_coeff_zero, add_comm]
    _ = φ (∑ j ∈ Finset.range (m + 1),
        Polynomial.monomial j ((scaleInputs p).coeff j)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ = (Polynomial.monomial j ((scaleInputs p).coeff j)).eval 1
      simp [Polynomial.eval_monomial]
    _ = p := by rw [he]; exact scaleInputs_eval_one p

theorem coeff_mul_endpoints {A : Type} [CommSemiring A]
    (p q : Polynomial A) (k : ℕ) :
    (p * q).coeff (k + 1) =
      p.coeff 0 * q.coeff (k + 1) + q.coeff 0 * p.coeff (k + 1) +
        ∑ a ∈ Finset.range k, p.coeff (a + 1) * q.coeff (k - 1 - a + 1) := by
  have hc (n : ℕ) : (p * q).coeff n =
      ∑ a ∈ Finset.range (n + 1), p.coeff a * q.coeff (n - a) := by
    rw [Polynomial.coeff_mul]
    apply Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
  let f (a : ℕ) := p.coeff a * q.coeff (k + 1 - a)
  have hm : (∑ a ∈ Finset.range k, f (a + 1)) =
      ∑ a ∈ Finset.range k, p.coeff (a + 1) * q.coeff (k - 1 - a + 1) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hak := Finset.mem_range.mp ha
    have he : k + 1 - (a + 1) = k - 1 - a + 1 := by omega
    simp only [f, he]
  rw [hc]
  change (∑ a ∈ Finset.range (k + 1 + 1), f a) = _
  rw [Finset.sum_range_succ f (k + 1), Finset.sum_range_succ' f k, hm]
  simp only [f, Nat.sub_zero, Nat.sub_self]
  ac_rfl

theorem scaled_product_gate {I R : Type} [CommSemiring R]
    (p q : MvPolynomial I R) (k : ℕ) :
    (scaleInputs (p * q)).coeff (k + 1) =
      C (constantCoeff q) * (scaleInputs p).coeff (k + 1) +
      C (constantCoeff p) * (scaleInputs q).coeff (k + 1) +
        ∑ a ∈ Finset.range k,
          (scaleInputs p).coeff (a + 1) * (scaleInputs q).coeff (k - 1 - a + 1) := by
  rw [map_mul, coeff_mul_endpoints, scaleInputs_coeff_zero, scaleInputs_coeff_zero]
  ac_rfl

inductive Shape (I : Type) (t : ℕ) where
  | var (v : I)
  | scalar
  | plus (i j : Fin t)
  | times (i j : Fin t)

def Shape.OK {I R : Type} [CommSemiring R] {t : ℕ}
    (d : Shape I t) (l : ℕ → MvPolynomial I R) : Prop :=
  match d with
  | .var v => l t = X v
  | .scalar => ∃ a, l t = C a
  | .plus i j => l t = l i + l j
  | .times i j => l t = l i * l j

theorem shapes_of_computes {I R : Type} [CommSemiring R] {p : MvPolynomial I R}
    {s : ℕ} (hp : Computes p s) :
    ∃ (l : ℕ → MvPolynomial I R) (g : (t : ℕ) → Shape I t) (o : Fin s),
      l o = p ∧ ∀ t < s, (g t).OK l := by
  classical
  obtain ⟨l, hl, o, ho, he⟩ := hp
  have hex (t : ℕ) : ∃ d : Shape I t, t < s → d.OK l := by
    by_cases ht : t < s
    · rcases hl t ht with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨.var v, fun _ => h⟩
      · exact ⟨.scalar, fun _ => ⟨a, h⟩⟩
      · exact ⟨.plus ⟨i, hi⟩ ⟨j, hj⟩, fun _ => h⟩
      · exact ⟨.times ⟨i, hi⟩ ⟨j, hj⟩, fun _ => h⟩
    · exact ⟨.scalar, fun h => (ht h).elim⟩
  exact ⟨l, fun t => (hex t).choose, ⟨o, ho⟩, he, fun t => (hex t).choose_spec⟩

noncomputable def shapeWeights {I A : Type} [CommSemiring A]
    (g : (t : ℕ) → Shape I t) (c : ℕ → A) : Weights I A := by
  classical
  exact {
    bias := c
    input := fun t u => match g t with
      | .var v => if u = v then 1 else 0
      | _ => 0
    lin := fun t h => match g t with
      | .plus i j =>
        (if h = i.val then 1 else 0) + (if h = j.val then 1 else 0)
      | .times i j =>
        (if h = i.val then c j else 0) + (if h = j.val then c i else 0)
      | _ => 0
    quad := fun t h z => match g t with
      | .times i j => if h = i.val then (if z = j.val then 1 else 0) else 0
      | _ => 0 }

private theorem mapIf {A B : Type} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (P : Prop) [Decidable P] (a b : A) :
    φ (if P then a else b) = if P then φ a else φ b := by
  by_cases h : P <;> simp [h]

theorem shapeWeights_transport {I A B : Type} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (g : (t : ℕ) → Shape I t) (c : ℕ → A) :
    (shapeWeights g c).transport φ = shapeWeights g (fun t => φ (c t)) := by
  classical
  unfold Weights.transport shapeWeights
  congr 1
  · funext t u
    cases hg : g t <;> simp only [hg, mapIf, map_zero, map_one]
  · funext t u
    cases hg : g t <;> simp only [hg, mapIf, map_zero, map_one, map_add]
  · funext t u v
    cases hg : g t <;> simp only [hg, mapIf, map_zero, map_one]

theorem layer_specializes {I R : Type} [Fintype I] [CommSemiring R]
    (l : ℕ → MvPolynomial I R) (g : (t : ℕ) → Shape I t)
    (t k : ℕ) (ok : (g t).OK l) (H : ℕ → ℕ → MvPolynomial I R)
    (hH : ∀ i : Fin t, ∀ a, H i a = (scaleInputs (l i)).coeff (a + 1)) :
    newLayer (shapeWeights g (fun u => C (constantCoeff (l u)))) X t H k =
      (scaleInputs (l t)).coeff (k + 1) := by
  classical
  cases h : g t with
  | var v =>
    rw [h] at ok
    change l t = X v at ok
    rw [ok]
    by_cases hk : k = 0 <;>
      simp [newLayer, shapeWeights, h, ite_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_C, hk, Finset.sum_ite_eq']
  | scalar =>
    rw [h] at ok
    obtain ⟨a, ha⟩ := ok
    rw [ha]
    simp [newLayer, shapeWeights, h]
  | plus i j =>
    rw [h] at ok
    change l t = l i + l j at ok
    rw [ok, map_add scaleInputs (l i) (l j), Polynomial.coeff_add]
    simp [newLayer, shapeWeights, h, add_mul, ite_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', i.isLt, j.isLt, hH]
  | times i j =>
    rw [h] at ok
    change l t = l i * l j at ok
    rw [ok, scaled_product_gate]
    simp [newLayer, shapeWeights, h, add_mul, ite_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', i.isLt, j.isLt, hH]

theorem specialized_history {I R : Type} [Fintype I] [CommSemiring R]
    (l : ℕ → MvPolynomial I R) (g : (t : ℕ) → Shape I t)
    (s : ℕ) (hg : ∀ t < s, (g t).OK l) (t : ℕ) (ht : t ≤ s) (i : ℕ) (hi : i < t) (k : ℕ) :
    history (shapeWeights g (fun u => C (constantCoeff (l u)))) X t i k =
      (scaleInputs (l i)).coeff (k + 1) := by
  induction t generalizing i k with
  | zero => omega
  | succ t ih =>
    by_cases he : i = t
    · subst i
      simp only [history]
      apply layer_specializes l g t k (hg t (by omega))
      intro j a
      exact ih (by omega) j j.isLt a
    · simp only [history, if_neg he]
      exact ih (by omega) i (by omega) k

theorem realizes_readout {I R : Type} [Fintype I] [CommSemiring R]
    {p : MvPolynomial I R} {s d : ℕ} (hp : Computes p s) (hd : p.totalDegree ≤ d) :
    ∃ (w : Weights I R) (o : Fin s),
      readout s d (w.transport (C : R →+* MvPolynomial I R)) X
        (fun t => if t = o then 1 else 0) = p := by
  obtain ⟨l, g, o, ho, hg⟩ := shapes_of_computes hp
  refine ⟨shapeWeights g (fun t => constantCoeff (l t)), o, ?_⟩
  rw [readout_onehot, shapeWeights_transport]
  change C (constantCoeff (l o)) + _ = p
  calc
    _ = C (constantCoeff (l o)) + ∑ k ∈ Finset.range d, (scaleInputs (l o)).coeff (k + 1) := by
      apply congrArg (C (constantCoeff (l o)) + ·)
      exact Finset.sum_congr rfl fun k _ =>
        specialized_history l g s hg s (le_refl _) o o.isLt k
    _ = l o := reconstruct _ d (by simpa only [ho] using hd)
    _ = p := ho

inductive Atom (s : ℕ) (I : Type) where
  | bias (t : Fin (s + 1))
  | input (t : Fin (s + 1)) (v : I)
  | lin (t i : Fin (s + 1))
  | quad (t i j : Fin (s + 1))
  | select (o : Fin s)
  deriving Fintype

def slot (s t : ℕ) : Fin (s + 1) :=
  ⟨min t s, Nat.lt_succ_of_le (min_le_right _ _)⟩

def atomWeights {I A : Type} (s : ℕ) (a : Atom s I → A) : Weights I A where
  bias t := a (.bias (slot s t))
  input t v := a (.input (slot s t) v)
  lin t i := a (.lin (slot s t) (slot s i))
  quad t i j := a (.quad (slot s t) (slot s i) (slot s j))

def value {I A : Type} {s : ℕ} (w : Weights I A) (sel : Fin s → A) : Atom s I → A
  | .bias t => w.bias t
  | .input t v => w.input t v
  | .lin t i => w.lin t i
  | .quad t i j => w.quad t i j
  | .select t => sel t

def core {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (a : Atom s I → A) (x : I → A) : A :=
  readout s d (atomWeights s a) x (fun t => a (.select t))

theorem newLayer_row_congr {I A : Type} [Fintype I] [CommSemiring A]
    (w w' : Weights I A) (x : I → A) (t : ℕ) (H : ℕ → ℕ → A) (k : ℕ)
    (hu : ∀ v, w.input t v = w'.input t v)
    (hl : ∀ i < t, w.lin t i = w'.lin t i)
    (hq : ∀ i < t, ∀ j < t, w.quad t i j = w'.quad t i j) :
    newLayer w x t H k = newLayer w' x t H k := by
  unfold newLayer
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · rw [show w.input t = w'.input t from funext hu]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hl i (Finset.mem_range.mp hi)]
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hq i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]

theorem value_history {I A : Type} [Fintype I] [CommSemiring A] {s : ℕ}
    (w : Weights I A) (sel : Fin s → A) (x : I → A) (t : ℕ) (ht : t ≤ s) :
    history (atomWeights s (value w sel)) x t = history w x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t ≤ s := by omega
    have row (H : ℕ → ℕ → A) (k : ℕ) :
        newLayer (atomWeights s (value w sel)) x t H k = newLayer w x t H k := by
      apply newLayer_row_congr
      · intro v
        simp [atomWeights, value, slot, min_eq_left ht']
      · intro i hi
        simp [atomWeights, value, slot, min_eq_left ht', min_eq_left (hi.le.trans ht')]
      · intro i hi j hj
        simp [atomWeights, value, slot, min_eq_left ht', min_eq_left (hi.le.trans ht'),
          min_eq_left (hj.le.trans ht')]
    funext i k
    simp only [history, ih ht', row]

theorem core_value {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (w : Weights I A) (sel : Fin s → A) (x : I → A) :
    core s d (value w sel) x = readout s d w x sel := by
  unfold core readout
  rw [value_history w sel x s (le_refl _)]
  apply Finset.sum_congr rfl
  intro t _
  change sel t * (w.bias (min t.val s) + _) = _
  rw [min_eq_left t.isLt.le]

theorem core_map {I A B : Type} [Fintype I] [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (s d : ℕ) (a : Atom s I → A) (x : I → A) :
    φ (core s d a x) = core s d (fun z => φ (a z)) (fun v => φ (x v)) := by
  simp only [core, readout, map_sum, map_mul, map_add, history_map]
  rfl

noncomputable def genericPoly (I R : Type) [Fintype I] [CommSemiring R] (s d : ℕ) :
    MvPolynomial (Atom s I ⊕ I) R :=
  core s d (fun a => X (.inl a)) (fun v => X (.inr v))

theorem generic_specializes {I R A : Type} [Fintype I] [CommSemiring R]
    [CommSemiring A] [Algebra R A] (s d : ℕ)
    (w : Weights I A) (sel : Fin s → A) (x : I → A) :
    aeval (Sum.elim (value w sel) x) (genericPoly I R s d) = readout s d w x sel := by
  let θ : Atom s I ⊕ I → A := Sum.elim (value w sel) x
  let φ : MvPolynomial (Atom s I ⊕ I) R →ₐ[R] A := aeval θ
  change φ.toRingHom (core s d (fun a => X (.inl a)) (fun v => X (.inr v))) = _
  rw [core_map]
  have ha : (fun a : Atom s I => φ.toRingHom (X (.inl a))) = value w sel := by
    funext a
    simp [φ, θ]
  have hx : (fun v : I => φ.toRingHom (X (.inr v))) = x := by
    funext v
    simp [φ, θ]
  rw [ha, hx, core_value]

theorem generic_scalar_realization {I R : Type} [Fintype I] [CommSemiring R]
    {s d : ℕ} (p : MvPolynomial I R) (hp : Computes p s) (hd : p.totalDegree ≤ d) :
    ∃ c : Atom s I → R,
      aeval (Sum.elim (fun a => C (c a)) X) (genericPoly I R s d) = p := by
  classical
  obtain ⟨w, o, h⟩ := realizes_readout hp hd
  let sel : Fin s → R := fun t => if t = o then 1 else 0
  let sel' : Fin s → MvPolynomial I R := fun t => if t = o then 1 else 0
  let w' := w.transport (C : R →+* MvPolynomial I R)
  refine ⟨value w sel, ?_⟩
  have hv : (fun a : Atom s I => (C (value w sel a) : MvPolynomial I R)) = value w' sel' := by
    funext a
    cases a with
    | bias t => rfl
    | input t v => rfl
    | lin t i => rfl
    | quad t i j => rfl
    | select t => by_cases ht : t = o <;> simp [value, sel, sel', ht]
  rw [hv, generic_specializes]
  exact h

abbrev Slots (m : ℕ) := Fin m ⊕ Fin m
abbrev Public (A : Type) (m : ℕ) := A ⊕ (Fin m ⊕ Fin m)
abbrev Params (m : ℕ) := Atom m (Slots m)

def wire {A : Type} {m : ℕ} : A ⊕ Slots m → Public A m ⊕ Fin m
  | .inl a => .inl (.inl a)
  | .inr (.inl v) => .inl (.inr (.inl v))
  | .inr (.inr j) => .inr j

noncomputable def masked {A F : Type} [CommRing F] {m : ℕ}
    (q : MvPolynomial (A ⊕ Slots m) F) : MvPolynomial (Public A m ⊕ Fin m) F :=
  (∏ j : Fin m, (1 - X (.inl (.inr (.inr j))) * X (.inr j))) * rename wire q

noncomputable def verifier (F : Type) [Field F] (m : ℕ) :
    MvPolynomial (Public (Params m) m ⊕ Fin m) F :=
  masked (genericPoly (Slots m) F m m)

noncomputable def plug {V J R : Type} [CommSemiring R] (e : J → Bool) :
    MvPolynomial (V ⊕ J) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun j => if e j then 1 else 0)

noncomputable def bitSum {V J R : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (p : MvPolynomial (V ⊕ J) R) : MvPolynomial V R :=
  ∑ e : J → Bool, plug e p

noncomputable def U (F : Type) [Field F] : Family F where
  vars m := Public (Params m) m
  poly m := bitSum (verifier F m)

noncomputable def padCoeff {J K : Type} (A : Type) [Zero A] [One A] (ι : J ↪ K) (k : K) : A := by
  classical
  exact if k ∈ Set.range ι then 0 else 1

noncomputable def padMask {V J K R : Type} [CommRing R] [Fintype K] (ι : J ↪ K) :
    MvPolynomial (V ⊕ K) R :=
  ∏ k : K, (1 - C (padCoeff R ι k) * X (.inr k))

noncomputable def liftFree {V W K R : Type} [CommSemiring R] (θ : V → MvPolynomial W R) :
    MvPolynomial (V ⊕ K) R →ₐ[R] MvPolynomial (W ⊕ K) R :=
  aeval (Sum.elim (fun v => rename Sum.inl (θ v)) (fun k => X (.inr k)))

noncomputable def decode {V K F : Type} [CommSemiring F] (ι : V ↪ K) (k : K) :
    MvPolynomial V F := by
  classical
  exact if h : ∃ v, ι v = k then X h.choose else C 0

@[simp] theorem decode_image {V K F : Type} [CommSemiring F] (ι : V ↪ K) (v : V) :
    decode (F := F) ι (ι v) = X v := by
  classical
  have hv : ∃ z, ι z = ι v := ⟨v, rfl⟩
  simp only [decode, dif_pos hv]
  rw [ι.injective hv.choose_spec]

theorem decode_leaf {V K F : Type} [CommSemiring F] (ι : V ↪ K) (k : K) :
    (∃ v, decode (F := F) ι k = X v) ∨ ∃ c, decode (F := F) ι k = C c := by
  classical
  unfold decode
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

noncomputable def routing {A V J F : Type} [CommRing F] {m : ℕ}
    (c : A → F) (ι : V ↪ Fin m) (κ : J ↪ Fin m) : Public A m → MvPolynomial V F
  | .inl a => C (c a)
  | .inr (.inl i) => decode ι i
  | .inr (.inr j) => C (padCoeff F κ j)

noncomputable def slotEval {V F : Type} [CommRing F] {m : ℕ} (ι : V ↪ Fin m) :
    Slots m → MvPolynomial (V ⊕ Fin m) F :=
  Sum.elim (fun v => rename Sum.inl (decode ι v)) (fun j => X (.inr j))

theorem slotEval_recovers {V J F : Type} [CommRing F] {m : ℕ}
    (ι : V ↪ Fin m) (κ : J ↪ Fin m) (g : MvPolynomial (V ⊕ J) F) :
    aeval (slotEval ι) (rename (Sum.map ι κ) g) = rename (Sum.map id κ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases i <;> simp [slotEval]

theorem routed_core {A V J F : Type} [CommRing F] {m : ℕ}
    (c : A → F) (ι : V ↪ Fin m) (κ : J ↪ Fin m) (q : MvPolynomial (A ⊕ Slots m) F) :
    liftFree (routing c ι κ) (rename wire q) =
      aeval (slotEval ι) (aeval (Sum.elim (fun a => C (c a)) X) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [liftFree]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p z hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    rcases z with a | (i | j) <;> simp [wire, routing, slotEval, liftFree]

theorem masked_fixed_projection {A V J F : Type} [CommRing F] {m : ℕ}
    (ι : V ↪ Fin m) (κ : J ↪ Fin m)
    (q : MvPolynomial (A ⊕ Slots m) F) (g : MvPolynomial (V ⊕ J) F)
    (hr : ∃ c : A → F, aeval (Sum.elim (fun a => C (c a)) X) q = rename (Sum.map ι κ) g) :
    ∃ θ : Public A m → MvPolynomial V F,
      (∀ u, (∃ v, θ u = X v) ∨ ∃ a, θ u = C a) ∧
        liftFree θ (masked q) = padMask κ * rename (Sum.map id κ) g := by
  obtain ⟨c, hc⟩ := hr
  refine ⟨routing c ι κ, ?_, ?_⟩
  · rintro (a | (i | j))
    · exact Or.inr ⟨c a, rfl⟩
    · exact decode_leaf ι i
    · exact Or.inr ⟨padCoeff F κ j, rfl⟩
  · unfold masked
    rw [map_mul, routed_core, hc, slotEval_recovers]
    congr 1
    unfold padMask
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp [liftFree, routing]

noncomputable def extendBits {J K : Type} (ι : J ↪ K) (b : J → Bool) (k : K) : Bool := by
  classical
  exact if h : ∃ j, ι j = k then b h.choose else false

@[simp] theorem extendBits_at {J K : Type} (ι : J ↪ K) (b : J → Bool) (j : J) :
    extendBits ι b (ι j) = b j := by
  classical
  have h : ∃ i, ι i = ι j := ⟨j, rfl⟩
  simp only [extendBits, dif_pos h]
  rw [ι.injective h.choose_spec]

theorem extendBits_characterization {J K : Type} (ι : J ↪ K) (e : K → Bool) (b : J → Bool) :
    e = extendBits ι b ↔ (∀ k, k ∉ Set.range ι → e k = false) ∧ (fun j => e (ι j)) = b := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun k hk => ?_, funext (extendBits_at ι b)⟩
    exact dif_neg hk
  · rintro ⟨hpad, rfl⟩
    funext k
    by_cases hk : k ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hk
      simp
    · have hnot : ¬∃ j, ι j = k := hk
      simp [extendBits, hnot, hpad k hk]

theorem masked_padding_sum {J K A : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    [CommRing A] (ι : J ↪ K) (f : (J → Bool) → A) :
    (∑ e : K → Bool, ((∏ k : K, (1 - padCoeff A ι k * (if e k then 1 else 0))) *
      f (fun j => e (ι j)))) = ∑ b : J → Bool, f b := by
  classical
  calc
    _ = ∑ e : K → Bool, ∑ b : J → Bool, if e = extendBits ι b then f b else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases good : ∀ k, k ∉ Set.range ι → e k = false
      · have hm : (∏ k : K, (1 - padCoeff A ι k * (if e k then 1 else 0))) = 1 := by
          apply Finset.prod_eq_one
          intro k _
          by_cases h : k ∈ Set.range ι
          · simp [padCoeff, h]
          · simp [padCoeff, h, good k h]
        let b₀ := fun j => e (ι j)
        have he : e = extendBits ι b₀ := (extendBits_characterization ι e b₀).mpr ⟨good, rfl⟩
        rw [hm, one_mul, Finset.sum_eq_single b₀]
        · rw [if_pos he]
        · intro b _ hb
          exact if_neg (fun h => hb ((extendBits_characterization ι e b).mp h).2.symm)
        · simp
      · have bad : ∃ k, k ∉ Set.range ι ∧ e k ≠ false := by
          push Not at good
          exact good
        obtain ⟨k, hk, hke⟩ := bad
        have hkt : e k = true := by cases h : e k <;> simp_all
        have hm : (∏ j : K, (1 - padCoeff A ι j * (if e j then 1 else 0))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          simp [padCoeff, hk, hkt]
        rw [hm, zero_mul]
        symm
        exact Finset.sum_eq_zero fun b _ => if_neg (fun h => good ((extendBits_characterization ι e b).mp h).1)
    _ = ∑ b : J → Bool, ∑ e : K → Bool, if e = extendBits ι b then f b else 0 :=
      Finset.sum_comm
    _ = _ := by simp [Finset.sum_ite_eq']

@[simp] theorem plug_rename_inl {V K R : Type} [CommSemiring R]
    (e : K → Bool) (q : MvPolynomial V R) :
    plug e (rename (Sum.inl : V → V ⊕ K) q) = q := by
  induction q using MvPolynomial.induction_on <;> simp_all [plug]

@[simp] theorem plug_X_inl {V K R : Type} [CommSemiring R] (e : K → Bool) (v : V) :
    plug e (X (.inl v) : MvPolynomial (V ⊕ K) R) = X v := by simp [plug]

@[simp] theorem liftFree_X_inl {V W K R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (v : V) :
    liftFree θ (X (.inl v) : MvPolynomial (V ⊕ K) R) = rename Sum.inl (θ v) := by
  simp [liftFree]

theorem plug_liftFree {V W K R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (e : K → Bool) (q : MvPolynomial (V ⊕ K) R) :
    plug e (liftFree θ q) = aeval θ (plug e q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [liftFree, plug]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    cases i with
    | inl v => simp
    | inr k => cases h : e k <;> simp [liftFree, plug, h]

theorem bitSum_liftFree {V W K R : Type} [CommSemiring R] [Fintype K] [DecidableEq K]
    (θ : V → MvPolynomial W R) (q : MvPolynomial (V ⊕ K) R) :
    bitSum (liftFree θ q) = aeval θ (bitSum q) := by
  simp [bitSum, plug_liftFree, map_sum]

theorem plug_padMask {V J K R : Type} [CommRing R] [Fintype K] (ι : J ↪ K) (e : K → Bool) :
    plug e (padMask (V := V) (R := R) ι) =
      ∏ k : K, (1 - padCoeff (MvPolynomial V R) ι k * (if e k then 1 else 0)) := by
  classical
  unfold padMask
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k ∈ Set.range ι <;> simp [plug, padCoeff, hk]

theorem plug_rename_bits {V J K R : Type} [CommSemiring R] (ι : J ↪ K)
    (e : K → Bool) (g : MvPolynomial (V ⊕ J) R) :
    plug e (rename (Sum.map id ι) g) = plug (fun j => e (ι j)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [plug]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases v <;> simp [plug]

theorem bitSum_padded {V J K R : Type} [CommRing R] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] (ι : J ↪ K) (g : MvPolynomial (V ⊕ J) R) :
    bitSum (padMask ι * rename (Sum.map id ι) g) = bitSum g := by
  unfold bitSum
  simp only [map_mul, plug_padMask, plug_rename_bits]
  exact masked_padding_sum ι fun b => plug b g

noncomputable def embedSlots {V : Type} [Fintype V] {m : ℕ} (hv : Fintype.card V ≤ m) : V ↪ Fin m :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hv)

theorem masked_sum_projects {A V F : Type} [CommRing F] [Fintype V] {m r : ℕ}
    (q : MvPolynomial (A ⊕ Slots m) F) (g : MvPolynomial (V ⊕ Fin r) F)
    (hu : ∀ p : MvPolynomial (Slots m) F, Computes p m → p.totalDegree ≤ m →
      ∃ c : A → F, aeval (Sum.elim (fun a => C (c a)) X) q = p)
    (hv : Fintype.card V + r ≤ m) (hs : Computes g m) (hd : g.totalDegree ≤ m) :
    ∃ θ : Public A m → MvPolynomial V F,
      (∀ u, (∃ v, θ u = X v) ∨ ∃ a, θ u = C a) ∧
      aeval θ (bitSum (masked q)) = bitSum g := by
  classical
  let ι : V ↪ Fin m := embedSlots (by omega)
  let κ : Fin r ↪ Fin m := Fin.castLEEmb (by omega)
  obtain ⟨θ, hθ, he⟩ := masked_fixed_projection ι κ q g
    (hu _ (computes_rename (Sum.map ι κ) hs) ((MvPolynomial.totalDegree_rename_le _ _).trans hd))
  exact ⟨θ, hθ, by rw [← bitSum_liftFree, he, bitSum_padded]⟩

def CoversSums {F : Type} [Field F] (u : Family F) : Prop :=
  ∀ (m r : ℕ) (V : Type) [Fintype V] (g : MvPolynomial (V ⊕ Fin r) F),
    Fintype.card V + r ≤ m → Computes g m → g.totalDegree ≤ m →
      ∃ θ : u.vars m → MvPolynomial V F,
        (∀ v, (∃ i, θ v = X i) ∨ ∃ c, θ v = C c) ∧
        aeval θ (u.poly m) = bitSum g

theorem U_covers (F : Type) [Field F] : CoversSums (U F) := by
  intro m r V inst g hv hs hd
  exact masked_sum_projects (genericPoly (Slots m) F m m) g
    (fun p hp hdeg => generic_scalar_realization p hp hdeg) hv hs hd

namespace Circuit

variable {V R : Type} [CommSemiring R]
local notation "Pol" => MvPolynomial V R

def GateAt (l : ℕ → Pol) (k : ℕ) (p : Pol) : Prop :=
  (∃ v, p = X v) ∨ (∃ a, p = C a) ∨
    (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j)

structure Tape (V R : Type) [CommSemiring R] where
  size : ℕ
  l : ℕ → MvPolynomial V R
  valid : ∀ k < size, GateAt l k (l k)

def Tape.Has (T : Tape V R) (p : Pol) : Prop := ∃ i < T.size, T.l i = p

structure Grow (T U : Tape V R) (a : ℕ) : Prop where
  bound : U.size ≤ T.size + a
  keep : ∀ ⦃p⦄, T.Has p → U.Has p

theorem Grow.refl (T : Tape V R) : Grow T T 0 :=
  ⟨by simp, by intro p hp; exact hp⟩

theorem Grow.trans {T U W : Tape V R} {a b : ℕ} (h : Grow T U a) (g : Grow U W b) :
    Grow T W (a + b) :=
  ⟨by have := h.bound; have := g.bound; omega, by intro p hp; exact g.keep (h.keep hp)⟩

theorem Grow.weaken {T U : Tape V R} {a b : ℕ} (h : Grow T U a) (hab : a ≤ b) :
    Grow T U b := ⟨h.bound.trans (Nat.add_le_add_left hab _), h.keep⟩

theorem tack (T : Tape V R) (p : Pol) (h : GateAt T.l T.size p) :
    ∃ U, Grow T U 1 ∧ U.Has p := by
  let l' : ℕ → Pol := fun i => if i < T.size then T.l i else p
  have preserve (k : ℕ) (hk : k ≤ T.size) (q : Pol) (hq : GateAt T.l k q) :
      GateAt l' k q := by
    rcases hq with h | h | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa [l', hi.trans_le hk, hj.trans_le hk] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa [l', hi.trans_le hk, hj.trans_le hk] using he⟩))
  let U : Tape V R := {
    size := T.size + 1
    l := l'
    valid := by
      intro k hk
      by_cases hlt : k < T.size
      · simpa only [l', if_pos hlt] using preserve k hlt.le (T.l k) (T.valid k hlt)
      · have he : k = T.size := by omega
        subst k
        simpa [l'] using preserve T.size le_rfl p h }
  refine ⟨U, ⟨le_rfl, ?_⟩, T.size, Nat.lt_succ_self _, by simp [U, l']⟩
  rintro q ⟨i, hi, he⟩
  exact ⟨i, hi.trans (Nat.lt_succ_self _), by simpa [U, l', hi] using he⟩

theorem tack_add (T : Tape V R) {p q : Pol} (hp : T.Has p) (hq : T.Has q) :
    ∃ U, Grow T U 1 ∧ U.Has (p + q) := by
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := hq
  exact tack T _ (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩)))

theorem tack_mul (T : Tape V R) {p q : Pol} (hp : T.Has p) (hq : T.Has q) :
    ∃ U, Grow T U 1 ∧ U.Has (p * q) := by
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := hq
  exact tack T _ (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)))

inductive Local (S : Pol → Prop) : ℕ → Pol → Prop
  | saved {p} : S p → Local S 0 p
  | var (v : V) : Local S 1 (X v)
  | scalar (a : R) : Local S 1 (C a)
  | add {a b p q} : Local S a p → Local S b q → Local S (a + b + 1) (p + q)
  | mul {a b p q} : Local S a p → Local S b q → Local S (a + b + 1) (p * q)
  | weaken {a b p} : Local S a p → a ≤ b → Local S b p

theorem Local.compile {S : Pol → Prop} {a : ℕ} {p : Pol} (h : Local S a p) :
    ∀ T : Tape V R, (∀ q, S q → T.Has q) → ∃ U, Grow T U a ∧ U.Has p := by
  induction h with
  | saved hp => exact fun T ready => ⟨T, Grow.refl T, ready _ hp⟩
  | var v => exact fun T _ => tack T _ (Or.inl ⟨v, rfl⟩)
  | scalar c => exact fun T _ => tack T _ (Or.inr (Or.inl ⟨c, rfl⟩))
  | add _ _ ih ih' =>
    intro T ready
    obtain ⟨U, hu, hp⟩ := ih T ready
    obtain ⟨W, hw, hq⟩ := ih' U (fun q h => hu.keep (ready q h))
    obtain ⟨Z, hz, hout⟩ := tack_add W (hw.keep hp) hq
    exact ⟨Z, (hu.trans hw).trans hz, hout⟩
  | mul _ _ ih ih' =>
    intro T ready
    obtain ⟨U, hu, hp⟩ := ih T ready
    obtain ⟨W, hw, hq⟩ := ih' U (fun q h => hu.keep (ready q h))
    obtain ⟨Z, hz, hout⟩ := tack_mul W (hw.keep hp) hq
    exact ⟨Z, (hu.trans hw).trans hz, hout⟩
  | weaken _ hab ih =>
    intro T ready
    obtain ⟨U, hu, hp⟩ := ih T ready
    exact ⟨U, hu.weaken hab, hp⟩

theorem Local.compileMany {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) (T : Tape V R) (ready : ∀ q, S q → T.Has q) :
    ∃ U, Grow T U (js.card * a) ∧ ∀ j ∈ js, U.Has (f j) := by
  classical
  induction js using Finset.induction_on with
  | empty => exact ⟨T, by simpa using Grow.refl T, by simp⟩
  | @insert j js hj ih =>
    obtain ⟨U, hu, hold⟩ := ih fun i hi => h i (by simp [hi])
    obtain ⟨W, hw, hnew⟩ := (h j (by simp)).compile U (fun q hq => hu.keep (ready q hq))
    refine ⟨W, ?_, ?_⟩
    · simpa [hj, Nat.succ_mul] using hu.trans hw
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hnew
      · exact hw.keep (hold i hi)

def agg (n a : ℕ) := 1 + n * (a + 1)
def bin (a b : ℕ) := a + b + 1

theorem Local.sum {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (agg js.card a) (∑ j ∈ js, f j) := by
  classical
  unfold agg
  induction js using Finset.induction_on with
  | empty => simpa using (Local.scalar (S := S) (0 : R))
  | @insert j js hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    apply ((h j (by simp)).add (ih fun i hi => h i (by simp [hi]))).weaken
    rw [Nat.add_mul]
    omega

theorem Local.sum_le {J : Type} {S : Pol → Prop} {js : Finset J} {f : J → Pol} {a n : ℕ}
    (hn : js.card ≤ n) (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (agg n a) (∑ j ∈ js, f j) :=
  (Local.sum js f a h).weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)

theorem Local.prod {J : Type} {S : Pol → Prop} (js : Finset J) (f : J → Pol) (a : ℕ)
    (h : ∀ j ∈ js, Local S a (f j)) :
    Local S (agg js.card a) (∏ j ∈ js, f j) := by
  classical
  unfold agg
  induction js using Finset.induction_on with
  | empty => simpa using (Local.scalar (S := S) (1 : R))
  | @insert j js hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    apply ((h j (by simp)).mul (ih fun i hi => h i (by simp [hi]))).weaken
    rw [Nat.add_mul]
    omega

noncomputable def emptyTape (V R : Type) [CommSemiring R] : Tape V R :=
  ⟨0, fun _ => 0, by simp⟩

theorem Tape.computes (T : Tape V R) {p : Pol} (hp : T.Has p) : Computes p T.size :=
  ⟨T.l, T.valid, hp⟩

def Leaf (p : Pol) := (∃ v, p = X v) ∨ ∃ c, p = C c

theorem Leaf.localGate {p : Pol} (hp : Leaf p) (S : Pol → Prop) : Local S 1 p := by
  rcases hp with ⟨v, rfl⟩ | ⟨c, rfl⟩
  · exact .var v
  · exact .scalar c

def rowCost (n s d : ℕ) :=
  bin (bin (agg n (bin 1 1)) (agg s (bin 1 0)))
    (agg s (agg s (bin 1 (agg d (bin 0 0)))))

def outCost (s d : ℕ) := agg s (bin 1 (bin 1 (agg d 0)))

structure Leaves {I : Type} (w : Weights I Pol) (x : I → Pol) : Prop where
  bias : ∀ t, Leaf (w.bias t)
  input : ∀ t i, Leaf (w.input t i)
  lin : ∀ t i, Leaf (w.lin t i)
  quad : ∀ t i j, Leaf (w.quad t i j)
  vars : ∀ i, Leaf (x i)

theorem layer_local {I : Type} [Fintype I] {w : Weights I Pol} {x : I → Pol}
    (hw : Leaves w x) (S : Pol → Prop) (H : ℕ → ℕ → Pol) {s d t k : ℕ}
    (ht : t ≤ s) (hk : k < d) (ready : ∀ i < t, ∀ a < d, S (H i a)) :
    Local S (rowCost (Fintype.card I) s d) (newLayer w x t H k) := by
  classical
  unfold rowCost newLayer
  apply Local.add
  · apply Local.add
    · split
      · apply Local.sum_le (by simp)
        intro v _
        exact ((hw.input t v).localGate S).mul ((hw.vars v).localGate S)
      · exact (show Local S 1 0 by simpa using (Local.scalar (S := S) (0 : R))).weaken
          (by unfold agg; omega)
    · apply Local.sum_le (by simpa using ht)
      intro i hi
      exact ((hw.lin t i).localGate S).mul (.saved (ready i (Finset.mem_range.mp hi) k hk))
  · apply Local.sum_le (by simpa using ht)
    intro i hi
    apply Local.sum_le (by simpa using ht)
    intro j hj
    apply ((hw.quad t i j).localGate S).mul
    apply Local.sum_le (by simpa using hk.le)
    intro a ha
    have ha' := Finset.mem_range.mp ha
    exact (Local.saved (ready i (Finset.mem_range.mp hi) a (by omega))).mul
      (.saved (ready j (Finset.mem_range.mp hj) (k - 1 - a) (by omega)))

theorem history_tape {I : Type} [Fintype I] {w : Weights I Pol} {x : I → Pol}
    (hw : Leaves w x) (s d t : ℕ) (ht : t ≤ s) :
    ∃ T : Tape V R, T.size ≤ t * (d * rowCost (Fintype.card I) s d) ∧
      ∀ i < t, ∀ k < d, T.Has (history w x t i k) := by
  induction t with
  | zero => exact ⟨emptyTape V R, by simp [emptyTape], by simp⟩
  | succ t ih =>
    obtain ⟨T, hsize, hold⟩ := ih (by omega)
    let f := newLayer w x t (history w x t)
    have hrow : ∀ k ∈ Finset.range d, Local T.Has (rowCost (Fintype.card I) s d) (f k) :=
      fun _ hk => layer_local hw T.Has _ (by omega) (Finset.mem_range.mp hk) hold
    obtain ⟨U, hu, hall⟩ := Local.compileMany (Finset.range d) f _ hrow T (fun _ h => h)
    refine ⟨U, ?_, ?_⟩
    · have h := hu.bound
      simp only [Finset.card_range] at h
      rw [Nat.succ_mul]
      exact h.trans (Nat.add_le_add_right hsize _)
    · intro i hi k hk
      by_cases he : i = t
      · subst i
        simpa [history, f] using hall k (Finset.mem_range.mpr hk)
      · simpa only [history, if_neg he] using hu.keep (hold i (by omega) k hk)

theorem readout_tape {I : Type} [Fintype I] {w : Weights I Pol} {x : I → Pol}
    (hw : Leaves w x) (s d : ℕ) (sel : Fin s → Pol) (hs : ∀ t, Leaf (sel t)) :
    ∃ T : Tape V R, T.size ≤ s * (d * rowCost (Fintype.card I) s d) + outCost s d ∧
      T.Has (readout s d w x sel) := by
  obtain ⟨T, hb, hall⟩ := history_tape hw s d s le_rfl
  have hf : Local T.Has (outCost s d) (readout s d w x sel) := by
    unfold readout outCost
    apply Local.sum_le (by simp)
    intro t _
    apply ((hs t).localGate _).mul
    apply ((hw.bias t).localGate _).add
    apply Local.sum_le (by simp)
    intro k hk
    exact .saved (hall t t.isLt k (Finset.mem_range.mp hk))
  obtain ⟨U, hu, hout⟩ := hf.compile T (fun _ h => h)
  exact ⟨U, hu.bound.trans (Nat.add_le_add_right hb _), hout⟩

theorem masked_readout_computes {F I J W : Type} [CommRing F] [Fintype I] [Fintype J]
    {w : Weights I (MvPolynomial W F)} {x : I → MvPolynomial W F}
    (hw : Leaves w x) (s d : ℕ) (sel : Fin s → MvPolynomial W F) (hs : ∀ t, Leaf (sel t))
    (b y : J → MvPolynomial W F) (hb : ∀ j, Leaf (b j)) (hy : ∀ j, Leaf (y j)) :
    ∃ u ≤ s * (d * rowCost (Fintype.card I) s d) + outCost s d + agg (Fintype.card J) 7 + 1,
      Computes ((∏ j : J, (1 - b j * y j)) * readout s d w x sel) u := by
  obtain ⟨T, hsize, hout⟩ := readout_tape hw s d sel hs
  have hf (j : J) : Local T.Has 7 (1 - b j * y j) := by
    have h := (Local.scalar (S := T.Has) (1 : F)).add
      ((Local.scalar (S := T.Has) (-1 : F)).mul (((hb j).localGate _).mul ((hy j).localGate _)))
    simpa [sub_eq_add_neg] using h
  have hm := Local.prod (S := T.Has) Finset.univ (fun j => 1 - b j * y j) 7 (fun j _ => hf j)
  obtain ⟨U, hu, hmask⟩ := hm.compile T (fun _ h => h)
  obtain ⟨Z, hz, hfinal⟩ := tack_mul U hmask (hu.keep hout)
  refine ⟨Z.size, ?_, Z.computes hfinal⟩
  have hu' := hu.bound
  have hz' := hz.bound
  simp only [Finset.card_univ] at hu'
  omega

end Circuit

def verifierCost (m : ℕ) :=
  m * (m * Circuit.rowCost (Fintype.card (Slots m)) m m) +
    Circuit.outCost m m + Circuit.agg (Fintype.card (Fin m)) 7 + 1

theorem verifier_computes (F : Type) [Field F] (m : ℕ) :
    ∃ s ≤ verifierCost m, Computes (verifier F m) s := by
  let W := Public (Params m) m ⊕ Fin m
  let ρ : Params m ⊕ Slots m → W := wire
  let φ : MvPolynomial (Params m ⊕ Slots m) F →ₐ[F] MvPolynomial W F := rename ρ
  let a : Params m → MvPolynomial W F := fun z => X (ρ (.inl z))
  let x : Slots m → MvPolynomial W F := fun v => X (ρ (.inr v))
  let b : Fin m → MvPolynomial W F := fun j => X (.inl (.inr (.inr j)))
  let y : Fin m → MvPolynomial W F := fun j => X (.inr j)
  have he : φ (genericPoly (Slots m) F m m) = core m m a x := by
    change φ.toRingHom (core m m (fun z => X (.inl z)) (fun v => X (.inr v))) = _
    rw [core_map]
    have ha : (fun z : Params m => φ.toRingHom (X (.inl z))) = a := by
      funext z
      simp [φ, a]
    have hx : (fun v : Slots m => φ.toRingHom (X (.inr v))) = x := by
      funext v
      simp [φ, x]
    rw [ha, hx]
  have hw : Circuit.Leaves (atomWeights m a) x := by
    constructor <;> intros <;> exact Or.inl ⟨_, rfl⟩
  change ∃ s ≤ verifierCost m, Computes
    ((∏ j : Fin m, (1 - b j * y j)) * φ (genericPoly (Slots m) F m m)) s
  rw [he]
  exact Circuit.masked_readout_computes hw m m (fun t => a (.select t))
    (fun _ => Or.inl ⟨_, rfl⟩) b y (fun _ => Or.inl ⟨_, rfl⟩) (fun _ => Or.inl ⟨_, rfl⟩)

def atomEquiv (s : ℕ) (I : Type) :
    Atom s I ≃ Fin (s + 1) ⊕ ((Fin (s + 1) × I) ⊕
      ((Fin (s + 1) × Fin (s + 1)) ⊕ ((Fin (s + 1) × Fin (s + 1) × Fin (s + 1)) ⊕ Fin s))) where
  toFun
    | .bias t => .inl t
    | .input t v => .inr (.inl (t, v))
    | .lin t i => .inr (.inr (.inl (t, i)))
    | .quad t i j => .inr (.inr (.inr (.inl (t, i, j))))
    | .select o => .inr (.inr (.inr (.inr o)))
  invFun
    | .inl t => .bias t
    | .inr (.inl (t, v)) => .input t v
    | .inr (.inr (.inl (t, i))) => .lin t i
    | .inr (.inr (.inr (.inl (t, i, j)))) => .quad t i j
    | .inr (.inr (.inr (.inr o))) => .select o
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (t | (⟨t, v⟩ | (⟨t, i⟩ | (⟨t, i, j⟩ | o)))) <;> rfl

theorem verifier_card (m : ℕ) :
    Fintype.card (Public (Params m) m ⊕ Fin m) = m ^ 3 + 6 * m ^ 2 + 12 * m + 3 := by
  simp only [Public, Params, Slots, Fintype.card_sum, Fintype.card_fin]
  rw [Fintype.card_congr (atomEquiv m (Fin m ⊕ Fin m))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem sum_degree_le {J V R : Type} [CommSemiring R]
    (s : Finset J) (p : J → MvPolynomial V R) (D : ℕ)
    (h : ∀ i ∈ s, (p i).totalDegree ≤ D) :
    (∑ i ∈ s, p i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem prod_degree_le {J V R : Type} [CommSemiring R]
    (s : Finset J) (p : J → MvPolynomial V R) (D : ℕ)
    (h : ∀ i ∈ s, (p i).totalDegree ≤ D) :
    (∏ i ∈ s, p i).totalDegree ≤ s.card * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem history_degree {I V R : Type} [Fintype I] [CommSemiring R]
    (w : Weights I (MvPolynomial V R)) (x : I → MvPolynomial V R)
    (hx : ∀ v, (x v).totalDegree ≤ 1)
    (hu : ∀ t v, (w.input t v).totalDegree ≤ 1)
    (hl : ∀ t i, (w.lin t i).totalDegree ≤ 1)
    (hq : ∀ t i j, (w.quad t i j).totalDegree ≤ 1) (t i k : ℕ) :
    (history w x t i k).totalDegree ≤ (t + 1) * (k + 1) := by
  classical
  induction t generalizing i k with
  | zero => simp [history]
  | succ t ih =>
    have hinc : 1 + (t + 1) * (k + 1) ≤ (t + 2) * (k + 1) := by nlinarith
    by_cases hi : i = t
    · subst i
      simp only [history, newLayer]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_add _ _).trans
        apply max_le
        · split
          · apply sum_degree_le
            intro v _
            exact (MvPolynomial.totalDegree_mul _ _).trans
              ((Nat.add_le_add (hu t v) (hx v)).trans (by nlinarith))
          · simp
        · apply sum_degree_le
          intro j _
          exact (MvPolynomial.totalDegree_mul _ _).trans
            ((Nat.add_le_add (hl t j) (ih j k)).trans hinc)
      · apply sum_degree_le
        intro u _
        apply sum_degree_le
        intro v _
        refine (MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add (hq t u v) ?_).trans hinc)
        apply sum_degree_le
        intro a ha
        have ha' := Finset.mem_range.mp ha
        have hsplit : (a + 1) + (k - 1 - a + 1) = k + 1 := by omega
        calc
          _ ≤ (history w x t u a).totalDegree + (history w x t v (k - 1 - a)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ (t + 1) * (a + 1) + (t + 1) * (k - 1 - a + 1) :=
            Nat.add_le_add (ih u a) (ih v (k - 1 - a))
          _ = (t + 1) * (k + 1) := by rw [← Nat.mul_add, hsplit]
    · simp only [history, if_neg hi]
      exact (ih i k).trans (by nlinarith)

theorem generic_degree (I F : Type) [Fintype I] [Field F] (s d : ℕ) :
    (genericPoly I F s d).totalDegree ≤ 1 + (s + 1) * (d + 1) := by
  classical
  unfold genericPoly core readout
  apply sum_degree_le
  intro t _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · simp
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp [atomWeights] <;> nlinarith
    · apply sum_degree_le
      intro k hk
      apply (history_degree _ _ (by simp) (by simp [atomWeights])
        (by simp [atomWeights]) (by simp [atomWeights]) s t k).trans
      exact Nat.mul_le_mul_left _ (by have := Finset.mem_range.mp hk; omega)

theorem factor_degree {V F : Type} [Field F] (v w : V) :
    (1 - X v * X w : MvPolynomial V F).totalDegree ≤ 2 := by
  rw [show (1 - X v * X w : MvPolynomial V F) = 1 + C (-1 : F) * (X v * X w) by
    simp [sub_eq_add_neg]]
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    simp only [MvPolynomial.totalDegree_C, zero_add]
    simpa using (MvPolynomial.totalDegree_mul (X v : MvPolynomial V F) (X w))

theorem verifier_degree (F : Type) [Field F] (m : ℕ) :
    (verifier F m).totalDegree ≤ 2 * m + 1 + (m + 1) ^ 2 := by
  unfold verifier masked
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have hm := prod_degree_le (V := Public (Params m) m ⊕ Fin m) (R := F) Finset.univ
    (fun j : Fin m => 1 - X (.inl (.inr (.inr j))) * X (.inr j)) 2
    (fun j _ => factor_degree _ _)
  simp only [Finset.card_univ, Fintype.card_fin] at hm
  have hg := (MvPolynomial.totalDegree_rename_le (wire (A := Params m)) _).trans
    (generic_degree (Slots m) F m m)
  exact (Nat.add_le_add hm hg).trans (by nlinarith)

theorem verifier_cost_exact (m : ℕ) :
    verifierCost m = 2*m^5 + 4*m^4 + 13*m^3 + 6*m^2 + 14*m + 3 := by
  simp [verifierCost, Circuit.rowCost, Circuit.outCost, Circuit.agg, Circuit.bin, Slots] <;> ring

theorem sixth_budget (m : ℕ) : (m + 2)^6 ≤ m^741 + 741 := by
  by_cases hm : m ≤ 1
  · have h := Nat.pow_le_pow_left (show m + 2 ≤ 3 by omega) 6
    norm_num at h
    omega
  · have h : m + 2 ≤ m^2 := by nlinarith [Nat.mul_le_mul_left m (show 2 ≤ m by omega)]
    calc
      _ ≤ (m^2)^6 := Nat.pow_le_pow_left h 6
      _ = m^12 := by ring
      _ ≤ m^741 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := by omega

theorem computes_pad {R V : Type} [CommSemiring R] {p : MvPolynomial V R} {s b : ℕ}
    (hs : Computes p s) (hb : s ≤ b) : Computes p b := by
  obtain ⟨l, hl, k, hk, hout⟩ := hs
  refine ⟨fun i => if i < s then l i else C 0, ?_, k, hk.trans_le hb, by simp [hk, hout]⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v, h⟩ | ⟨a, h⟩ | ⟨u, hu, z, hz, h⟩ | ⟨u, hu, z, hz, h⟩
    · exact Or.inl ⟨v, by simp [hi, h]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [hi, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [hi, hu.trans hi, hz.trans hi, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [hi, hu.trans hi, hz.trans hi, h]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [hi]⟩)

theorem verifier_resources (F : Type) [Field F] (m : ℕ) :
    Fintype.card (Public (Params m) m ⊕ Fin m) ≤ m ^ 741 + 741 ∧
    (verifier F m).totalDegree ≤ m ^ 741 + 741 ∧ Computes (verifier F m) (m ^ 741 + 741) := by
  obtain ⟨s, hs, hp⟩ := verifier_computes F m
  refine ⟨le_trans ?_ (sixth_budget m), (verifier_degree F m).trans (le_trans ?_ (sixth_budget m)),
    computes_pad hp (hs.trans (le_trans ?_ (sixth_budget m)))⟩
  · rw [verifier_card]
    ring_nf
    omega
  · ring_nf
    omega
  · rw [verifier_cost_exact]
    ring_nf
    omega

theorem U_mem_VNP (F : Type) [Field F] : U F ∈ VNP F := by
  exact ⟨id, verifier F, ⟨741, verifier_resources F⟩, fun _ => rfl⟩

theorem computes_projection {V W R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (hθ : ∀ v, (∃ w, θ v = X w) ∨ ∃ a, θ v = C a)
    {q : MvPolynomial V R} {s : ℕ} (hq : Computes q s) : Computes (aeval θ q) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := hq
  refine ⟨fun i => aeval θ (l i), ?_, o, ho, congrArg (aeval θ) hout⟩
  intro i hi
  rcases hl i hi with ⟨v, h⟩ | ⟨a, h⟩ | ⟨u, hu, z, hz, h⟩ | ⟨u, hu, z, hz, h⟩
  · rcases hθ v with ⟨w, hw⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨w, by simp [h, hw]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [h, ha]⟩)
  · exact Or.inr (Or.inl ⟨a, by simp [h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [h]⟩))

theorem projection_degree_le {V W F : Type} [Field F] (θ : V → MvPolynomial W F)
    (hθ : ∀ v, (∃ w, θ v = X w) ∨ ∃ a, θ v = C a) (p : MvPolynomial V F) :
    (aeval θ p).totalDegree ≤ p.totalDegree := by
  classical
  have oneBound (v : V) : (θ v).totalDegree ≤ 1 := by
    rcases hθ v with ⟨w, h⟩ | ⟨a, h⟩ <;> simp [h]
  have powBound (v : V) (k : ℕ) : ((θ v)^k).totalDegree ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih (oneBound v))
  have prodBound (d : V →₀ ℕ) (s : Finset V) :
      (∏ i ∈ s, θ i ^ d i).totalDegree ≤ ∑ i ∈ s, d i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (powBound i _) ih)
  have hexp : aeval θ p = ∑ d ∈ p.support, aeval θ (monomial d (p.coeff d)) := by
    calc
      _ = aeval θ (∑ d ∈ p.support, monomial d (p.coeff d)) := congrArg (aeval θ) p.as_sum
      _ = _ := map_sum _ _ _
  rw [hexp]
  apply sum_degree_le
  intro d hd
  rw [aeval_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  change (C (p.coeff d) : MvPolynomial W F).totalDegree +
    (∏ v ∈ d.support, θ v ^ d v).totalDegree ≤ p.totalDegree
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (prodBound d d.support).trans (le_totalDegree hd)

theorem reindex_budget (a b : ℕ) : ∃ c : ℕ, ∀ n, (n ^ a + a) ^ b + b ≤ n ^ c + c := by
  let c := (a + 1) * b + ((1 + a) ^ b + b)
  refine ⟨c, fun n => ?_⟩
  by_cases hsmall : n ≤ 1
  · have h : n ^ a ≤ 1 := by simpa using Nat.pow_le_pow_left hsmall a
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right h a) b) b).trans
      (by dsimp [c]; omega)
  · have hn : 2 ≤ n := by omega
    have hdom (j : ℕ) : j ≤ n ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have hp : 0 < n ^ j := pow_pos (by omega) _
        nlinarith [Nat.mul_le_mul_left (n ^ j) hn]
    have hm : n ^ a + a ≤ n ^ (a + 1) := by
      rw [pow_succ]
      nlinarith [hdom a, Nat.mul_le_mul_left (n ^ a) hn]
    calc
      _ ≤ (n ^ (a + 1)) ^ b + b := Nat.add_le_add_right (Nat.pow_le_pow_left hm b) b
      _ ≤ n ^ c + c := by
        rw [← pow_mul]
        exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by dsimp [c]; omega))
          (by dsimp [c]; omega)

theorem budget_mono_exp {a b : ℕ} (hab : a ≤ b) (n : ℕ) : n ^ a + a ≤ n ^ b + b := by
  cases n with
  | zero => cases a <;> cases b <;> simp_all <;> omega
  | succ n => exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) hab) hab

theorem collapse_of_covers {F : Type} [Field F] {u : Family F}
    (hcovers : CoversSums u) (hu : u ∈ VP F) : VP F = VNP F := by
  obtain ⟨b, hb⟩ := hu
  apply Set.Subset.antisymm (vp_subset_vnp F)
  rintro f ⟨r, g, ⟨a, ha⟩, hsum⟩
  obtain ⟨c, hc⟩ := reindex_budget a b
  refine ⟨max a c, fun n => ?_⟩
  let m := n ^ a + a
  obtain ⟨hv, hd, hs⟩ := ha n
  change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ m at hv
  simp only [Fintype.card_sum, Fintype.card_fin] at hv
  obtain ⟨θ, hθ, hg⟩ := hcovers m (r n) (f.vars n) (g n) hv hs hd
  have he : aeval θ (u.poly m) = f.poly n := hg.trans (hsum n).symm
  obtain ⟨_, hud, hus⟩ := hb m
  have hsize : m ^ b + b ≤ n ^ (max a c) + max a c :=
    (hc n).trans (budget_mono_exp (le_max_right a c) n)
  refine ⟨(show Fintype.card (f.vars n) ≤ m by omega).trans
    (budget_mono_exp (le_max_left a c) n), ?_, ?_⟩
  · rw [← he]
    exact (projection_degree_le θ hθ _).trans (hud.trans hsize)
  · rw [← he]
    exact computes_pad (computes_projection θ hθ hus) hsize

theorem U_vp_iff_eq (F : Type) [Field F] : U F ∈ VP F ↔ VP F = VNP F := by
  constructor
  · exact collapse_of_covers (U_covers F)
  · intro he
    rw [he]
    exact U_mem_VNP F

theorem P_iff_U_hard : P ↔ ∀ (F : Type) [Field F], U F ∉ VP F := by
  constructor
  · intro h F inst hu
    have he := (U_vp_iff_eq F).mp hu
    exact (h F).2 (by rw [he])
  · intro h F inst
    exact ⟨vp_subset_vnp F, fun hs => h F (hs (U_mem_VNP F))⟩

noncomputable def template (R : Type) [CommRing R] (m : ℕ) :
    MvPolynomial (Public (Params m) m) R :=
  bitSum (masked (genericPoly (Slots m) R m m))

theorem map_generic {R S I : Type} [CommSemiring R] [CommSemiring S] [Fintype I]
    (φ : R →+* S) (s d : ℕ) :
    MvPolynomial.map φ (genericPoly I R s d) = genericPoly I S s d := by
  unfold genericPoly
  rw [core_map]
  simp only [MvPolynomial.map_X]

theorem map_renamed {R S V W : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (ι : V → W) (p : MvPolynomial V R) :
    MvPolynomial.map φ (rename ι p) = rename ι (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.rename_X]

theorem map_masked {R S A : Type} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (q : MvPolynomial (A ⊕ Slots m) R) :
    MvPolynomial.map φ (masked q) = masked (MvPolynomial.map φ q) := by
  unfold masked
  simp only [map_mul, map_prod, map_sub, map_one, MvPolynomial.map_X, map_renamed]

theorem map_plug {R S V J : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (e : J → Bool) (p : MvPolynomial (V ⊕ J) R) :
    MvPolynomial.map φ (plug e p) = plug e (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [plug]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | inl v => simp [plug]
    | inr j => cases h : e j <;> simp [plug, h]

theorem map_template {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) :
    MvPolynomial.map φ (template R m) = template S m := by
  simp only [template, bitSum, map_sum, map_plug, map_masked, map_generic]

theorem U_from_integers (F : Type) [Field F] (m : ℕ) :
    MvPolynomial.map (Int.castRingHom F) (template ℤ m) = (U F).poly m :=
  map_template (Int.castRingHom F) m

theorem computes_map_coeff {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  refine ⟨fun i => MvPolynomial.map φ (l i), ?_, o, ho, congrArg (MvPolynomial.map φ) hout⟩
  intro i hi
  rcases hl i hi with ⟨v, he⟩ | ⟨a, he⟩ | ⟨u, hu, z, hz, he⟩ | ⟨u, hu, z, hz, he⟩
  · exact Or.inl ⟨v, by simp [he]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [he]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [he]⟩))

theorem bitSum_degree {V J F : Type} [Field F] [Fintype J] [DecidableEq J]
    (p : MvPolynomial (V ⊕ J) F) : (bitSum p).totalDegree ≤ p.totalDegree := by
  unfold bitSum
  apply sum_degree_le
  intro e _
  unfold plug
  apply projection_degree_le
  rintro (v | j)
  · exact Or.inl ⟨v, rfl⟩
  · apply Or.inr
    cases he : e j
    · exact ⟨0, by simp [he]⟩
    · exact ⟨1, by simp [he]⟩

theorem U_vp_ascends {F E : Type} [Field F] [Field E] (φ : F →+* E)
    (h : U F ∈ VP F) : U E ∈ VP E := by
  obtain ⟨a, ha⟩ := h
  refine ⟨max a 741, fun m => ?_⟩
  have har := budget_mono_exp (le_max_left a 741) m
  have hdeg := budget_mono_exp (le_max_right a 741) m
  obtain ⟨hv, _, hs⟩ := ha m
  have hg : (bitSum (verifier E m)).totalDegree ≤ m ^ 741 + 741 :=
    (bitSum_degree (verifier E m)).trans (verifier_resources E m).2.1
  change Computes (template F m) (m ^ a + a) at hs
  have hmap := computes_map_coeff φ hs
  rw [map_template] at hmap
  exact ⟨hv.trans har, hg.trans hdeg, computes_pad hmap har⟩

theorem field_collapse_ascends {F E : Type} [Field F] [Field E] (φ : F →+* E)
    (h : VP F = VNP F) : VP E = VNP E :=
  (U_vp_iff_eq E).mp (U_vp_ascends φ ((U_vp_iff_eq F).mpr h))

end UniversalVerifier



end Problem
