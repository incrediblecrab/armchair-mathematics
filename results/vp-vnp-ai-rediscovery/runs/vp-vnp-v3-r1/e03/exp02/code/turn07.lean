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

open MvPolynomial
open Finset.HasAntidiagonal
noncomputable section

inductive LiftOp (V : Type) (t : ℕ) where
  | var (v : V)
  | scalar
  | add (a b : Fin t)
  | mul (a b : Fin t)

def predGate {s : ℕ} (t : Fin s) (i : Fin t.val) : Fin s :=
  ⟨i.val, i.isLt.trans t.isLt⟩

def LiftOp.Realizes {F V : Type} [CommSemiring F] {t : ℕ}
    (o : LiftOp V t) (h : Fin t → MvPolynomial V F) (p : MvPolynomial V F) : Prop :=
  match o with
  | .var v => p = X v
  | .scalar => ∃ c, p = C c
  | .add a b => p = h a + h b
  | .mul a b => p = h a * h b

theorem extract_liftOps {F V : Type} [CommSemiring F] {p : MvPolynomial V F}
    {s : ℕ} (hp : Computes p s) :
    ∃ (l : Fin s → MvPolynomial V F) (o : ∀ t : Fin s, LiftOp V t.val) (k : Fin s),
      (∀ t, (o t).Realizes (fun a => l (predGate t a)) (l t)) ∧ l k = p := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let L : Fin s → MvPolynomial V F := fun t => l t.val
  have hex (t : Fin s) : ∃ o : LiftOp V t.val, o.Realizes (fun a => L (predGate t a)) (L t) := by
    rcases hl t.val t.isLt with ⟨v, h⟩ | ⟨c, h⟩ | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
    · exact ⟨.var v, h⟩
    · exact ⟨.scalar, c, h⟩
    · exact ⟨.add ⟨a, ha⟩ ⟨b, hb⟩, h⟩
    · exact ⟨.mul ⟨a, ha⟩ ⟨b, hb⟩, h⟩
  exact ⟨L, fun t => (hex t).choose, ⟨k, hk⟩, fun t => (hex t).choose_spec, hout⟩

def LiftOp.positive {k V W : Type} [CommSemiring k] {t : ℕ}
    (o : LiftOp V t) (x : V → W) (h : Fin t → ℕ → MvPolynomial W k)
    (j : ℕ) : MvPolynomial W k :=
  match o with
  | .var v => if j = 1 then X (x v) else 0
  | .scalar => 0
  | .add a b => h a j + h b j
  | .mul a b => ∑ ab ∈ antidiagonal j, h a ab.1 * h b ab.2

def liftLayer {k V W : Type} [CommSemiring k] {s : ℕ}
    (o : ∀ t : Fin s, LiftOp V t.val) (x : V → W) (z : Fin s → W)
    (t : Fin s) (j : ℕ) : MvPolynomial W k :=
  if j = 0 then X (z t)
  else (o t).positive x (fun i a => liftLayer o x z (predGate t i) a) j
termination_by t.val
decreasing_by exact i.isLt

theorem layer_pair_budget (t j a b : ℕ) (hj : 0 < j) (hab : a + b = j) :
    (if a = 0 then 1 else t*a) + (if b = 0 then 1 else t*b) ≤ (t+1)*j := by
  subst j
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  split_ifs <;> omega

theorem liftLayer_degree {k V W : Type} [CommSemiring k] [Nontrivial k] {s : ℕ}
    (o : ∀ t : Fin s, LiftOp V t.val) (x : V → W) (z : Fin s → W)
    (t : Fin s) (j : ℕ) :
    (liftLayer (k := k) o x z t j).totalDegree ≤
      if j = 0 then 1 else (t.val+1)*j := by
  rw [liftLayer]
  split_ifs with hj
  · simp
  have ih (a : Fin t.val) (b : ℕ) :
      (liftLayer (k := k) o x z (predGate t a) b).totalDegree ≤
        if b = 0 then 1 else t.val*b := by
    refine (liftLayer_degree o x z (predGate t a) b).trans ?_
    split_ifs
    · rfl
    · exact Nat.mul_le_mul_right _ a.isLt
  have ht : t.val*j ≤ (t.val+1)*j := Nat.mul_le_mul_right _ (Nat.le_succ _)
  cases o t with
  | var v =>
    simp only [LiftOp.positive]
    split_ifs with h
    · subst j
      simp
    · simp
  | scalar => simp [LiftOp.positive]
  | add a b =>
    apply (totalDegree_add _ _).trans
    exact max_le ((by simpa [hj] using ih a j : _ ≤ t.val*j).trans ht)
      ((by simpa [hj] using ih b j : _ ≤ t.val*j).trans ht)
  | mul a b =>
    apply totalDegree_finsetSum_le
    intro ab hab
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (ih a ab.1) (ih b ab.2)).trans
      (layer_pair_budget _ _ _ _ (Nat.pos_of_ne_zero hj) (by simpa using hab)))
termination_by t.val
decreasing_by exact a.isLt

def degreeMarker {F V : Type} [CommSemiring F] :
    MvPolynomial V F →ₐ[F] Polynomial (MvPolynomial V F) :=
  aeval (fun v => Polynomial.C (X v) * Polynomial.X)

@[simp] theorem degreeMarker_X {F V : Type} [CommSemiring F] (v : V) :
    degreeMarker (X v : MvPolynomial V F) = Polynomial.C (X v) * Polynomial.X :=
  aeval_X _ _

@[simp] theorem degreeMarker_C {F V : Type} [CommSemiring F] (c : F) :
    degreeMarker (C c : MvPolynomial V F) = Polynomial.C (C c) := by
  rw [degreeMarker, aeval_C]
  rfl

theorem degreeMarker_zero {F V : Type} [CommSemiring F] (p : MvPolynomial V F) :
    (degreeMarker p).coeff 0 = C (constantCoeff p) := by
  induction p using MvPolynomial.induction_on <;> simp_all [Polynomial.coeff_mul]

theorem degreeMarker_eval_one {F V : Type} [CommSemiring F] (p : MvPolynomial V F) :
    (degreeMarker p).eval 1 = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem degreeMarker_bound {F V : Type} [CommSemiring F] [Nontrivial F] (p : MvPolynomial V F) :
    (degreeMarker p).natDegree ≤ p.totalDegree := by
  classical
  calc
    (degreeMarker p).natDegree =
        (∑ d ∈ p.support, degreeMarker (monomial d (p.coeff d))).natDegree := by
      rw [← map_sum, ← p.as_sum]
    _ ≤ p.totalDegree := Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => by
      rw [degreeMarker, aeval_monomial]
      change (Polynomial.C (C (p.coeff d)) * _).natDegree ≤ _
      refine le_trans (by apply Polynomial.natDegree_mul_le) ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine le_trans ?_ (le_totalDegree hd)
      change (∏ v ∈ d.support, (Polynomial.C (X v : MvPolynomial V F) * Polynomial.X) ^ d v).natDegree ≤
        ∑ v ∈ d.support, d v
      refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum ?_)
      intro v _
      refine le_trans (by apply Polynomial.natDegree_pow_le) ?_
      calc
        _ ≤ d v * 1 := Nat.mul_le_mul_left _ (le_trans (by apply Polynomial.natDegree_mul_le) (by simp))
        _ = _ := Nat.mul_one _

theorem degreeMarker_recover {F V : Type} [CommSemiring F] [Nontrivial F]
    (p : MvPolynomial V F) {d : ℕ} (hd : p.totalDegree ≤ d) :
    ∑ j ∈ Finset.range (d+1), (degreeMarker p).coeff j = p := by
  calc
    _ = ∑ j ∈ Finset.range ((degreeMarker p).natDegree+1), (degreeMarker p).coeff j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ((degreeMarker_bound p).trans hd)))
      intro i _ hi
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp only [Finset.mem_range] at hi
      omega
    _ = (degreeMarker p).eval 1 := by simp [Polynomial.eval_eq_sum_range]
    _ = p := degreeMarker_eval_one p

def liftSpecialize {k F V : Type} [CommSemiring k] [CommSemiring F]
    (φ : k →+* F) {s : ℕ} (l : Fin s → MvPolynomial V F) :
    MvPolynomial (V ⊕ Fin s) k →+* MvPolynomial V F :=
  eval₂Hom (C.comp φ) (Sum.elim X fun t => C (constantCoeff (l t)))

theorem liftLayer_specialize {k F V : Type} [CommSemiring k] [CommSemiring F]
    (φ : k →+* F) {s : ℕ} (o : ∀ t : Fin s, LiftOp V t.val)
    (l : Fin s → MvPolynomial V F)
    (ho : ∀ t, (o t).Realizes (fun a => l (predGate t a)) (l t))
    (t : Fin s) (j : ℕ) :
    liftSpecialize φ l (liftLayer o Sum.inl Sum.inr t j) = (degreeMarker (l t)).coeff j := by
  rw [liftLayer]
  split_ifs with hj
  · subst j
    simp [liftSpecialize, degreeMarker_zero]
  have ih (a : Fin t.val) (b : ℕ) := liftLayer_specialize φ o l ho (predGate t a) b
  have hg := ho t
  cases he : o t with
  | var v =>
    rw [he] at hg
    change l t = X v at hg
    rw [hg, degreeMarker_X]
    simp only [LiftOp.positive]
    split_ifs with h
    · subst j
      simp [liftSpecialize, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, h, Ne.symm h]
  | scalar =>
    rw [he] at hg
    obtain ⟨c, hc⟩ := hg
    simp [LiftOp.positive, hc, Polynomial.coeff_C, hj]
  | add a b =>
    rw [he] at hg
    change l t = l (predGate t a) + l (predGate t b) at hg
    simp only [LiftOp.positive, hg, map_add, Polynomial.coeff_add, ih]
  | mul a b =>
    rw [he] at hg
    change l t = l (predGate t a) * l (predGate t b) at hg
    simp only [LiftOp.positive, hg, map_mul, Polynomial.coeff_mul, map_sum, ih]
termination_by t.val
decreasing_by exact a.isLt

section TapeDefs
variable {R W : Type} [CommSemiring R]
local notation "Poly" => MvPolynomial W R

def LayerStep (H : Poly → Prop) (q : Poly) : Prop :=
  (∃ v, q = X v) ∨ (∃ c, q = C c) ∨
    (∃ a, H a ∧ ∃ b, H b ∧ q = a+b) ∨ (∃ a, H a ∧ ∃ b, H b ∧ q = a*b)

theorem LayerStep.mono {H G : Poly → Prop} {q : Poly}
    (h : LayerStep H q) (hHG : ∀ p, H p → G p) : LayerStep G q := by
  rcases h with h | h | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨a, hHG a ha, b, hHG b hb, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, hHG a ha, b, hHG b hb, h⟩))

structure LayerTape (W R : Type) [CommSemiring R] where
  len : ℕ
  cell : ℕ → MvPolynomial W R
  ok : ∀ i < len, LayerStep (fun p => ∃ j < i, cell j = p) (cell i)

namespace LayerTape
local notation "Tape" => LayerTape W R

def empty : Tape := ⟨0, fun _ => 0, by simp⟩
def Has (t : Tape) (p : Poly) := ∃ i < t.len, t.cell i = p
def Ext (t u : Tape) (c : ℕ) := (∀ p, t.Has p → u.Has p) ∧ u.len ≤ t.len+c

theorem Ext.refl (t : Tape) : t.Ext t 0 := ⟨fun _ h => h, by simp⟩
theorem Ext.trans {t u v : Tape} {a b : ℕ} (h : t.Ext u a) (g : u.Ext v b) :
    t.Ext v (a+b) :=
  ⟨fun p hp => g.1 p (h.1 p hp), by have := h.2; have := g.2; omega⟩
theorem Ext.mono {t u : Tape} {a b : ℕ} (h : t.Ext u a) (hab : a ≤ b) :
    t.Ext u b := ⟨h.1, by have := h.2; omega⟩

theorem push (t : Tape) (q : Poly) (h : LayerStep t.Has q) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has q := by
  let f (i : ℕ) := if i = t.len then q else t.cell i
  have keep {i : ℕ} (hi : i ≤ t.len) (p : Poly) :
      (∃ j < i, t.cell j = p) → ∃ j < i, f j = p := by
    rintro ⟨j, hj, he⟩
    exact ⟨j, hj, by simpa [f, show j ≠ t.len by omega] using he⟩
  have valid (i : ℕ) (hi : i < t.len+1) :
      LayerStep (fun p => ∃ j < i, f j = p) (f i) := by
    by_cases he : i = t.len
    · subst i
      simpa only [f, if_pos rfl] using h.mono (keep (le_refl _))
    · have hlt : i < t.len := by omega
      simpa only [f, if_neg he] using (t.ok i hlt).mono (keep hlt.le)
  let u : Tape := ⟨t.len+1, f, valid⟩
  refine ⟨u, ⟨?_, le_refl _⟩, t.len, Nat.lt_succ_self _, by simp [u, f]⟩
  rintro p ⟨j, hj, hp⟩
  exact ⟨j, Nat.lt_succ_of_lt hj, by simpa [u, f, hj.ne] using hp⟩

theorem pushX (t : Tape) (v : W) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has (X v) :=
  push t _ (Or.inl ⟨v, rfl⟩)

theorem pushZero (t : Tape) : ∃ u : Tape, t.Ext u 1 ∧ u.Has 0 :=
  push t _ (Or.inr (Or.inl ⟨0, by simp⟩))

theorem pushAdd (t : Tape) {a b : Poly} (ha : t.Has a) (hb : t.Has b) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has (a+b) :=
  push t _ (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)))

theorem pushMul (t : Tape) {a b : Poly} (ha : t.Has a) (hb : t.Has b) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has (a*b) :=
  push t _ (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)))

theorem buildDot {ι : Type} (t : Tape) (s : Finset ι) (a b : ι → Poly)
    (ha : ∀ i ∈ s, t.Has (a i)) (hb : ∀ i ∈ s, t.Has (b i)) :
    ∃ u : Tape, t.Ext u (1+2*s.card) ∧ u.Has (∑ i ∈ s, a i*b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.pushZero
  | @insert i s hi ih =>
    obtain ⟨u, hu, hs⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    obtain ⟨v, hv, hp⟩ := u.pushMul (hu.1 _ (ha i (Finset.mem_insert_self ..)))
      (hu.1 _ (hb i (Finset.mem_insert_self ..)))
    obtain ⟨w, hw, hsum⟩ := v.pushAdd hp (hv.1 _ hs)
    refine ⟨w, ((hu.trans hv).trans hw).mono ?_, by simpa [hi] using hsum⟩
    rw [Finset.card_insert_of_notMem hi]
    omega

theorem buildSum {ι : Type} (t : Tape) (s : Finset ι) (a : ι → Poly)
    (ha : ∀ i ∈ s, t.Has (a i)) :
    ∃ u : Tape, t.Ext u (1+s.card) ∧ u.Has (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.pushZero
  | @insert i s hi ih =>
    obtain ⟨u, hu, hs⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨w, hw, hsum⟩ := u.pushAdd (hu.1 _ (ha i (Finset.mem_insert_self ..))) hs
    refine ⟨w, (hu.trans hw).mono ?_, by simpa [hi] using hsum⟩
    rw [Finset.card_insert_of_notMem hi]
    omega

theorem loop (t : Tape) (n c : ℕ) (Q : ℕ → Tape → Prop) (h0 : Q 0 t)
    (step : ∀ i < n, ∀ u : Tape, t.Ext u (i*c) → Q i u →
      ∃ v : Tape, u.Ext v c ∧ Q (i+1) v) :
    ∃ u : Tape, t.Ext u (n*c) ∧ Q n u := by
  have aux (i : ℕ) (hi : i ≤ n) : ∃ u : Tape, t.Ext u (i*c) ∧ Q i u := by
    induction i with
    | zero => exact ⟨t, by simpa using Ext.refl t, h0⟩
    | succ i ih =>
      obtain ⟨u, hu, hq⟩ := ih (by omega)
      obtain ⟨v, hv, hr⟩ := step i (by omega) u hu hq
      exact ⟨v, by simpa [Nat.succ_mul] using hu.trans hv, hr⟩
  exact aux n le_rfl

theorem computes {t : Tape} {p : Poly} (hp : t.Has p) {s : ℕ} (hs : t.len ≤ s) :
    Computes p s := by
  let f (i : ℕ) := if i < t.len then t.cell i else 0
  obtain ⟨out, hout, hval⟩ := hp
  refine ⟨f, ?_, out, hout.trans_le hs, by simpa [f, hout] using hval⟩
  intro i _
  by_cases hi : i < t.len
  · rcases t.ok i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨a, ⟨j, hj, rfl⟩, b, ⟨k, hk, rfl⟩, hab⟩ |
        ⟨a, ⟨j, hj, rfl⟩, b, ⟨k, hk, rfl⟩, hab⟩
    · exact Or.inl ⟨v, by simpa [f, hi] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [f, hi] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j,hj,k,hk, by simpa [f,hi,hj.trans hi,hk.trans hi] using hab⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j,hj,k,hk, by simpa [f,hi,hj.trans hi,hk.trans hi] using hab⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [f, hi]⟩)

end LayerTape
end TapeDefs

section LiftCost
variable {k V W : Type} [CommSemiring k] {s : ℕ}
variable (o : ∀ t : Fin s, LiftOp V t.val) (x : V → W) (z : Fin s → W)
local notation "L" => liftLayer (k := k) o x z
local notation "Tape" => LayerTape W k

theorem buildOneLayer (t : Fin s) (j d : ℕ) (hj : j ≤ d) (u : Tape)
    (old : ∀ a : Fin t.val, ∀ b ≤ d, u.Has (L (predGate t a) b)) :
    ∃ v : Tape, u.Ext v (1+2*(d+1)) ∧ v.Has (L t j) := by
  have one {p : MvPolynomial W k} (h : ∃ v : Tape, u.Ext v 1 ∧ v.Has p) :
      ∃ v : Tape, u.Ext v (1+2*(d+1)) ∧ v.Has p := by
    obtain ⟨v, hv, hp⟩ := h
    exact ⟨v, hv.mono (by omega), hp⟩
  rw [liftLayer]
  split_ifs
  · exact one (u.pushX _)
  cases o t with
  | var v =>
    simp only [LiftOp.positive]
    split_ifs
    · exact one (u.pushX _)
    · exact one u.pushZero
  | scalar => exact one u.pushZero
  | add a b => exact one (u.pushAdd (old a j hj) (old b j hj))
  | mul a b =>
    have bounds (ab : ℕ × ℕ) (h : ab ∈ antidiagonal j) : ab.1 ≤ d ∧ ab.2 ≤ d := by
      have : ab.1 + ab.2 = j := by simpa using h
      omega
    obtain ⟨v, hv, hp⟩ := u.buildDot (antidiagonal j)
      (fun ab => L (predGate t a) ab.1) (fun ab => L (predGate t b) ab.2)
      (fun ab h => old a _ (bounds ab h).1) (fun ab h => old b _ (bounds ab h).2)
    exact ⟨v, hv.mono (by rw [Finset.Nat.card_antidiagonal]; omega), hp⟩

theorem computes_lift_sum (out : Fin s) (d : ℕ) :
    Computes (∑ j ∈ Finset.range (d+1), L out j)
      (s*((d+1)*(1+2*(d+1))) + (1+(d+1))) := by
  let c := 1+2*(d+1)
  let init : Tape := LayerTape.empty
  let Q (n : ℕ) (u : Tape) := ∀ t : Fin s, t.val < n → ∀ j ≤ d, u.Has (L t j)
  have step (i : ℕ) (hi : i < s) (u : Tape) (_ : init.Ext u (i*((d+1)*c))) (hu : Q i u) :
      ∃ v : Tape, u.Ext v ((d+1)*c) ∧ Q (i+1) v := by
    let t : Fin s := ⟨i,hi⟩
    let A (b : ℕ) (v : Tape) := ∀ j < b, v.Has (L t j)
    have next (b : ℕ) (hb : b < d+1) (v : Tape) (hv : u.Ext v (b*c)) (ha : A b v) :
        ∃ w : Tape, v.Ext w c ∧ A (b+1) w := by
      obtain ⟨w, hw, hw'⟩ := buildOneLayer o x z t b d (by omega) v
        (fun a h hle => hv.1 _ (hu (predGate t a) a.isLt h hle))
      refine ⟨w, hw, ?_⟩
      intro j hj
      by_cases h : j = b
      · simpa [h] using hw'
      · exact hw.1 _ (ha j (by omega))
    obtain ⟨v, hv, ha⟩ := u.loop (d+1) c A (by intro j hj; omega) next
    refine ⟨v, hv, ?_⟩
    intro q hq j hj
    by_cases he : q.val < i
    · exact hv.1 _ (hu q he j hj)
    · have heq : q = t := Fin.ext (by change q.val = i; omega)
      subst q
      exact ha j (by omega)
  obtain ⟨u, hu, hq⟩ := init.loop s ((d+1)*c) Q (by intro t ht; omega) step
  obtain ⟨v, hv, hout⟩ := u.buildSum (Finset.range (d+1)) (L out)
    (fun j hj => hq out out.isLt j (by have := Finset.mem_range.mp hj; omega))
  apply LayerTape.computes hout
  simpa [init, LayerTape.empty, c] using (hu.trans hv).2

end LiftCost

def paramEval {F V T : Type} [Field F] (w : T → F) :
    MvPolynomial (V ⊕ T) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X (fun t => C (w t)))

def liftBits {F V : Type} [Field F] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X (fun i => if e i then 1 else 0))

def paramShuffle {V T B : Type} : ((V ⊕ B) ⊕ T) → ((V ⊕ T) ⊕ B)
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr b) => .inr b
  | .inr t => .inl (.inr t)

theorem param_boolean_square {k K V T : Type} [Field k] [Field K]
    (φ : k →+* K) (w : T → K) {r : ℕ} (e : Fin r → Bool)
    (q : MvPolynomial ((V ⊕ Fin r) ⊕ T) k) :
    paramEval w (MvPolynomial.map φ (liftBits e (rename paramShuffle q))) =
      liftBits e (paramEval w (MvPolynomial.map φ q)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [paramEval, liftBits]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih, rename_X, map_X]
    congr 1
    rcases i with (v | b) | t
    · simp [paramShuffle, paramEval, liftBits]
    · cases h : e b <;> simp [paramShuffle, paramEval, liftBits, h]
    · simp [paramShuffle, paramEval, liftBits]

theorem computes_paramEval {F V T : Type} [Field F] (w : T → F)
    {p : MvPolynomial (V ⊕ T) F} {s : ℕ} (hp : Computes p s) :
    Computes (paramEval w p) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  refine ⟨fun i => paramEval w (l i), ?_, o, ho, congrArg (paramEval w) hout⟩
  intro t ht
  rcases hl t ht with ⟨v | b, h⟩ | ⟨c, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, by simp [h, paramEval]⟩
  · exact Or.inr (Or.inl ⟨w b, by simp [h, paramEval]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [h, paramEval]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h]⟩))

theorem totalDegree_paramEval {F V T : Type} [Field F] (w : T → F)
    (p : MvPolynomial (V ⊕ T) F) : (paramEval w p).totalDegree ≤ p.totalDegree := by
  classical
  have prodBound {ι : Type} (s : Finset ι) (f : ι → MvPolynomial V F) (b : ι → ℕ)
      (h : ∀ i ∈ s, (f i).totalDegree ≤ b i) :
      (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, b i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i (by simp))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
  have hpw (p : MvPolynomial V F) (h : p.totalDegree ≤ 1) (n : ℕ) :
      (p^n).totalDegree ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add ih h)
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [paramEval, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (p.coeff d) : MvPolynomial V F).totalDegree + _ ≤ _
  rw [totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  apply prodBound
  intro i _
  apply hpw
  cases i <;> simp

theorem computes_pad_lift {F V : Type} [Field F] {p : MvPolynomial V F}
    {s S : ℕ} (h : Computes p s) (hs : s ≤ S) : Computes p S := by
  obtain ⟨l, hl, i, hi, ho⟩ := h
  let L (n : ℕ) := if n < s then l n else 0
  refine ⟨L, ?_, i, hi.trans_le hs, by simpa [L,hi] using ho⟩
  intro n _
  by_cases hn : n < s
  · rcases hl n hn with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨i,hi,j,hj,h⟩ | ⟨i,hi,j,hj,h⟩
    · exact Or.inl ⟨v, by simpa [L,hn] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [L,hn] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,by simpa [L,hn,hi.trans hn,hj.trans hn] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,by simpa [L,hn,hi.trans hn,hj.trans hn] using h⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L,hn]⟩)

theorem paramEval_map_lift {k K V : Type} [Field k] [Field K] (φ : k →+* K)
    {s : ℕ} (l : Fin s → MvPolynomial V K) (q : MvPolynomial (V ⊕ Fin s) k) :
    paramEval (fun t => constantCoeff (l t)) (MvPolynomial.map φ q) = liftSpecialize φ l q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [paramEval, liftSpecialize]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih, map_X]
    congr 1
    cases i <;> simp [paramEval, liftSpecialize]

theorem singleParamLift {k K V : Type} [Field k] [Field K] (φ : k →+* K)
    {s : ℕ} (p : MvPolynomial V K) (hp : Computes p s) (hd : p.totalDegree ≤ s) :
    ∃ (q : MvPolynomial (V ⊕ Fin s) k) (w : Fin s → K),
      Computes q (10*(s+1)^3) ∧ q.totalDegree ≤ 10*(s+1)^3 ∧
        paramEval w (MvPolynomial.map φ q) = p := by
  obtain ⟨l,o,t,ho,hout⟩ := extract_liftOps hp
  let L (j : ℕ) : MvPolynomial (V ⊕ Fin s) k := liftLayer o Sum.inl Sum.inr t j
  refine ⟨∑ j ∈ Finset.range (s+1), L j, fun i => constantCoeff (l i), ?_, ?_, ?_⟩
  · apply computes_pad_lift (computes_lift_sum o Sum.inl Sum.inr t s)
    nlinarith [Nat.zero_le (s^2), Nat.zero_le (s^3)]
  · apply totalDegree_finsetSum_le
    intro j hj
    have hj' : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have ht : t.val+1 ≤ s := t.isLt
    refine (liftLayer_degree (k := k) o Sum.inl Sum.inr t j).trans ?_
    split_ifs
    · nlinarith [Nat.zero_le (s^2), Nat.zero_le (s^3)]
    · have hjs := Nat.mul_le_mul ht hj'
      nlinarith [Nat.zero_le (s^2), Nat.zero_le (s^3)]
  · rw [paramEval_map_lift φ l, map_sum]
    simp only [L, liftLayer_specialize φ o l ho, hout]
    exact degreeMarker_recover p hd

theorem lift_budget_envelope (a : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, 10*(n^a+a+1)^3 ≤ n^b+b := by
  let c := 10*(a+2)^3
  refine ⟨3*a+c, fun n => ?_⟩
  by_cases h : n ≤ 1
  · have h1 : n^a ≤ 1 := by simpa using Nat.pow_le_pow_left h a
    have hc : 10*(n^a+a+1)^3 ≤ c :=
      Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega : n^a+a+1 ≤ a+2) 3)
    omega
  · have hn : 2 ≤ n := by omega
    have hn' : 0 < n := by omega
    have hc (i : ℕ) : i ≤ n^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ]
        have hpos : 0 < n^i := pow_pos hn' _
        nlinarith [Nat.mul_le_mul_left (n^i) hn]
    have h1 : 1 ≤ n^a := pow_pos hn' a
    calc
      _ ≤ 10*((a+2)*n^a)^3 := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left
        (by nlinarith [Nat.mul_le_mul_left (a+1) h1] : n^a+a+1 ≤ (a+2)*n^a) 3)
      _ = n^(3*a)*c := by rw [Nat.mul_comm 3 a, pow_mul]; dsimp [c]; ring
      _ ≤ n^(3*a)*n^c := Nat.mul_le_mul_left _ (hc c)
      _ ≤ _ := by rw [← pow_add]; omega

def paramBaseChange {k K : Type} [Field k] [Field K] (φ : k →+* K) (f : Family k) :
    Family K := { vars := f.vars, poly := fun n => MvPolynomial.map φ (f.poly n) }

theorem paramLift_family {k K : Type} [Field k] [Field K] (φ : k →+* K)
    (f : Family K) (hf : f ∈ VNP K) :
    ∃ h ∈ VNP k, paramBaseChange φ h ∈ VP K → f ∈ VP K := by
  classical
  obtain ⟨r,g,⟨a,ha⟩,he⟩ := hf
  let s (n : ℕ) := n^a+a
  have hv (n : ℕ) : Fintype.card (f.vars n) + r n ≤ s n := by
    simpa [s] using (ha n).1
  have aux (n : ℕ) := singleParamLift φ (s := s n) (g n) (ha n).2.2 (ha n).2.1
  choose q w hcost hdeg hspec using aux
  let G (n : ℕ) : MvPolynomial ((f.vars n ⊕ Fin (s n)) ⊕ Fin (r n)) k :=
    rename paramShuffle (q n)
  let H : Family k := {
    vars := fun n => f.vars n ⊕ Fin (s n)
    poly := fun n => ∑ e : Fin (r n) → Bool, liftBits e (G n)
  }
  have hm (n : ℕ) : paramEval (w n) ((paramBaseChange φ H).poly n) = f.poly n := by
    change paramEval (w n) (MvPolynomial.map φ (∑ e : Fin (r n) → Bool,
      liftBits e (rename paramShuffle (q n)))) = _
    rw [map_sum, map_sum, he n]
    apply Finset.sum_congr rfl
    intro e _
    exact (param_boolean_square φ (w n) e (q n)).trans (congrArg (liftBits e) (hspec n))
  refine ⟨H, ⟨r,G,?_,fun _ => rfl⟩, ?_⟩
  · obtain ⟨b,hb⟩ := lift_budget_envelope a
    refine ⟨b, fun n => ?_⟩
    have hB : 10*(s n+1)^3 ≤ n^b+b := hb n
    refine ⟨?_, ((totalDegree_rename_le _ _).trans (hdeg n)).trans hB,
      computes_pad_lift (computes_rename _ (hcost n)) hB⟩
    change Fintype.card ((f.vars n ⊕ Fin (s n)) ⊕ Fin (r n)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin]
    refine le_trans ?_ hB
    have hh := hv n
    nlinarith [Nat.zero_le ((s n)^2), Nat.zero_le ((s n)^3)]
  · rintro ⟨b,hb⟩
    refine ⟨b,fun n => ?_⟩
    obtain ⟨hvar,hdegree,hgate⟩ := hb n
    have hvar' : Fintype.card (f.vars n) + s n ≤ n^b+b := by
      simpa [paramBaseChange,H] using hvar
    rw [← hm n]
    exact ⟨by omega, (totalDegree_paramEval _ _).trans hdegree, computes_paramEval _ hgate⟩

theorem strongWitness_of_separation {k K : Type} [Field k] [Field K]
    (φ : k →+* K) (hsep : VP K ⊂ VNP K) :
    ∃ h ∈ VNP k, paramBaseChange φ h ∉ VP K := by
  classical
  by_contra hall
  apply hsep.2
  intro f hf
  obtain ⟨h, hh, hback⟩ := paramLift_family φ f hf
  apply hback
  by_contra hbad
  exact hall ⟨h, hh, hbad⟩

theorem closureWitness_necessary (hP : P) (k : Type) [Field k] :
    ∃ h ∈ VNP k, paramBaseChange (algebraMap k (AlgebraicClosure k)) h ∉ VP (AlgebraicClosure k) :=
  strongWitness_of_separation _ (hP (AlgebraicClosure k))

#check closureWitness_necessary
end



end Problem
