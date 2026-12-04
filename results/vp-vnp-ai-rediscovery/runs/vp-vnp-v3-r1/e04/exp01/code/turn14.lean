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

def core {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (a : Atom s I → A) (x : I → A) : A :=
  readout s d (atomWeights s a) x (fun t => a (.select t))

noncomputable def genericPoly (I R : Type) [Fintype I] [CommSemiring R] (s d : ℕ) :
    MvPolynomial (Atom s I ⊕ I) R :=
  core s d (fun a => X (.inl a)) (fun v => X (.inr v))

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

noncomputable def U (F : Type) [Field F] : Family F where
  vars m := Public (Params m) m
  poly m := ∑ e : Fin m → Bool,
    aeval (Sum.elim X fun j => if e j then 1 else 0) (verifier F m)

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
    · simp [atomWeights]
      <;> nlinarith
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

namespace Circuit

def agg (n a : ℕ) := 1 + n * (a + 1)
def bin (a b : ℕ) := a + b + 1
def rowCost (n s d : ℕ) :=
  bin (bin (agg n (bin 1 1)) (agg s (bin 1 0)))
    (agg s (agg s (bin 1 (agg d (bin 0 0)))))
def outCost (s d : ℕ) := agg s (bin 1 (bin 1 (agg d 0)))

end Circuit

def verifierCost (m : ℕ) :=
  m * (m * Circuit.rowCost (Fintype.card (Slots m)) m m) +
    Circuit.outCost m m + Circuit.agg (Fintype.card (Fin m)) 7 + 1

theorem verifier_cost_exact (m : ℕ) :
    verifierCost m = 2*m^5 + 4*m^4 + 13*m^3 + 6*m^2 + 14*m + 3 := by
  simp [verifierCost, Circuit.rowCost, Circuit.outCost, Circuit.agg, Circuit.bin, Slots]
  <;> ring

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

theorem U_mem_VNP_of_compiler (F : Type) [Field F]
    (hc : ∀ m, ∃ s ≤ verifierCost m, Computes (verifier F m) s) :
    U F ∈ VNP F := by
  refine ⟨id, verifier F, ⟨741, ?_⟩, fun _ => rfl⟩
  intro m
  change Fintype.card (Public (Params m) m ⊕ Fin m) ≤ m ^ 741 + 741 ∧
    (verifier F m).totalDegree ≤ m ^ 741 + 741 ∧ Computes (verifier F m) (m ^ 741 + 741)
  obtain ⟨s, hs, hp⟩ := hc m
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

end UniversalVerifier



end Problem
