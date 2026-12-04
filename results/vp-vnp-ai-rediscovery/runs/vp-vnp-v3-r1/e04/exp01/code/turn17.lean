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

theorem core_map {I A B : Type} [Fintype I] [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (s d : ℕ) (a : Atom s I → A) (x : I → A) :
    φ (core s d a x) = core s d (fun z => φ (a z)) (fun v => φ (x v)) := by
  simp only [core, readout, map_sum, map_mul, map_add, history_map]
  rfl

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

end UniversalVerifier



end Problem
