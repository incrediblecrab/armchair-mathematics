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

noncomputable def U (F : Type) [Field F] : Family F where
  vars m := Public (Params m) m
  poly m := ∑ e : Fin m → Bool,
    aeval (Sum.elim X fun j => if e j then 1 else 0) (verifier F m)

noncomputable def plug {V J R : Type} [CommSemiring R] (e : J → Bool) :
    MvPolynomial (V ⊕ J) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun j => if e j then 1 else 0)

noncomputable def bitSum {V J R : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (p : MvPolynomial (V ⊕ J) R) : MvPolynomial V R :=
  ∑ e : J → Bool, plug e p

-- Unlike `U`, the same coefficient formula is defined already over the integers.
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

theorem U_vp_ascends {F E : Type} [Field F] [Field E] (φ : F →+* E)
    (h : U F ∈ VP F) : U E ∈ VP E := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun m => ?_⟩
  obtain ⟨hv, hd, hs⟩ := ha m
  have he : MvPolynomial.map φ ((U F).poly m) = (U E).poly m := map_template φ m
  refine ⟨hv, ?_, ?_⟩
  · rw [← he]
    apply le_trans _ hd
    first | apply MvPolynomial.totalDegree_map_le | exact?
  · rw [← he]
    exact computes_map_coeff φ hs

def CoversSums {F : Type} [Field F] (u : Family F) : Prop :=
  ∀ (m r : ℕ) (V : Type) [Fintype V] (g : MvPolynomial (V ⊕ Fin r) F),
    Fintype.card V + r ≤ m → Computes g m → g.totalDegree ≤ m →
      ∃ θ : u.vars m → MvPolynomial V F,
        (∀ v, (∃ i, θ v = X i) ∨ ∃ c, θ v = C c) ∧
        aeval θ (u.poly m) = bitSum g

-- Explicit interfaces so the linkage can be checked in a single isolated block.
section Link
variable (F : Type) [Field F]
variable (realize : ∀ {I : Type} [Fintype I] {s d : ℕ} (p : MvPolynomial I F),
  Computes p s → p.totalDegree ≤ d →
    ∃ c : Atom s I → F, aeval (Sum.elim (fun a => C (c a)) X) (genericPoly I F s d) = p)
variable (project : ∀ {A V : Type} [Fintype V] {m r : ℕ}
  (q : MvPolynomial (A ⊕ Slots m) F) (g : MvPolynomial (V ⊕ Fin r) F),
  (∀ p : MvPolynomial (Slots m) F, Computes p m → p.totalDegree ≤ m →
    ∃ c : A → F, aeval (Sum.elim (fun a => C (c a)) X) q = p) →
  Fintype.card V + r ≤ m → Computes g m → g.totalDegree ≤ m →
    ∃ θ : Public A m → MvPolynomial V F,
      (∀ u, (∃ v, θ u = X v) ∨ ∃ a, θ u = C a) ∧
      aeval θ (bitSum (masked q)) = bitSum g)

theorem U_covers_link : CoversSums (U F) := by
  intro m r V inst g hv hs hd
  exact project (genericPoly (Slots m) F m m) g (fun p hp hdeg => realize p hp hdeg) hv hs hd

end Link

theorem field_collapse_ascends_of_U {F E : Type} [Field F] [Field E] (φ : F →+* E)
    (hF : U F ∈ VP F ↔ VP F = VNP F) (hE : U E ∈ VP E ↔ VP E = VNP E) :
    VP F = VNP F → VP E = VNP E :=
  fun h => hE.mp (U_vp_ascends φ (hF.mpr h))

end UniversalVerifier



end Problem
