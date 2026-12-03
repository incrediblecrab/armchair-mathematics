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

-- The extra slot makes the indexing total even when the budget is zero.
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
  simp only [core, readout, map_sum, map_mul, map_add, history_map] <;> rfl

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

theorem generic_projection_of_readout {I R : Type} [Fintype I] [CommSemiring R]
    {s d : ℕ} {p : MvPolynomial I R}
    (h : ∃ (w : Weights I R) (o : Fin s),
      readout s d (w.transport (C : R →+* MvPolynomial I R)) X
        (fun t => if t = o then 1 else 0) = p) :
    ∃ θ : Atom s I ⊕ I → MvPolynomial I R,
      (∀ a, (∃ i : I, θ a = X i) ∨ ∃ c : R, θ a = C c) ∧
        aeval θ (genericPoly I R s d) = p := by
  classical
  obtain ⟨w, o, ho⟩ := h
  let u := w.transport (C : R →+* MvPolynomial I R)
  let sel : Fin s → MvPolynomial I R := fun t => if t = o then 1 else 0
  refine ⟨Sum.elim (value u sel) X, ?_, (generic_specializes s d u sel X).trans ho⟩
  rintro (a | i)
  · apply Or.inr
    cases a with
    | bias t => exact ⟨w.bias t, rfl⟩
    | input t v => exact ⟨w.input t v, rfl⟩
    | lin t i => exact ⟨w.lin t i, rfl⟩
    | quad t i j => exact ⟨w.quad t i j, rfl⟩
    | select t =>
      by_cases ht : t = o
      · exact ⟨1, by simp [value, sel, ht]⟩
      · exact ⟨0, by simp [value, sel, ht]⟩
  · exact Or.inl ⟨i, rfl⟩

end UniversalVerifier



end Problem
