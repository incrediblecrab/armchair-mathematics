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

open FirstOrder
open scoped FirstOrder
open scoped FirstOrder.Ring

local instance budgetRingStructure (F : Type) [Field F] : Language.ring.Structure F := by
  first | infer_instance | exact Ring.ringStructure F | exact Ring.ringStructure | exact?

noncomputable def boolSum {F V : Type} [CommSemiring F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : MvPolynomial V F :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

theorem boolSum_map {R S V : Type} [CommSemiring R] [CommSemiring S] {r : ℕ}
    (φ : R →+* S) (p : MvPolynomial (V ⊕ Fin r) R) :
    boolSum (MvPolynomial.map φ p) = MvPolynomial.map φ (boolSum p) := by
  classical
  unfold boolSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w hp =>
    simp only [map_mul, hp]
    congr 1
    cases w with
    | inl v => simp
    | inr i => cases hi : e i <;> simp [hi]

inductive GateOp (V : Type) (k : ℕ) where
  | var (v : V)
  | scalar
  | plus (i j : Fin k)
  | times (i j : Fin k)
  deriving Fintype, DecidableEq

abbrev Layout (V : Type) (s : ℕ) := ((k : Fin s) → GateOp V k.val) × Fin s

def GateOp.act {V A : Type} [CommSemiring A] {k : ℕ}
    (g : GateOp V k) (x : V → A) (c : A) (prev : Fin k → A) : A :=
  match g with
  | .var v => x v
  | .scalar => c
  | .plus i j => prev i + prev j
  | .times i j => prev i * prev j

def layoutRun {V A : Type} [CommSemiring A] {s : ℕ}
    (D : (k : Fin s) → GateOp V k.val) (x : V → A) (c : Fin s → A) (k : Fin s) : A :=
  (D k).act x (c k) (fun i => layoutRun D x c ⟨i.val, i.isLt.trans k.isLt⟩)
termination_by k.val

theorem layoutRun_unique {V A : Type} [CommSemiring A] {s : ℕ}
    (D : (k : Fin s) → GateOp V k.val) (x : V → A) (c l : Fin s → A)
    (hl : ∀ k, l k = (D k).act x (c k) (fun i => l ⟨i.val, i.isLt.trans k.isLt⟩))
    (k : Fin s) : layoutRun D x c k = l k := by
  rw [layoutRun, hl k]
  exact congrArg ((D k).act x (c k)) (funext fun i =>
    layoutRun_unique D x c l hl ⟨i.val, i.isLt.trans k.isLt⟩)
termination_by k.val

theorem layoutRun_map {V A A' : Type} [CommSemiring A] [CommSemiring A'] {s : ℕ}
    (D : (k : Fin s) → GateOp V k.val) (x : V → A) (c : Fin s → A)
    (φ : A →+* A') (k : Fin s) :
    layoutRun D (fun v => φ (x v)) (fun j => φ (c j)) k = φ (layoutRun D x c k) := by
  apply layoutRun_unique D _ _ (fun j => φ (layoutRun D x c j))
  intro j
  rw [layoutRun]
  cases D j <;> simp [GateOp.act]

noncomputable def layoutPoly {V F : Type} [CommSemiring F] {s : ℕ}
    (D : Layout V s) (c : Fin s → F) : MvPolynomial V F :=
  layoutRun D.1 X (fun i => C (c i)) D.2

theorem computes_iff_layout {V F : Type} [CommSemiring F] {s : ℕ}
    (p : MvPolynomial V F) :
    Computes p s ↔ ∃ (D : Layout V s) (c : Fin s → F), layoutPoly D c = p := by
  classical
  constructor
  · rintro ⟨l, hl, o, ho, hout⟩
    have hex (k : Fin s) : ∃ (g : GateOp V k.val) (a : F),
        l k = g.act X (C a) (fun i => l i.val) := by
      rcases hl k k.isLt with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨.var v, 0, h⟩
      · exact ⟨.scalar, a, h⟩
      · exact ⟨.plus ⟨i,hi⟩ ⟨j,hj⟩, 0, h⟩
      · exact ⟨.times ⟨i,hi⟩ ⟨j,hj⟩, 0, h⟩
    choose D c h using hex
    exact ⟨⟨D, ⟨o,ho⟩⟩, c, (layoutRun_unique D X (fun i => C (c i))
      (fun i => l i.val) h ⟨o,ho⟩).trans hout⟩
  · rintro ⟨⟨D,o⟩, c, hout⟩
    let l (i : ℕ) : MvPolynomial V F :=
      if h : i < s then layoutRun D X (fun j => C (c j)) ⟨i,h⟩ else 0
    have hl (k : Fin s) : l k.val = layoutRun D X (fun j => C (c j)) k :=
      dif_pos k.isLt
    have step (k : Fin s) : l k.val = (D k).act X (C (c k)) (fun i => l i.val) := by
      rw [hl, layoutRun]
      exact congrArg ((D k).act X (C (c k))) (funext fun i =>
        (hl ⟨i.val,i.isLt.trans k.isLt⟩).symm)
    refine ⟨l, ?_, o.val, o.isLt, (hl o).trans hout⟩
    intro i hi
    have h := step ⟨i,hi⟩
    cases hg : D ⟨i,hi⟩ with
    | var v => exact Or.inl ⟨v, by simpa [hg, GateOp.act] using h⟩
    | scalar => exact Or.inr (Or.inl ⟨_, by simpa [hg, GateOp.act] using h⟩)
    | plus j k => exact Or.inr (Or.inr (Or.inl ⟨j.val,j.isLt,k.val,k.isLt,
        by simpa [hg, GateOp.act] using h⟩))
    | times j k => exact Or.inr (Or.inr (Or.inr ⟨j.val,j.isLt,k.val,k.isLt,
        by simpa [hg, GateOp.act] using h⟩))

abbrev ParamPoly (I : Type) := MvPolynomial I ℕ

noncomputable def assignParam {I F : Type} [CommSemiring F] (c : I → F) :
    ParamPoly I →+* F := eval₂Hom (Nat.castRingHom F) c

theorem assignParam_X {I F : Type} [CommSemiring F] (c : I → F) (i : I) :
    assignParam c (X i) = c i := by simp [assignParam]

theorem assignParam_C {I F : Type} [CommSemiring F] (c : I → F) (n : ℕ) :
    assignParam c (C n) = n := by simp [assignParam]

noncomputable def universalPoly {V : Type} {s : ℕ} (D : Layout V s) :
    MvPolynomial V (ParamPoly (Fin s)) := layoutPoly D X

theorem specialize_layout {V F : Type} [CommSemiring F] {s : ℕ}
    (D : Layout V s) (c : Fin s → F) :
    MvPolynomial.map (assignParam c) (universalPoly D) = layoutPoly D c := by
  simpa [universalPoly, layoutPoly, assignParam_X] using
    (layoutRun_map D.1 (X : V → MvPolynomial V (ParamPoly (Fin s)))
      (fun i => C (X i)) (MvPolynomial.map (assignParam c)) D.2).symm

abbrev SizePair (m : ℕ) := {w : Fin (m+1) × Fin (m+1) // w.1.val + w.2.val ≤ m}

def layoutBudget (F : Type) [CommSemiring F] (m s : ℕ) : Prop :=
  ∀ (w : SizePair m) (D : Layout (Fin w.val.1.val ⊕ Fin w.val.2.val) m) (a : Fin m → F),
    (MvPolynomial.map (assignParam a) (universalPoly D)).totalDegree ≤ m →
    ∃ (E : Layout (Fin w.val.1.val) s) (b : Fin s → F),
      MvPolynomial.map (assignParam a) (boolSum (universalPoly D)) =
        MvPolynomial.map (assignParam b) (universalPoly E)

def finiteBudget (F : Type) [CommSemiring F] (m s : ℕ) : Prop :=
  ∀ u r : Fin (m+1), u.val + r.val ≤ m →
    ∀ p : MvPolynomial (Fin u.val ⊕ Fin r.val) F,
      p.totalDegree ≤ m → Computes p m → Computes (boolSum p) s

theorem finiteBudget_iff_layoutBudget (F : Type) [CommSemiring F] (m s : ℕ) :
    finiteBudget F m s ↔ layoutBudget F m s := by
  constructor
  · intro h w D c hd
    rw [specialize_layout] at hd
    have hc : Computes (layoutPoly D c) m := (computes_iff_layout _).mpr ⟨D,c,rfl⟩
    obtain ⟨E,b,hb⟩ := (computes_iff_layout _).mp (h _ _ w.property _ hd hc)
    exact ⟨E,b,by rw [← boolSum_map, specialize_layout, specialize_layout, hb]⟩
  · intro h u r hc p hd hp
    obtain ⟨D,c,rfl⟩ := (computes_iff_layout _).mp hp
    obtain ⟨E,b,he⟩ := h ⟨(u,r),hc⟩ D c (by simpa only [specialize_layout] using hd)
    exact (computes_iff_layout _).mpr ⟨E,b,by
      simpa only [← boolSum_map, specialize_layout] using he.symm⟩

theorem nat_ringTerm (α : Type) (n : ℕ) :
    ∃ t : Language.ring.Term α, ∀ (F : Type) [Field F] (v : α → F),
      t.realize v = (n : F) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    intro F inst v
    rfl
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 1, ?_⟩
    intro F inst v
    change t.realize v + 1 = ((n + 1 : ℕ) : F)
    rw [ht, Nat.cast_succ]

theorem exists_paramTerm {I α : Type} (h : I → α) (p : ParamPoly I) :
    ∃ t : Language.ring.Term α, ∀ (F : Type) [Field F] (v : α → F),
      t.realize v = assignParam (v ∘ h) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨t, ht⟩ := nat_ringTerm α a
    exact ⟨t, fun F _ v => (ht F v).trans (assignParam_C _ _).symm⟩
  | add p q hp hq =>
    obtain ⟨t, ht⟩ := hp
    obtain ⟨u, hu⟩ := hq
    refine ⟨t + u, ?_⟩
    intro F inst v
    rw [map_add]
    change t.realize v + u.realize v = _
    rw [ht, hu]
  | mul_X p i hp =>
    obtain ⟨t, ht⟩ := hp
    refine ⟨t * Language.var (h i), ?_⟩
    intro F inst v
    rw [map_mul, assignParam_X]
    change t.realize v * v (h i) = _
    rw [ht]
    <;> rfl

noncomputable def paramTerm {I α : Type} (h : I → α) (p : ParamPoly I) :
    Language.ring.Term α := Classical.choose (exists_paramTerm h p)

theorem realize_paramTerm {I α : Type} (h : I → α) (p : ParamPoly I)
    (F : Type) [Field F] (v : α → F) :
    (paramTerm h p).realize v = assignParam (v ∘ h) p :=
  Classical.choose_spec (exists_paramTerm h p) F v

noncomputable def degreeGuard {I α V : Type} (h : I → α)
    (p : MvPolynomial V (ParamPoly I)) (m : ℕ) : Language.ring.Formula α := by
  classical
  exact Language.Formula.iInf fun d : ↥(p.support.filter (fun d => m < d.sum (fun _ n => n))) =>
    (paramTerm h (p.coeff d.val)).equal 0

theorem realize_degreeGuard {I α V F : Type} [Field F] (h : I → α)
    (p : MvPolynomial V (ParamPoly I)) (m : ℕ) (v : α → F) :
    (degreeGuard h p m).Realize v ↔ (MvPolynomial.map (assignParam (v ∘ h)) p).totalDegree ≤ m := by
  classical
  unfold degreeGuard
  rw [Language.Formula.realize_iInf]
  let S := p.support.filter fun d => m < d.sum (fun _ n => n)
  change (∀ d : ↥S, (paramTerm h (p.coeff d.val)).realize v = (0 : F)) ↔ _
  simp only [realize_paramTerm]
  constructor
  · intro hz
    apply Finset.sup_le
    intro d hd
    by_contra! hbig
    have hne := mem_support_iff.mp hd
    rw [coeff_map] at hne
    have hmem : d ∈ p.support := mem_support_iff.mpr (fun z => hne (by simp [z]))
    exact hne (hz ⟨d, Finset.mem_filter.mpr ⟨hmem, hbig⟩⟩)
  · intro hd d
    have hbig := (Finset.mem_filter.mp d.property).2
    by_contra hn
    have hm : d.val ∈ (MvPolynomial.map (assignParam (v ∘ h)) p).support :=
      mem_support_iff.mpr (by simpa only [coeff_map] using hn)
    exact (Nat.not_le_of_lt hbig) ((le_totalDegree hm).trans hd)

noncomputable def equalGuard {I J α V : Type} (h : I → α) (j : J → α)
    (p : MvPolynomial V (ParamPoly I)) (q : MvPolynomial V (ParamPoly J)) :
    Language.ring.Formula α := by
  classical
  exact Language.Formula.iInf fun d : ↥(p.support ∪ q.support) =>
    (paramTerm h (p.coeff d.val)).equal (paramTerm j (q.coeff d.val))

theorem realize_equalGuard {I J α V F : Type} [Field F] (h : I → α) (j : J → α)
    (p : MvPolynomial V (ParamPoly I)) (q : MvPolynomial V (ParamPoly J)) (v : α → F) :
    (equalGuard h j p q).Realize v ↔
      MvPolynomial.map (assignParam (v ∘ h)) p = MvPolynomial.map (assignParam (v ∘ j)) q := by
  classical
  unfold equalGuard
  rw [Language.Formula.realize_iInf]
  change (∀ d : ↥(p.support ∪ q.support),
    (paramTerm h (p.coeff d.val)).realize v = (paramTerm j (q.coeff d.val)).realize v) ↔ _
  simp only [realize_paramTerm]
  constructor
  · intro hz
    apply MvPolynomial.ext
    intro d
    rw [coeff_map, coeff_map]
    by_cases hd : d ∈ p.support ∪ q.support
    · exact hz ⟨d,hd⟩
    · have hp : p.coeff d = 0 := not_not.mp fun hn =>
        hd (Finset.mem_union.mpr (Or.inl (mem_support_iff.mpr hn)))
      have hq : q.coeff d = 0 := not_not.mp fun hn =>
        hd (Finset.mem_union.mpr (Or.inr (mem_support_iff.mpr hn)))
      simp [hp, hq]
  · intro h d
    simpa only [coeff_map] using congrArg (fun z : MvPolynomial V F => z.coeff d.val) h

noncomputable def fixedBudgetFormula (α : Type) (m s : ℕ) : Language.ring.Formula α := by
  classical
  exact Language.Formula.iInf fun w : SizePair m =>
    Language.Formula.iInf fun D : Layout (Fin w.val.1.val ⊕ Fin w.val.2.val) m =>
      Language.Formula.iAlls (Fin m) <| (degreeGuard Sum.inr (universalPoly D) m).imp <|
        Language.Formula.iSup fun E : Layout (Fin w.val.1.val) s =>
          Language.Formula.iExs (Fin s) <| equalGuard (fun i => Sum.inl (Sum.inr i)) Sum.inr
            (boolSum (universalPoly D)) (universalPoly E)

theorem realize_fixedBudgetFormula {α F : Type} [Field F] (v : α → F) (m s : ℕ) :
    (fixedBudgetFormula α m s).Realize v ↔ layoutBudget F m s := by
  classical
  unfold fixedBudgetFormula layoutBudget
  simp only [Language.Formula.realize_iInf, Language.Formula.realize_iSup,
    Language.Formula.realize_iAlls, Language.Formula.realize_iExs, Language.Formula.realize_imp,
    realize_degreeGuard, realize_equalGuard] <;> rfl

noncomputable def fixedBudgetSentence (m s : ℕ) : Language.ring.Sentence :=
  fixedBudgetFormula _ m s

theorem realize_fixedBudgetSentence (F : Type) [Field F] (m s : ℕ) :
    (fixedBudgetSentence m s).Realize F ↔ finiteBudget F m s :=
  (realize_fixedBudgetFormula _ m s).trans (finiteBudget_iff_layoutBudget F m s).symm

#find ∀ (F : Type) [Ring F], Language.ring.Structure F
#check Ring.ringStructure
#check Ring.CompatibleRing



end Problem
