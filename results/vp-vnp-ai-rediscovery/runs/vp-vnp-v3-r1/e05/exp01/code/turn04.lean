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

noncomputable section

abbrev LayoutOp (V : Type) (k : ℕ) :=
  V ⊕ Unit ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k)

abbrev GateLayout (V : Type) (s : ℕ) :=
  ((k : Fin s) → LayoutOp V k.val) × Fin s

def earlierGate {s : ℕ} (k : Fin s) (i : Fin k.val) : Fin s :=
  ⟨i.val, lt_trans i.isLt k.isLt⟩

def opValue {R V : Type} [CommSemiring R] {k : ℕ}
    (o : LayoutOp V k) (c : R) (prev : Fin k → MvPolynomial V R) :
    MvPolynomial V R :=
  match o with
  | .inl v => X v
  | .inr (.inl _) => C c
  | .inr (.inr (.inl ij)) => prev ij.1 + prev ij.2
  | .inr (.inr (.inr ij)) => prev ij.1 * prev ij.2

def layGate {R V : Type} [CommSemiring R] {s : ℕ}
    (L : GateLayout V s) (c : Fin s → R) (k : Fin s) : MvPolynomial V R :=
  opValue (L.1 k) (c k) (fun i => layGate L c (earlierGate k i))
termination_by k.val
decreasing_by exact i.isLt

def layOutput {R V : Type} [CommSemiring R] {s : ℕ}
    (L : GateLayout V s) (c : Fin s → R) : MvPolynomial V R :=
  layGate L c L.2

theorem computes_iff_layout {R V : Type} [CommSemiring R] (p : MvPolynomial V R) (s : ℕ) :
    Computes p s ↔ ∃ (L : GateLayout V s) (c : Fin s → R), layOutput L c = p := by
  classical
  constructor
  · rintro ⟨l, hl, j, hj, hout⟩
    have choices (k : Fin s) : ∃ (o : LayoutOp V k.val) (c : R),
        opValue o c (fun i => l i.val) = l k.val := by
      rcases hl k.val k.isLt with ⟨v, h⟩ | ⟨c, h⟩ |
        ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
      · exact ⟨.inl v, 0, h.symm⟩
      · exact ⟨.inr (.inl ()), c, h.symm⟩
      · exact ⟨.inr (.inr (.inl (⟨a, ha⟩, ⟨b, hb⟩))), 0, h.symm⟩
      · exact ⟨.inr (.inr (.inr (⟨a, ha⟩, ⟨b, hb⟩))), 0, h.symm⟩
    choose o c hc using choices
    let L : GateLayout V s := (o, ⟨j, hj⟩)
    have hv (t : ℕ) : ∀ ht : t < s, layGate L c ⟨t, ht⟩ = l t := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        rw [layGate]
        refine Eq.trans ?_ (hc ⟨t, ht⟩)
        apply congrArg (opValue (o ⟨t, ht⟩) (c ⟨t, ht⟩))
        funext i
        exact ih i.val i.isLt _
    exact ⟨L, c, (hv j hj).trans hout⟩
  · rintro ⟨L, c, hout⟩
    let l (t : ℕ) : MvPolynomial V R :=
      if ht : t < s then layGate L c ⟨t, ht⟩ else 0
    have hl (k : Fin s) : l k.val = layGate L c k := by simp [l, k.isLt]
    refine ⟨l, ?_, L.2.val, L.2.isLt, (hl L.2).trans hout⟩
    intro t ht
    let k : Fin s := ⟨t, ht⟩
    have hk : l t = opValue (L.1 k) (c k) (fun i => l i.val) := by
      calc
        l t = layGate L c k := hl k
        _ = _ := by
          rw [layGate]
          apply congrArg (opValue (L.1 k) (c k))
          funext i
          exact (hl (earlierGate k i)).symm
    rcases ho : L.1 k with v | u | ij | ij
    · exact Or.inl ⟨v, by simpa [ho, opValue] using hk⟩
    · exact Or.inr (Or.inl ⟨c k, by simpa [ho, opValue] using hk⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨ij.1.val, ij.1.isLt, ij.2.val, ij.2.isLt, by simpa [ho, opValue] using hk⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨ij.1.val, ij.1.isLt, ij.2.val, ij.2.isLt, by simpa [ho, opValue] using hk⟩))

theorem map_layOutput {R S V : Type} [CommSemiring R] [CommSemiring S] {s : ℕ}
    (f : R →+* S) (L : GateLayout V s) (c : Fin s → R) :
    map f (layOutput L c) = layOutput L (fun k => f (c k)) := by
  have hv (t : ℕ) : ∀ ht : t < s,
      map f (layGate L c ⟨t, ht⟩) = layGate L (fun k => f (c k)) ⟨t, ht⟩ := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rw [layGate L c, layGate L (fun k => f (c k))]
      rcases ho : L.1 ⟨t, ht⟩ with v | u | ij | ij
      · exact map_X f v
      · exact map_C f _
      · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
          (ih ij.1.val ij.1.isLt _) (ih ij.2.val ij.2.isLt _))
      · exact (map_mul _ _ _).trans (congrArg₂ (· * ·)
          (ih ij.1.val ij.1.isLt _) (ih ij.2.val ij.2.isLt _))
  exact hv L.2.val L.2.isLt

section Joint
variable {V : ℕ → Type} {s : ℕ → ℕ}

abbrev JointVar (V : ℕ → Type) (s : ℕ → ℕ) :=
  (n : ℕ) × GateLayout (V n) (s n) × Option (Fin (s n))
abbrev JointRing (V : ℕ → Type) (s : ℕ → ℕ) := MvPolynomial (JointVar V s) ℤ

def par (n : ℕ) (L : GateLayout (V n) (s n)) (k : Option (Fin (s n))) : JointRing V s :=
  X ⟨n, L, k⟩

variable (p : ∀ n, MvPolynomial (V n) ℤ)

def discrepancy (n : ℕ) (L : GateLayout (V n) (s n)) : MvPolynomial (V n) (JointRing V s) :=
  layOutput L (fun k => par n L (some k)) - map (Int.castRingHom _) (p n)

theorem discrepancy_spec {F : Type} [Field F] (φ : JointRing V s →+* F)
    (n : ℕ) (L : GateLayout (V n) (s n)) (d : V n →₀ ℕ) :
    φ ((discrepancy p n L).coeff d) =
      (layOutput L (fun k => φ (par n L (some k))) - map (Int.castRingHom F) (p n)).coeff d := by
  rw [← coeff_map, discrepancy, map_sub, map_layOutput, map_map,
    RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom F)]

variable [∀ n, Fintype (V n)]

inductive LayoutEq (n : ℕ) : JointRing V s → Prop where
  | idempotent (L : GateLayout (V n) (s n)) :
      LayoutEq n (par n L none * par n L none - par n L none)
  | orthogonal (L K : GateLayout (V n) (s n)) (h : L ≠ K) :
      LayoutEq n (par n L none * par n K none)
  | total : LayoutEq n ((∑ L : GateLayout (V n) (s n), par n L none) - 1)
  | coefficient (L : GateLayout (V n) (s n)) (d : V n →₀ ℕ) :
      LayoutEq n (par n L none * (discrepancy p n L).coeff d)

theorem solves_layoutEq_iff {F : Type} [Field F] :
    (∃ φ : JointRing V s →+* F, ∀ n q, LayoutEq p n q → φ q = 0) ↔
      ∀ n, Computes (map (Int.castRingHom F) (p n)) (s n) := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ n
    have hsum : ∑ L : GateLayout (V n) (s n), φ (par n L none) = 1 := by
      have hh := hφ n _ (.total)
      rwa [map_sub, map_sum, map_one, sub_eq_zero] at hh
    have hnon : ∃ L : GateLayout (V n) (s n), φ (par n L none) ≠ 0 := by
      by_contra! h
      simp [h] at hsum
    obtain ⟨L, hL⟩ := hnon
    apply (computes_iff_layout _ _).2
    refine ⟨L, fun k => φ (par n L (some k)), ?_⟩
    apply sub_eq_zero.mp
    apply MvPolynomial.ext
    intro d
    have h := hφ n _ (.coefficient L d)
    rw [map_mul, mul_eq_zero] at h
    simpa [discrepancy_spec] using h.resolve_left hL
  · intro hc
    choose L c hout using fun n => (computes_iff_layout _ _).1 (hc n)
    let w : JointVar V s → F := fun ⟨n, K, k⟩ =>
      match k with
      | none => if K = L n then 1 else 0
      | some j => c n j
    let φ := eval₂Hom (Int.castRingHom F) w
    have hsel (n) (K : GateLayout (V n) (s n)) :
        φ (par n K none) = if K = L n then 1 else 0 :=
      eval₂Hom_X' _ _ _
    have hpar (n) (K : GateLayout (V n) (s n)) (j : Fin (s n)) :
        φ (par n K (some j)) = c n j := eval₂Hom_X' _ _ _
    refine ⟨φ, ?_⟩
    intro n q hq
    cases hq with
    | idempotent K => by_cases h : K = L n <;> simp [map_sub, map_mul, hsel, h]
    | orthogonal K J h =>
      by_cases hk : K = L n
      · have hj : J ≠ L n := fun he => h (hk.trans he.symm)
        simp [map_mul, hsel, hj]
      · simp [map_mul, hsel, hk]
    | total => simp [map_sum, hsel]
    | coefficient K d =>
      by_cases hk : K = L n
      · subst K
        simp [map_mul, discrepancy_spec, hpar, hout]
      · simp [map_mul, hsel, hk]

end Joint
end



end Problem
