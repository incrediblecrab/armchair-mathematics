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

namespace CarryCost

abbrev Poly (R V : Type) [CommSemiring R] := MvPolynomial V R

def Step {R V : Type} [CommSemiring R] (s : ℕ) (l : ℕ → Poly R V) (p : Poly R V) : Prop :=
  (∃ v : V, p = X v) ∨ (∃ a : R, p = C a) ∨
    (∃ i < s, ∃ j < s, p = l i + l j) ∨ (∃ i < s, ∃ j < s, p = l i * l j)

theorem step_prefix {R V : Type} [CommSemiring R] {s : ℕ} {l l' : ℕ → Poly R V}
    {p : Poly R V} (h : Step s l p) (he : ∀ i < s, l i = l' i) : Step s l' p := by
  rcases h with hv | hc | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [← he i hi, ← he j hj]; exact ha⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [← he i hi, ← he j hj]; exact hm⟩))

structure Tape (R V : Type) [CommSemiring R] where
  size : ℕ
  val : ℕ → Poly R V
  valid : ∀ i < size, Step i val (val i)

namespace Tape

variable {R V : Type} [CommSemiring R]

def Has (l : Tape R V) (p : Poly R V) : Prop := ∃ i < l.size, l.val i = p
def Keeps (l u : Tape R V) : Prop := ∀ p, l.Has p → u.Has p
def Can (l : Tape R V) (s : ℕ) (Q : Tape R V → Prop) : Prop :=
  ∃ u, l.Keeps u ∧ u.size ≤ l.size + s ∧ Q u

theorem computes {l : Tape R V} {p : Poly R V} (h : l.Has p) : Computes p l.size :=
  ⟨l.val, l.valid, h⟩

theorem seq {l : Tape R V} {a b : ℕ} {Q Z : Tape R V → Prop}
    (h : l.Can a Q) (g : ∀ t, l.Keeps t → Q t → t.Can b Z) : l.Can (a + b) Z := by
  obtain ⟨t, hlt, ht, hq⟩ := h
  obtain ⟨u, htu, hu, hz⟩ := g t hlt hq
  exact ⟨u, fun p hp => htu p (hlt p hp), by omega, hz⟩

theorem gate (l : Tape R V) (p : Poly R V) (h : Step l.size l.val p) :
    l.Can 1 (fun u => u.Has p) := by
  let f (i : ℕ) := if i = l.size then p else l.val i
  have he (i : ℕ) (hi : i < l.size) : l.val i = f i := by
    simp [f, Nat.ne_of_lt hi]
  let u : Tape R V := {
    size := l.size + 1
    val := f
    valid := by
      intro i hi
      by_cases e : i = l.size
      · subst i
        have hf : f l.size = p := by simp [f]
        rw [hf]
        exact step_prefix h he
      · have hi' : i < l.size := by omega
        rw [← he i hi']
        exact step_prefix (l.valid i hi') (fun j hj => he j (hj.trans hi')) }
  refine ⟨u, ?_, le_rfl, l.size, Nat.lt_succ_self _, ?_⟩
  · rintro q ⟨i, hi, hq⟩
    exact ⟨i, Nat.lt_succ_of_lt hi, (he i hi).symm.trans hq⟩
  · change f l.size = p
    simp [f]

theorem zeroGate (l : Tape R V) : l.Can 1 (fun u => u.Has 0) :=
  gate l 0 (Or.inr (Or.inl ⟨0, by simp⟩))

theorem addGate {l : Tape R V} {p q : Poly R V} (hp : l.Has p) (hq : l.Has q) :
    l.Can 1 (fun u => u.Has (p + q)) := by
  obtain ⟨i, hi, ←⟩ := hp
  obtain ⟨j, hj, ←⟩ := hq
  exact gate _ _ (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩)))

theorem mulGate {l : Tape R V} {p q : Poly R V} (hp : l.Has p) (hq : l.Has q) :
    l.Can 1 (fun u => u.Has (p * q)) := by
  obtain ⟨i, hi, ←⟩ := hp
  obtain ⟨j, hj, ←⟩ := hq
  exact gate _ _ (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)))

theorem dot {I : Type} [Fintype I] (l : Tape R V) (a b : I → Poly R V)
    (ha : ∀ i, l.Has (a i)) (hb : ∀ i, l.Has (b i)) :
    l.Can (1 + 2 * Fintype.card I) (fun u => u.Has (∑ i, a i * b i)) := by
  classical
  suffices hh : ∀ S : Finset I, l.Can (1 + 2 * S.card)
      (fun u => u.Has (∑ i ∈ S, a i * b i)) by exact hh Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using zeroGate l
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    have he : 1 + 2 * (S.card + 1) = (1 + 2 * S.card) + (1 + 1) := by omega
    rw [he]
    apply seq ih
    intro t ht hs
    apply seq (mulGate (ht _ (ha i)) (ht _ (hb i)))
    intro u hu hp
    exact addGate hp (hu _ hs)

theorem batch {I : Type} [Fintype I] (l : Tape R V) (s : ℕ) (p : I → Poly R V)
    (h : ∀ t : Tape R V, l.Keeps t → ∀ i, t.Can s (fun u => u.Has (p i))) :
    l.Can (Fintype.card I * s) (fun u => ∀ i, u.Has (p i)) := by
  classical
  have aux (S : Finset I) : l.Can (S.card * s) (fun u => ∀ i ∈ S, u.Has (p i)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨l, fun _ hp => hp, by simp, by simp⟩
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
      apply seq ih
      intro t ht hS
      obtain ⟨u, hu, hs, hp⟩ := h t ht i
      refine ⟨u, hu, hs, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hp
      · exact hu _ (hS j hj)
  obtain ⟨u, he, hs, hu⟩ := aux Finset.univ
  exact ⟨u, he, hs, fun i => hu i (Finset.mem_univ _)⟩

theorem matrixGate {I : Type} [Fintype I] (l : Tape R V) (A B : Matrix I I (Poly R V))
    (ha : ∀ i j, l.Has (A i j)) (hb : ∀ i j, l.Has (B i j)) :
    l.Can ((Fintype.card I * Fintype.card I) * (1 + 2 * Fintype.card I))
      (fun t => ∀ i j, t.Has ((A * B) i j)) := by
  classical
  let p (z : I × I) := (A * B) z.1 z.2
  have h := batch l (1 + 2 * Fintype.card I) p (fun t ht z => by
    dsimp only [p]
    rw [Matrix.mul_apply]
    exact dot t _ _ (fun k => ht _ (ha z.1 k)) (fun k => ht _ (hb k z.2)))
  obtain ⟨u, he, hs, hu⟩ := h
  exact ⟨u, he, by simpa using hs, fun i j => hu (i,j)⟩

end Tape
end CarryCost



end Problem
