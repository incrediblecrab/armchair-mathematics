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

noncomputable def boolSum {F V : Type} [CommSemiring F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : MvPolynomial V F :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

structure BudgetVerifier (F : Type) [CommSemiring F] (m : ℕ) where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  poly : MvPolynomial (vars ⊕ Fin bits) F
  card_le : Fintype.card (vars ⊕ Fin bits) ≤ m
  degree_le : poly.totalDegree ≤ m
  circuit : Computes poly m

attribute [instance] BudgetVerifier.fin

def B (F : Type) [CommSemiring F] (m s : ℕ) : Prop :=
  ∀ v : BudgetVerifier F m, Computes (boolSum v.poly) s

theorem budget_pad {F V : Type} [CommSemiring F] {p : MvPolynomial V F}
    {s t : ℕ} (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hp⟩ := h
  let L : ℕ → MvPolynomial V F := fun i => if i < s then l i else C 0
  refine ⟨L, ?_, o, lt_of_lt_of_le ho hst, by simpa [L, ho] using hp⟩
  intro i hi
  by_cases his : i < s
  · rcases hl i his with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, k, hk, ha⟩ | ⟨j, hj, k, hk, hm⟩
    · exact Or.inl ⟨v, by simpa [L, his] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [L, his] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, k, hk, by
        simpa [L, his, hj.trans his, hk.trans his] using ha⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, k, hk, by
        simpa [L, his, hj.trans his, hk.trans his] using hm⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L, his]⟩)

theorem budget_add {F V : Type} [CommSemiring F] {p q : MvPolynomial V F}
    {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (p + q) (s + t + 1) := by
  obtain ⟨l, hl, o, ho, hop⟩ := hp
  obtain ⟨k, hk, u, hu, huq⟩ := hq
  let L : ℕ → MvPolynomial V F := fun i =>
    if i < s then l i else if i < s + t then k (i - s) else p + q
  have left (i : ℕ) (h : i < s) : L i = l i := by simp [L, h]
  have right (i : ℕ) (h : i < t) : L (s + i) = k i := by simp [L, h]
  have last : L (s + t) = p + q := by simp [L]
  refine ⟨L, ?_, s + t, by omega, last⟩
  intro i hi
  by_cases h : i < s
  · rcases hl i h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, a, ha, hh⟩ | ⟨j, hj, a, ha, hh⟩
    · exact Or.inl ⟨v, (left i h).trans hv⟩
    · exact Or.inr (Or.inl ⟨c, (left i h).trans hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, a, ha, by
        simpa only [left i h, left j (hj.trans h), left a (ha.trans h)] using hh⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, a, ha, by
        simpa only [left i h, left j (hj.trans h), left a (ha.trans h)] using hh⟩))
  · by_cases h' : i < s + t
    · obtain ⟨d, rfl⟩ : ∃ d, i = s + d := ⟨i - s, by omega⟩
      have hd : d < t := by omega
      rcases hk d hd with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, a, ha, hh⟩ | ⟨j, hj, a, ha, hh⟩
      · exact Or.inl ⟨v, (right _ hd).trans hv⟩
      · exact Or.inr (Or.inl ⟨c, (right _ hd).trans hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨s+j, by omega, s+a, by omega, by
          simpa only [right d hd, right j (hj.trans hd), right a (ha.trans hd)] using hh⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s+j, by omega, s+a, by omega, by
          simpa only [right d hd, right j (hj.trans hd), right a (ha.trans hd)] using hh⟩))
    · obtain rfl : i = s + t := by omega
      exact Or.inr (Or.inr (Or.inl ⟨o, by omega, s+u, by omega, by
        rw [last, left o ho, right u hu, hop, huq]⟩))

theorem budget_eval {F V : Type} [CommSemiring F] {r s : ℕ}
    {p : MvPolynomial (V ⊕ Fin r) F} (h : Computes p s) (e : Fin r → Bool) :
    Computes (aeval (Sum.elim (X : V → MvPolynomial V F) fun i => if e i then 1 else 0) p) s := by
  let A := aeval (R := F) (Sum.elim (X : V → MvPolynomial V F) fun i : Fin r => if e i then 1 else 0)
  obtain ⟨l, hl, o, ho, hout⟩ := h
  refine ⟨fun i => A (l i), ?_, o, ho, congrArg A hout⟩
  intro i hi
  rcases hl i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, k, hk, ha⟩ | ⟨j, hj, k, hk, hm⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [A, hv]⟩
    | inr b =>
      exact Or.inr (Or.inl ⟨if e b then 1 else 0, by cases hb : e b <;> simp [A, hv, hb]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [A, hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, k, hk, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hj, k, hk, by simp [hm]⟩))

theorem budget_sum {F V I : Type} [CommSemiring F] (u : Finset I)
    (p : I → MvPolynomial V F) (s : ℕ) (h : ∀ i, Computes (p i) s) :
    Computes (∑ i ∈ u, p i) (1 + u.card * (s + 1)) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa using (show Computes (0 : MvPolynomial V F) 1 from
      ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by decide, rfl⟩)
  | @insert i u hi ih =>
    simpa [hi, Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      budget_add (h i) ih

theorem budget_enum (F : Type) [CommSemiring F] (m : ℕ) :
    B F m (1 + 2^m * (m + 1)) := by
  intro v
  have hr : v.bits ≤ m := by
    have hc := v.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  apply budget_pad (budget_sum Finset.univ _ m (budget_eval v.circuit))
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  gcongr

theorem budget_worst (F : Type) [CommSemiring F] (n : ℕ) :
    ∃ v : BudgetVerifier F (n+1), ∀ s, Computes (boolSum v.poly) s → B F (n+1) s := by
  classical
  have hex : ∃ k, B F (n+1) k := ⟨_, budget_enum F (n+1)⟩
  let k := Nat.find hex
  have good : B F (n+1) k := Nat.find_spec hex
  by_cases hk : k = 0
  · let v : BudgetVerifier F (n+1) := {
      vars := Fin 0, bits := 0, poly := 0, card_le := by simp, degree_le := by simp
      circuit := ⟨fun _ => C 0, fun _ _ => Or.inr (Or.inl ⟨0,rfl⟩), 0, by omega, by simp⟩ }
    exact ⟨v, fun s _ w => budget_pad (good w) (by omega)⟩
  · have bad : ¬ B F (n+1) (k-1) := by
      intro h
      have h' : k ≤ k-1 := Nat.find_min' hex h
      omega
    obtain ⟨v, hv⟩ := Classical.not_forall.mp bad
    refine ⟨v, fun s hs w => budget_pad (good w) ?_⟩
    by_contra! h
    exact hv (budget_pad hs (by omega))

theorem uniform_budget_of_eq (F : Type) [CommSemiring F] (he : VP F = VNP F) :
    ∃ a : ℕ, ∀ m : ℕ, B F m (m^a+a) := by
  classical
  choose v hv using budget_worst F
  let f : Family F := { vars := fun n => (v n).vars, poly := fun n => boolSum (v n).poly }
  have hf : f ∈ VNP F := by
    refine ⟨fun n => (v n).bits, fun n => (v n).poly, ⟨1, fun n => ?_⟩, fun n => rfl⟩
    simpa only [pow_one] using
      And.intro (v n).card_le (And.intro (v n).degree_le (v n).circuit)
  rw [← he] at hf
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, fun m w => ?_⟩
  have h := hv m _ (ha m).2.2
  let w' : BudgetVerifier F (m+1) := {
    vars := w.vars, bits := w.bits, poly := w.poly
    card_le := w.card_le.trans (Nat.le_succ m)
    degree_le := w.degree_le.trans (Nat.le_succ m)
    circuit := budget_pad w.circuit (Nat.le_succ m) }
  exact h w'

theorem budget_sum_degree {F V I : Type} [CommSemiring F] (u : Finset I)
    (q : I → MvPolynomial V F) (D : ℕ) (h : ∀ i ∈ u, (q i).totalDegree ≤ D) :
    (∑ i ∈ u, q i).totalDegree ≤ D := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem boolSum_degree {F V : Type} [Field F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : (boolSum p).totalDegree ≤ p.totalDegree := by
  classical
  apply budget_sum_degree
  intro e _
  let val : V ⊕ Fin r → MvPolynomial V F := Sum.elim X fun i => if e i then 1 else 0
  let A := aeval (R := F) val
  have hd (w : V ⊕ Fin r) : (val w).totalDegree ≤ 1 := by
    cases w with
    | inl j => simp [val]
    | inr j => cases he : e j <;> simp [val, he]
  have hp (w : V ⊕ Fin r) (j : ℕ) : ((val w)^j).totalDegree ≤ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add ih (hd w))
  have hm (d : (V ⊕ Fin r) →₀ ℕ) (c : F) :
      (A (monomial d c)).totalDegree ≤ d.sum (fun _ n => n) := by
    have hp' (u : Finset (V ⊕ Fin r)) :
        (∏ j ∈ u, (val j)^(d j)).totalDegree ≤ ∑ j ∈ u, d j := by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert j u hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add (hp _ _) ih)
    change ((aeval val) (monomial d c)).totalDegree ≤ _
    rw [aeval_monomial]
    change (C c * ∏ j ∈ d.support, (val j)^(d j)).totalDegree ≤ ∑ j ∈ d.support, d j
    exact (totalDegree_mul _ _).trans (by simpa using hp' d.support)
  change (A p).totalDegree ≤ p.totalDegree
  conv_lhs => rw [p.as_sum, map_sum]
  exact budget_sum_degree _ _ _ (fun d hd' => (hm d _).trans (le_totalDegree hd'))

theorem budget_comp (a b : ℕ) : ∃ c : ℕ, ∀ n : ℕ,
    n^b+b ≤ n^c+c ∧ (n^b+b)^a+a ≤ n^c+c := by
  let c := (1+b)^a + a + (b+1)*a + b + 1
  refine ⟨c, fun n => ?_⟩
  by_cases h : n ≤ 1
  · have h1 := Nat.pow_le_pow_left h b
    simp only [one_pow] at h1
    have h2 := Nat.pow_le_pow_left (Nat.add_le_add_right h1 b) a
    dsimp [c]
    constructor <;> omega
  · have hn : 2 ≤ n := by omega
    have big (j : ℕ) : j ≤ n^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have hj : 0 < n^j := pow_pos (by omega) _
        have hh := Nat.mul_le_mul_left (n^j) hn
        omega
    have hb : n^b+b ≤ n^(b+1) := by
      rw [pow_succ]
      have h1 := big b
      have h2 := Nat.mul_le_mul_left (n^b) hn
      omega
    have hc1 : b+1 ≤ c := by dsimp [c]; omega
    have hc2 : (b+1)*a ≤ c := by dsimp [c]; omega
    have p1 : n^(b+1) ≤ n^c := Nat.pow_le_pow_right (by omega) hc1
    have p2 : n^((b+1)*a) ≤ n^c := Nat.pow_le_pow_right (by omega) hc2
    have p3 := Nat.pow_le_pow_left hb a
    rw [← pow_mul] at p3
    have hac : a ≤ c := by dsimp [c]; omega
    constructor <;> omega

theorem vp_eq_vnp_iff_uniform_budget (F : Type) [Field F] :
    VP F = VNP F ↔ ∃ a : ℕ, ∀ m : ℕ, B F m (m^a+a) := by
  constructor
  · exact uniform_budget_of_eq F
  · rintro ⟨a, ha⟩
    apply Set.Subset.antisymm (vp_subset_vnp F)
    rintro f ⟨r, g, ⟨b, hb⟩, hout⟩
    obtain ⟨c, hc⟩ := budget_comp a b
    refine ⟨c, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := hb n
    let v : BudgetVerifier F (n^b+b) := {
      vars := f.vars n, bits := r n, poly := g n
      card_le := hv, degree_le := hd, circuit := hs }
    have hsum : Fintype.card (f.vars n) + r n ≤ n^b+b := by simpa using hv
    have hvars : Fintype.card (f.vars n) ≤ n^b+b := by omega
    rw [show f.poly n = boolSum (g n) from hout n]
    exact ⟨hvars.trans (hc n).1, (boolSum_degree _).trans (hd.trans (hc n).1),
      budget_pad (ha _ v) (hc n).2⟩



end Problem
