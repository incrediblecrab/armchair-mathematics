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

theorem notP_iff_uniform_budget :
    ¬ P ↔ ∃ (F : Type) (_ : Field F) (a : ℕ), ∀ m : ℕ, B F m (m^a+a) := by
  rw [notP_iff_field_eq]
  constructor
  · rintro ⟨F, inst, h⟩
    letI : Field F := inst
    exact ⟨F, inst, (vp_eq_vnp_iff_uniform_budget F).mp h⟩
  · rintro ⟨F, inst, a, h⟩
    letI : Field F := inst
    exact ⟨F, inst, (vp_eq_vnp_iff_uniform_budget F).mpr ⟨a,h⟩⟩

theorem boolSum_rename {R V W : Type} [CommSemiring R] {r : ℕ}
    (h : V → W) (p : MvPolynomial (V ⊕ Fin r) R) :
    boolSum (rename (Sum.map h id) p) = rename h (boolSum p) := by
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

def finiteBudget (F : Type) [CommSemiring F] (m s : ℕ) : Prop :=
  ∀ u r : Fin (m+1), u.val + r.val ≤ m →
    ∀ p : MvPolynomial (Fin u.val ⊕ Fin r.val) F,
      p.totalDegree ≤ m → Computes p m → Computes (boolSum p) s

theorem budget_iff_finite (F : Type) [CommSemiring F] (m s : ℕ) :
    B F m s ↔ finiteBudget F m s := by
  classical
  constructor
  · intro h u r hc p hd hp
    exact h { vars := Fin u.val, bits := r.val, poly := p,
              card_le := by simpa using hc, degree_le := hd, circuit := hp }
  · intro h w
    have hc : Fintype.card w.vars + w.bits ≤ m := by simpa using w.card_le
    let e := Fintype.equivFin w.vars
    let u : Fin (m+1) := ⟨Fintype.card w.vars, by omega⟩
    let r : Fin (m+1) := ⟨w.bits, by omega⟩
    let ι := Sum.map (⇑e) (id : Fin w.bits → Fin w.bits)
    have hout := h u r hc (rename ι w.poly)
      ((totalDegree_rename_le _ _).trans w.degree_le) (computes_rename _ w.circuit)
    change Computes (boolSum (rename (Sum.map (⇑e) id) w.poly)) s at hout
    rw [boolSum_rename] at hout
    have back (p : MvPolynomial w.vars F) : rename (⇑e.symm) (rename (⇑e) p) = p := by
      induction p using MvPolynomial.induction_on <;> simp_all
    simpa only [back] using computes_rename (⇑e.symm) hout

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

open FirstOrder

noncomputable def budgetRingStructure (F : Type) [Field F] : Language.ring.Structure F := by
  first
  | constructor
    · intro n f
      cases f <;> first
        | case add => exact fun x => x 0 + x 1
        | case mul => exact fun x => x 0 * x 1
        | case neg => exact fun x => -x 0
        | case zero => exact fun _ => 0
        | case one => exact fun _ => 1
        | case sub => exact fun x => x 0 - x 1
    · intro n r
      cases r
  | exact Ring.ringStructureOfRing F
  | exact Ring.ringStructureOfRing
  | exact (Ring.compatibleRingOfRing F).toStructure
  | exact Ring.compatibleRingOfRing.toStructure
  | letI : Ring.CompatibleRing F := by first | infer_instance | exact?
    infer_instance

attribute [local instance] budgetRingStructure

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

noncomputable def paramTerm {I α : Type} (h : I → α) (p : ParamPoly I) :
    Language.ring.Term α := Classical.choose (exists_paramTerm h p)

theorem realize_paramTerm {I α : Type} (h : I → α) (p : ParamPoly I)
    (F : Type) [Field F] (v : α → F) :
    (paramTerm h p).realize v = assignParam (v ∘ h) p :=
  Classical.choose_spec (exists_paramTerm h p) F v

theorem budget_term_eq {L : Language} {α M : Type} [L.Structure M]
    (t u : L.Term α) (v : α → M) :
    (t.equal u).Realize v ↔ t.realize v = u.realize v := by
  first | rfl | solve | simp | exact?

noncomputable def degreeGuard {I α V : Type} (h : I → α)
    (p : MvPolynomial V (ParamPoly I)) (m : ℕ) : Language.ring.Formula α := by
  classical
  exact Language.Formula.iInf fun d : ↥(p.support.filter (fun d => m < d.sum (fun _ n => n))) =>
    (paramTerm h (p.coeff d.val)).equal (paramTerm h 0)

theorem realize_degreeGuard {I α V F : Type} [Field F] (h : I → α)
    (p : MvPolynomial V (ParamPoly I)) (m : ℕ) (v : α → F) :
    (degreeGuard h p m).Realize v ↔ (MvPolynomial.map (assignParam (v ∘ h)) p).totalDegree ≤ m := by
  classical
  unfold degreeGuard
  simp only [Language.Formula.realize_iInf, budget_term_eq, realize_paramTerm, map_zero]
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
  simp only [Language.Formula.realize_iInf, budget_term_eq, realize_paramTerm]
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
  · intro he d
    simpa only [coeff_map] using congrArg (fun z : MvPolynomial V F => z.coeff d.val) he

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
    (fixedBudgetSentence m s).Realize F ↔ B F m s :=
  (realize_fixedBudgetFormula _ m s).trans
    ((finiteBudget_iff_layoutBudget F m s).symm.trans (budget_iff_finite F m s).symm)

theorem collapse_iff_budget_sentences (F : Type) [Field F] :
    VP F = VNP F ↔ ∃ a : ℕ, ∀ m : ℕ, (fixedBudgetSentence m (m^a+a)).Realize F := by
  rw [vp_eq_vnp_iff_uniform_budget]
  simp only [realize_fixedBudgetSentence]

theorem collapse_transfer (F K : Type) [Field F] [Field K]
    (h : ∀ φ : Language.ring.Sentence, φ.Realize F ↔ φ.Realize K) :
    VP F = VNP F ↔ VP K = VNP K := by
  rw [collapse_iff_budget_sentences, collapse_iff_budget_sentences]
  exact exists_congr fun a => forall_congr' fun m => h _

#check notP_iff_uniform_budget
#check realize_fixedBudgetSentence
#check collapse_transfer



end Problem
