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

-- library carried over from vp-vnp-v3-r1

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

namespace DenseOutput

private def Legal {R V : Type} [CommSemiring R] (l : ℕ → MvPolynomial V R)
    (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem shifted {R V : Type} [CommSemiring R]
    {l u : ℕ → MvPolynomial V R} {k : ℕ} (a : ℕ) (h : Legal l k)
    (he : ∀ i ≤ k, u (a + i) = l i) : Legal u (a + k) := by
  rcases h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl ⟨v, (he k le_rfl).trans hv⟩
  · exact Or.inr (Or.inl ⟨c, (he k le_rfl).trans hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a + i, by omega, a + j, by omega, by
      simpa only [he k le_rfl, he i hi.le, he j hj.le] using ha⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a + i, by omega, a + j, by omega, by
      simpa only [he k le_rfl, he i hi.le, he j hj.le] using hm⟩))

private theorem weaken {R V : Type} [CommSemiring R] {p : MvPolynomial V R}
    {s t : ℕ} (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  let u : ℕ → MvPolynomial V R := fun i => if i < s then l i else C 0
  refine ⟨u, ?_, o, by omega, by simpa [u, ho] using hout⟩
  intro k _
  by_cases hk : k < s
  · have hh := shifted (u := u) 0 (show Legal l k from hl k hk) (by
      intro i hi
      simp [u, show i < s by omega])
    simpa only [Legal, Nat.zero_add] using hh
  · exact Or.inr (Or.inl ⟨0, by simp [u, hk]⟩)

private noncomputable def op {R V : Type} [CommSemiring R] (b : Bool)
    (p q : MvPolynomial V R) := if b then p * q else p + q

private theorem joinGates {R V : Type} [CommSemiring R] (b : Bool)
    {p q : MvPolynomial V R} {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (op b p q) (s + t + 1) := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  obtain ⟨m, hm, z, hz, hzout⟩ := hq
  let u : ℕ → MvPolynomial V R := fun i =>
    if i < s then l i else if i < s + t then m (i - s) else op b p q
  have hend : u (s + t) = op b p q := by
    simp [u, show ¬ s + t < s by omega]
  refine ⟨u, ?_, s + t, by omega, hend⟩
  intro k hk
  by_cases h₁ : k < s
  · have hh := shifted (u := u) 0 (show Legal l k from hl k h₁) (by
      intro i hi
      simp [u, show i < s by omega])
    simpa only [Legal, Nat.zero_add] using hh
  · by_cases h₂ : k < s + t
    · have hh := shifted (u := u) s (show Legal m (k - s) from hm _ (by omega)) (by
        intro i hi
        simp [u, show ¬ s + i < s by omega, show s + i < s + t by omega])
      simpa only [Legal, show s + (k - s) = k by omega] using hh
    · have he : k = s + t := by omega
      subst k
      have hp' : u o = p := by simpa [u, ho] using hout
      have hq' : u (s + z) = q := by
        simpa [u, show ¬ s + z < s by omega, show s + z < s + t by omega] using hzout
      cases b with
      | false =>
        exact Or.inr (Or.inr (Or.inl ⟨o, by omega, s + z, by omega, by
          simp [hend, hp', hq', op]⟩))
      | true =>
        exact Or.inr (Or.inr (Or.inr ⟨o, by omega, s + z, by omega, by
          simp [hend, hp', hq', op]⟩))

private theorem constGate {R V : Type} [CommSemiring R] (a : R) :
    Computes (C a : MvPolynomial V R) 1 :=
  ⟨fun _ => C a, fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩), 0, by decide, rfl⟩

private theorem varGate {R V : Type} [CommSemiring R] (i : V) :
    Computes (X i : MvPolynomial V R) 1 :=
  ⟨fun _ => X i, fun _ _ => Or.inl ⟨i, rfl⟩, 0, by decide, rfl⟩

private theorem sumGates {R V I : Type} [CommSemiring R] (t : Finset I)
    (q : I → MvPolynomial V R) (s : ℕ) (h : ∀ i ∈ t, Computes (q i) s) :
    Computes (∑ i ∈ t, q i) (1 + t.card * (s + 1)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using constGate (V := V) (0 : R)
  | @insert i t hi ih =>
    have hh : Computes (q i + ∑ j ∈ t, q j) (s + (1 + t.card * (s + 1)) + 1) :=
      joinGates false (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [show s + (1 + t.card * (s + 1)) + 1 = 1 + (t.card + 1) * (s + 1) by ring] at hh
    simpa [hi] using hh

private noncomputable def letter {V : Type} : Option V → (V →₀ ℕ)
  | none => 0
  | some i => Finsupp.single i 1

private noncomputable def spell {V : Type} {k : ℕ} (w : Fin k → Option V) : V →₀ ℕ :=
  ∑ i, letter (w i)

private theorem word_exists {V : Type} [Fintype V] (k : ℕ) (d : V →₀ ℕ)
    (hb : (∑ i, d i) ≤ k) : ∃ w : Fin k → Option V, spell w = d := by
  classical
  induction k generalizing d with
  | zero =>
    have hz : d = 0 := by
      apply Finsupp.ext
      intro i
      change d i = 0
      have hi : d i ≤ ∑ j, d j :=
        Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ⟨fun _ => none, by simp [spell, letter, hz]⟩
  | succ k ih =>
    by_cases hz : d = 0
    · exact ⟨fun _ => none, by simp [spell, letter, hz]⟩
    · have hn : ∃ j, d j ≠ 0 := by
        by_contra h
        apply hz
        apply Finsupp.ext
        intro i
        change d i = 0
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hn
      let u : V →₀ ℕ := Finsupp.single j 1
      have hle : u ≤ d := by
        intro i
        by_cases hi : i = j
        · subst i
          simpa [u] using Nat.one_le_iff_ne_zero.mpr hj
        · simp [u, hi]
      let c := d - u
      have huc : u + c = d := by
        rw [add_comm]
        exact tsub_add_cancel_of_le hle
      have hsum : (∑ i, u i) + (∑ i, c i) = ∑ i, d i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => congrArg (fun a : V →₀ ℕ => a i) huc
      have hu : (∑ i, u i) = 1 := by simp [u, Finsupp.single_apply]
      obtain ⟨w, hw⟩ := ih c (by omega)
      refine ⟨Fin.cons (some j) w, ?_⟩
      rw [spell, Fin.sum_univ_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ, spell, u, letter] using
        ((congrArg (u + ·) hw).trans huc)

private theorem monomialGates {R V : Type} [CommSemiring R] (a : R)
    {k : ℕ} (w : Fin k → Option V) :
    Computes (monomial (spell w) a) (2 * k + 1) := by
  induction k with
  | zero =>
    rw [show spell w = 0 by simp [spell]]
    exact constGate a
  | succ k ih =>
    let tail : Fin k → Option V := fun i => w i.succ
    have he : spell w = letter (w 0) + spell tail := by
      exact Fin.sum_univ_succ (fun i => letter (w i))
    have hl : Computes (monomial (letter (w 0)) (1 : R)) 1 := by
      cases h : w 0 with
      | none => exact constGate (V := V) (1 : R)
      | some v => exact varGate (R := R) v
    have hh : Computes (monomial (letter (w 0)) (1 : R) * monomial (spell tail) a)
        (1 + (2 * k + 1) + 1) := joinGates true hl (ih tail)
    have hmul : monomial (letter (w 0)) (1 : R) * monomial (spell tail) a =
        monomial (spell w) a := by
      rw [he, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul] at hh
    simpa only [show 1 + (2 * k + 1) + 1 = 2 * (k + 1) + 1 by omega] using hh

theorem computes_of_degree_le {R V : Type} [CommSemiring R] [Fintype V]
    (p : MvPolynomial V R) {k : ℕ} (hp : p.totalDegree ≤ k) :
    Computes p (1 + (Fintype.card V + 1) ^ k * (2 * k + 2)) := by
  classical
  have enc (d : V →₀ ℕ) (hd : d ∈ p.support) : ∃ w : Fin k → Option V, spell w = d := by
    apply word_exists
    calc
      (∑ i, d i) = d.sum (fun _ n => n) := by
        symm
        change (∑ i ∈ d.support, d i) = ∑ i, d i
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        by_contra h
        exact hi (Finsupp.mem_support_iff.mpr h)
      _ ≤ p.totalDegree := le_totalDegree hd
      _ ≤ k := hp
  have hsub : p.support ⊆ Finset.univ.image (spell (V := V) (k := k)) := by
    intro d hd
    obtain ⟨w, hw⟩ := enc d hd
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩
  have hc : p.support.card ≤ (Fintype.card V + 1) ^ k := by
    calc
      _ ≤ (Finset.univ.image (spell (V := V) (k := k))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k → Option V)).card := Finset.card_image_le
      _ = _ := by simp
  have hterm (d : V →₀ ℕ) (hd : d ∈ p.support) :
      Computes (monomial d (p.coeff d)) (2 * k + 1) := by
    obtain ⟨w, hw⟩ := enc d hd
    rw [← hw]
    exact monomialGates _ w
  have hs := sumGates p.support (fun d => monomial d (p.coeff d)) (2 * k + 1) hterm
  rw [← p.as_sum] at hs
  exact weaken hs (Nat.add_le_add_left (Nat.mul_le_mul_right (2 * k + 2) hc) 1)

private def xWeight {V W : Type} : V ⊕ W → ℕ → ℕ
  | .inl _, n => n
  | .inr _, _ => 0

private def yWeight {V W : Type} : V ⊕ W → ℕ → ℕ
  | .inl _, _ => 0
  | .inr _, n => n

private theorem split_weight {V W : Type} (d : (V ⊕ W) →₀ ℕ) :
    (∑ v ∈ d.support, xWeight v (d v)) +
      (∑ v ∈ d.support, yWeight v (d v)) = d.sum (fun _ n => n) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases v <;> simp [xWeight, yWeight]

private theorem bits_le_yWeight {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) :
    r ≤ ∑ v ∈ d.support, yWeight v (d v) := by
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
    _ = ∑ _v ∈ t, 1 := by simp
    _ ≤ ∑ v ∈ t, yWeight v (d v) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact Nat.one_le_iff_ne_zero.mpr (hd i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

private theorem degree_prod {V I : Type} (t : Finset I)
    (f : I → MvPolynomial V (ZMod 2)) (w : I → ℕ)
    (h : ∀ i ∈ t, (f i).totalDegree ≤ w i) :
    (∏ i ∈ t, f i).totalDegree ≤ ∑ i ∈ t, w i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

private theorem degree_sum {V I : Type} (t : Finset I)
    (f : I → MvPolynomial V (ZMod 2)) (k : ℕ)
    (h : ∀ i ∈ t, (f i).totalDegree ≤ k) :
    (∑ i ∈ t, f i).totalDegree ≤ k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

private theorem degree_X_power {V : Type} (i : V) (n : ℕ) :
    ((X i : MvPolynomial V (ZMod 2)) ^ n).totalDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add ih (by simp))

private theorem degree_plug_true {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (c : ZMod 2) :
    (plugBits (fun _ => true) (monomial d c)).totalDegree ≤
      ∑ v ∈ d.support, xWeight v (d v) := by
  classical
  let h : V ⊕ Fin r → MvPolynomial V (ZMod 2) := Sum.elim X (fun _ => 1)
  unfold plugBits
  rw [aeval_monomial]
  change ((C c : MvPolynomial V (ZMod 2)) *
    (∏ v ∈ d.support, (h v) ^ (d v))).totalDegree ≤ _
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, Nat.zero_add]
  apply degree_prod
  intro v _
  cases v with
  | inl i => exact degree_X_power i _
  | inr i => simp [h, xWeight]

theorem sum_plugBits_degree_le_slack {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p).totalDegree ≤ p.totalDegree - r := by
  classical
  let B (q : MvPolynomial (V ⊕ Fin r) (ZMod 2)) : MvPolynomial V (ZMod 2) :=
    ∑ e : Fin r → Bool, plugBits e q
  have Bsum {I : Type} (t : Finset I) (q : I → MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
      B (∑ i ∈ t, q i) = ∑ i ∈ t, B (q i) := by
    simp only [B, map_sum]
    exact Finset.sum_comm
  change (B p).totalDegree ≤ p.totalDegree - r
  conv_lhs => rw [p.as_sum]
  rw [Bsum]
  apply degree_sum
  intro d hd
  dsimp only [B]
  rw [sum_plugBits_monomial]
  split_ifs with hall
  · have hx := degree_plug_true d (p.coeff d)
    have hy := bits_le_yWeight d hall
    have hxy := split_weight d
    have ht := le_totalDegree hd
    omega
  · simp

private theorem plug_computes {V : Type} {r s : ℕ} (e : Fin r → Bool)
    {p : MvPolynomial (V ⊕ Fin r) (ZMod 2)} (hp : Computes p s) :
    Computes (plugBits e p) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  refine ⟨fun i => plugBits e (l i), ?_, o, ho, congrArg (plugBits e) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, plugBits]⟩
    | inr i =>
      cases he : e i with
      | false => exact Or.inr (Or.inl ⟨0, by simp [hv, plugBits, he]⟩)
      | true => exact Or.inr (Or.inl ⟨1, by simp [hv, plugBits, he]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc, plugBits]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hm]⟩))

theorem small_cube_or_slack {V : Type} [Fintype V] {r m k : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2))
    (hv : Fintype.card V ≤ m) (hp : Computes p m)
    (h : 2 ^ r ≤ m ∨ p.totalDegree - r ≤ k) :
    Computes (∑ e : Fin r → Bool, plugBits e p)
      (1 + (m + 1) ^ (max k 2) * (2 * k + 2)) := by
  classical
  have hpos : 0 < m + 1 := by omega
  rcases h with he | hs
  · have hsum : Computes (∑ e : Fin r → Bool, plugBits e p) (1 + 2 ^ r * (m + 1)) := by
      simpa using sumGates Finset.univ (fun e : Fin r → Bool => plugBits e p) m
        (fun e _ => plug_computes e hp)
    apply weaken hsum
    apply Nat.add_le_add_left
    calc
      2 ^ r * (m + 1) ≤ (m + 1) ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul_right (m + 1) (show 2 ^ r ≤ m + 1 by omega)
      _ ≤ (m + 1) ^ (max k 2) := Nat.pow_le_pow_right hpos (le_max_right k 2)
      _ ≤ _ := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((m + 1) ^ (max k 2))
          (show 1 ≤ 2 * k + 2 by omega)
  · apply weaken (computes_of_degree_le _ ((sum_plugBits_degree_le_slack p).trans hs))
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) k).trans
      (Nat.pow_le_pow_right hpos (le_max_left k 2))

private theorem polynomial_cap (a k : ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, n ^ a + a ≤ n ^ d + d ∧
      1 + (n ^ a + a + 1) ^ (max k 2) * (2 * k + 2) ≤ n ^ d + d := by
  let u := max k 2
  let q := (a + 1) * u + (2 * k + 2)
  let c := 1 + (a + 2) ^ u * (2 * k + 2)
  let d := c + q + a + 1
  have had : a + 1 ≤ d := by dsimp only [d]; omega
  have hqd : q ≤ d := by dsimp only [d]; omega
  have hcd : c ≤ d := by dsimp only [d]; omega
  refine ⟨d, ?_⟩
  intro n
  by_cases hn : 2 ≤ n
  · have hpos : 0 < n := by omega
    refine ⟨Nat.add_le_add (Nat.pow_le_pow_right hpos (by omega)) (by omega), ?_⟩
    have grow (i : ℕ) : i + 1 ≤ n ^ i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ]
        calc
          i.succ + 1 ≤ (i + 1) * 2 := by omega
          _ ≤ n ^ i * n := Nat.mul_le_mul ih hn
    have hx : n ^ a + a + 1 ≤ n ^ (a + 1) := by
      rw [pow_succ]
      have h₁ := grow a
      have h₂ := Nat.mul_le_mul_left (n ^ a) hn
      omega
    have hy : 2 * k + 2 ≤ n ^ (2 * k + 2) := by
      have h₁ := grow (2 * k + 2)
      omega
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hx u) hy
    have he : (n ^ (a + 1)) ^ u * n ^ (2 * k + 2) = n ^ q := by
      rw [← pow_mul, ← pow_add]
    rw [he] at hh
    have hfinal := Nat.pow_le_pow_right hpos hqd
    exact (Nat.add_le_add_left (hh.trans hfinal) 1).trans (by omega)
  · have hn' : n ≤ 1 := by omega
    have ha : n ^ a ≤ 1 := by simpa only [one_pow] using Nat.pow_le_pow_left hn' a
    refine ⟨by omega, ?_⟩
    have hx : n ^ a + a + 1 ≤ a + 2 := by omega
    have hh : 1 + (n ^ a + a + 1) ^ u * (2 * k + 2) ≤ c :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx u)) 1
    exact hh.trans (by omega)

/-- The choice between enumerating the witnesses and expanding the low-degree
output may vary with the index; only the bounds `a` and `k` must be uniform. -/
theorem vp_of_small_cube_or_slack (f : Family (ZMod 2)) (r : ℕ → ℕ)
    (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) (ZMod 2)) (a k : ℕ)
    (hg : ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧
      (g n).totalDegree ≤ n ^ a + a ∧ Computes (g n) (n ^ a + a))
    (hcases : ∀ n, 2 ^ r n ≤ n ^ a + a ∨ (g n).totalDegree - r n ≤ k)
    (hout : ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, plugBits e (g n)) :
    f ∈ VP (ZMod 2) := by
  obtain ⟨d, hd⟩ := polynomial_cap a k
  refine ⟨d, fun n => ?_⟩
  obtain ⟨hv, hdeg, hgs⟩ := hg n
  obtain ⟨hmd, hgd⟩ := hd n
  rw [hout n]
  refine ⟨hv.trans hmd, ?_, weaken (small_cube_or_slack (g n) hv hgs (hcases n)) hgd⟩
  exact (sum_plugBits_degree_le_slack (g n)).trans
    ((Nat.sub_le _ _).trans (hdeg.trans hmd))

end DenseOutput



end Problem
