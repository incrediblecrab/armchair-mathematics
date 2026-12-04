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

namespace FiberIsolation

abbrev K := ZMod 2
abbrev Bits (k : ℕ) := Fin k → Bool

noncomputable def parity {r k : ℕ} (h : Bits r → Bits k) (b : Bits k) : K := by
  classical
  exact ∑ e : Bits r, if b = h e then 1 else 0

noncomputable def oddImage {r k : ℕ} (h : Bits r → Bits k) : Finset (Bits k) := by
  classical
  exact Finset.univ.filter fun b => parity h b = 1

theorem dichotomy (z : K) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem compress {r k : ℕ} {A : Type} [AddCommMonoid A] [Module K A]
    (h : Bits r → Bits k) (v : Bits k → A) :
    ∑ e : Bits r, v (h e) = ∑ b ∈ oddImage h, v b := by
  classical
  calc
    _ = ∑ e : Bits r, ∑ b : Bits k, (if b = h e then (1 : K) else 0) • v b := by
      simp [ite_smul]
    _ = ∑ b : Bits k, parity h b • v b := by
      rw [Finset.sum_comm]
      simp only [parity, Finset.sum_smul]
    _ = _ := by
      rw [oddImage, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      rcases dichotomy (parity h b) with hz | hz <;> simp [hz]

def slice {k : ℕ} (T : Finset (Bits k)) (i : Fin k) (w : Bool) : Finset (Bits k) :=
  T.filter fun b => b i = w

theorem split_card {k : ℕ} (T : Finset (Bits k)) (i : Fin k) (w : Bool) :
    (slice T i w).card + (slice T i (!w)).card = T.card := by
  classical
  have hd : Disjoint (slice T i w) (slice T i (!w)) := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    have h := (Finset.mem_filter.mp hb).2
    have h' := (Finset.mem_filter.mp hb').2
    cases w <;> simp_all
  have hu : slice T i w ∪ slice T i (!w) = T := by
    ext b
    cases w <;> cases h : b i <;> simp [slice, h]
  rw [← Finset.card_union_of_disjoint hd, hu]

theorem isolate {k : ℕ} (T : Finset (Bits k)) (hT : T.Nonempty) :
    ∃ (a : Bits k) (S : Finset (Fin k)),
      a ∈ T ∧ 2 ^ S.card ≤ T.card ∧
        ∀ b ∈ T, (∀ j ∈ S, b j = a j) → b = a := by
  classical
  generalize hn : T.card = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    obtain ⟨a, ha⟩ := hT
    by_cases hsing : ∀ b ∈ T, b = a
    · refine ⟨a, ∅, ha, ?_, fun b hb _ => hsing b hb⟩
      have hp := Finset.card_pos.mpr (show T.Nonempty from ⟨a, ha⟩)
      simp only [Finset.card_empty, pow_zero]
      omega
    · push Not at hsing
      obtain ⟨b, hb, hba⟩ := hsing
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
        by_contra! hh
        exact hba (funext hh)
      have hbi : b i = !(a i) := by
        cases h₁ : a i <;> cases h₂ : b i <;> simp_all
      have hU : (slice T i (a i)).Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hV : (slice T i (!(a i))).Nonempty :=
        ⟨b, Finset.mem_filter.mpr ⟨hb, hbi⟩⟩
      have hsum := split_card T i (a i)
      obtain ⟨w, hw, hhalf⟩ : ∃ w : Bool,
          (slice T i w).Nonempty ∧ 2 * (slice T i w).card ≤ T.card := by
        by_cases hc : (slice T i (a i)).card ≤ (slice T i (!(a i))).card
        · exact ⟨a i, hU, by omega⟩
        · exact ⟨!(a i), hV, by omega⟩
      have hpos := Finset.card_pos.mpr hw
      have hlt : (slice T i w).card < n := by omega
      obtain ⟨c, S, hc, hp, hiso⟩ := ih (slice T i w).card hlt (slice T i w) hw rfl
      obtain ⟨hcT, hcw⟩ := Finset.mem_filter.mp hc
      refine ⟨c, insert i S, hcT, ?_, ?_⟩
      · have hstep : 2 ^ (insert i S).card ≤ 2 * 2 ^ S.card := by
          by_cases hmem : i ∈ S
          · rw [Finset.insert_eq_of_mem hmem]
            omega
          · simp [Finset.card_insert_of_notMem hmem, pow_succ, Nat.mul_comm]
        omega
      · intro z hz hagree
        apply hiso z
        · exact Finset.mem_filter.mpr
            ⟨hz, (hagree i (Finset.mem_insert_self i S)).trans hcw⟩
        · exact fun j hj => hagree j (Finset.mem_insert_of_mem hj)

noncomputable def cylinder {k : ℕ} (S : Finset (Fin k)) (a b : Bits k) : K := by
  classical
  exact if ∀ i ∈ S, b i = a i then 1 else 0

theorem odd_cylinder {r k : ℕ} (h : Bits r → Bits k) (hn : (oddImage h).Nonempty) :
    ∃ (a : Bits k) (S : Finset (Fin k)), a ∈ oddImage h ∧
      2 ^ S.card ≤ (oddImage h).card ∧ (∑ e : Bits r, cylinder S a (h e)) = 1 := by
  classical
  obtain ⟨a, S, ha, hsize, hiso⟩ := isolate _ hn
  refine ⟨a, S, ha, hsize, ?_⟩
  rw [compress]
  calc
    _ = cylinder S a a := Finset.sum_eq_single a (by
      intro b hb hba
      exact if_neg (fun hagree => hba (hiso b hb hagree))) (by simp [ha])
    _ = 1 := by simp [cylinder]

theorem odd_weight_lower {r k t : ℕ} (h : Bits r → Bits k) (hn : (oddImage h).Nonempty)
    (he : ∀ (a : Bits k) (S : Finset (Fin k)), S.card < t →
      (∑ e : Bits r, cylinder S a (h e)) = 0) :
    2 ^ t ≤ (oddImage h).card := by
  obtain ⟨a, S, _, hs, hone⟩ := odd_cylinder h hn
  have hcard : t ≤ S.card := by
    by_contra! hlt
    exact zero_ne_one ((he a S hlt).symm.trans hone)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hcard).trans hs

end FiberIsolation



end Problem
