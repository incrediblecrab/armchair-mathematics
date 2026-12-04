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

def fiberParity {V I : Type} (A : Type) [CommRing A] [DecidableEq I]
    (s : Finset V) (c : V → I) (i : I) : A :=
  ∑ v ∈ s, if c v = i then 1 else 0

noncomputable def fiberEvenWeight {V I : Type} (A : Type) [CommRing A]
    [DecidableEq I] (s : Finset V) (c : V → I) : A := by
  classical
  exact if ∀ i, fiberParity A s c i = 0 then 1 else 0

theorem fiberParity_remove_pair {V I A : Type} [CommRing A] [CharP A 2]
    [DecidableEq V] [DecidableEq I] (s : Finset V) (c : V → I)
    {u v : V} (hu : u ∉ s) (hv : v ∈ s) (hcol : c v = c u) (i : I) :
    fiberParity A (insert u s) c i = fiberParity A (s.erase v) c i := by
  let d (w : V) : A := if c w = i then 1 else 0
  have he : (∑ w ∈ s.erase v, d w) + d v = ∑ w ∈ s, d w :=
    Finset.sum_erase_add s d hv
  have hd : d v = d u := by simp only [d, hcol]
  change (∑ w ∈ insert u s, d w) = ∑ w ∈ s.erase v, d w
  rw [Finset.sum_insert hu, ← he, hd, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

theorem fiberEven_laplace {V I A : Type} [CommRing A] [CharP A 2]
    [DecidableEq V] [DecidableEq I] (s : Finset V) (c : V → I)
    {u : V} (hu : u ∉ s) :
    fiberEvenWeight A (insert u s) c =
      ∑ v ∈ s, if c v = c u then fiberEvenWeight A (s.erase v) c else 0 := by
  classical
  have he {v : V} (hv : v ∈ s) (hc : c v = c u) :
      fiberEvenWeight A (s.erase v) c = fiberEvenWeight A (insert u s) c := by
    unfold fiberEvenWeight
    simp only [fiberParity_remove_pair s c hu hv hc]
  symm
  calc
    _ = ∑ v ∈ s, if c v = c u then fiberEvenWeight A (insert u s) c else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hc : c v = c u
      · simp only [hc, if_true, he hv hc]
      · simp only [hc, if_false]
    _ = _ := by
      by_cases hall : ∀ i, fiberParity A (insert u s) c i = 0
      · have hk := hall (c u)
        have hadd : 1 + fiberParity A s c (c u) = 0 := by
          simpa only [fiberParity, Finset.sum_insert hu, if_true] using hk
        have hcnt : fiberParity A s c (c u) = 1 := by
          calc
            _ = (1 + 1) + fiberParity A s c (c u) := by
              rw [CharTwo.add_self_eq_zero, zero_add]
            _ = 1 := by rw [add_assoc, hadd, add_zero]
        have hone : fiberEvenWeight A (insert u s) c = 1 := if_pos hall
        rw [hone]
        exact hcnt
      · have hz : fiberEvenWeight A (insert u s) c = 0 := if_neg hall
        simp [hz]

noncomputable def fiberMatch {V A : Type} [DecidableEq V] [CommRing A]
    (w : V → V → A) : ℕ → Finset V → A
  | 0, s => if s = ∅ then 1 else 0
  | t+1, s => if hs : s.Nonempty then
      let u := hs.choose
      ∑ v ∈ s.erase u, w u v * fiberMatch w t ((s.erase u).erase v)
    else 1

theorem fiberMatch_fixed_colors {V I A : Type} [DecidableEq V] [DecidableEq I]
    [CommRing A] [CharP A 2] (c : V → I) (t : ℕ) (s : Finset V) (hsz : s.card ≤ t) :
    fiberMatch (fun u v => if c u = c v then (1 : A) else 0) t s =
      fiberEvenWeight A s c := by
  induction t generalizing s with
  | zero =>
    have h : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h, fiberMatch, fiberEvenWeight, fiberParity]
  | succ t ih =>
    classical
    by_cases hs : s.Nonempty
    · let u : V := hs.choose
      have hu : u ∈ s := hs.choose_spec
      let d := s.erase u
      have hd : d.card ≤ t := by
        have hp := Finset.card_pos.mpr hs
        dsimp [d]
        rw [Finset.card_erase_of_mem hu]
        omega
      have hrec (v : V) := ih (d.erase v)
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans hd)
      rw [fiberMatch, dif_pos hs]
      change (∑ v ∈ d, (if c u = c v then (1 : A) else 0) *
        fiberMatch _ t (d.erase v)) = _
      calc
        _ = ∑ v ∈ d, if c v = c u then fiberEvenWeight A (d.erase v) c else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [hrec]
          by_cases h : c v = c u
          · simp [h]
          · simp [h, Ne.symm h]
        _ = fiberEvenWeight A (insert u d) c :=
          (fiberEven_laplace d c (Finset.notMem_erase u s)).symm
        _ = _ := by rw [show insert u d = s from Finset.insert_erase hu]
    · have h : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [h, fiberMatch, fiberEvenWeight, fiberParity]

#check Fintype.sum_sum_type
#check Finset.prod_add
#check Finset.sum_ite_eq'



end Problem
