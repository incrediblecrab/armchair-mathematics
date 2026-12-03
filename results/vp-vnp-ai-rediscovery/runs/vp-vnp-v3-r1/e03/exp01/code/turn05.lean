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

abbrev ParamPoly (I : Type) := MvPolynomial I ℕ

noncomputable def assignParam {I F : Type} [CommSemiring F] (c : I → F) :
    ParamPoly I →+* F := eval₂Hom (Nat.castRingHom F) c

theorem assignParam_X {I F : Type} [CommSemiring F] (c : I → F) (i : I) :
    assignParam c (X i) = c i := by simp [assignParam]

theorem assignParam_C {I F : Type} [CommSemiring F] (c : I → F) (n : ℕ) :
    assignParam c (C n) = n := by simp [assignParam]

theorem nat_ringTerm (α : Type) (n : ℕ) :
    ∃ t : Language.ring.Term α, ∀ (F : Type) [Field F] (v : α → F),
      t.realize v = (n : F) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    intro F inst v
    first | rfl | simp
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 1, ?_⟩
    intro F inst v
    first
    | change t.realize v + 1 = ((n + 1 : ℕ) : F)
      rw [ht, Nat.cast_succ]
    | simp [ht]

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
    first
    | change t.realize v + u.realize v = _
      rw [ht, hu]
    | simp [ht, hu]
  | mul_X p i hp =>
    obtain ⟨t, ht⟩ := hp
    refine ⟨t * Language.var (h i), ?_⟩
    intro F inst v
    rw [map_mul, assignParam_X]
    first
    | change t.realize v * v (h i) = _
      rw [ht]
      rfl
    | change t.realize v * v (h i) = _
      rw [ht]
    | simp [ht]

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
  rw [degreeGuard, Language.Formula.realize_iInf]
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
  rw [equalGuard, Language.Formula.realize_iInf]
  change (∀ d : ↥(p.support ∪ q.support),
    (paramTerm h (p.coeff d.val)).realize v = (paramTerm j (q.coeff d.val)).realize v) ↔ _
  simp only [realize_paramTerm]
  constructor
  · intro hz
    ext d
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

#check Language.Formula.realize_imp
#check Language.Sentence.realize_iff
#check Language.Formula.iInf
#check Language.Formula.iSup
#check Language.Sentence
#synth Language.ring.Structure ℚ



end Problem
