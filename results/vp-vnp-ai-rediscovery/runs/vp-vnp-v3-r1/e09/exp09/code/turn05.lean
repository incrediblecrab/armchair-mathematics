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

open Set Topology

theorem strata_square_layout_iff {k : Type} [Field k] [CharP k 2] (u t : k) :
    (Polynomial.C u * Polynomial.X + 1)^2 = Polynomial.C t * Polynomial.X^2 + 1
      ↔ u^2 = t := by
  have h2 : (2 : Polynomial k) = 0 := by
    simp [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  have he : (Polynomial.C u * Polynomial.X + 1)^2 =
      Polynomial.C (u^2) * Polynomial.X^2 + 1 := by
    simp [add_sq, h2, mul_pow]
  rw [he]
  constructor
  · intro h
    have hc := congrArg (fun p : Polynomial k => p.coeff 2) (add_right_cancel h)
    simp only [Polynomial.coeff_C_mul_X_pow] at hc
    simpa using hc
  · rintro rfl
    rfl

theorem strata_square_layout_generic_rational (k : Type) [Field k] [CharP k 2] :
    ¬ ∃ u : RatFunc k, (Polynomial.C u * Polynomial.X + 1)^2 =
      Polynomial.C RatFunc.X * Polynomial.X^2 + 1 := by
  rintro ⟨u, h⟩
  have he := (strata_square_layout_iff _ _).mp h
  have hu : u ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using he.symm)
  rw [pow_two] at he
  have hd := congrArg RatFunc.intDegree he
  rw [RatFunc.intDegree_mul hu hu, RatFunc.intDegree_X] at hd
  omega

theorem strata_square_layout_geometric {k : Type} [Field k] [CharP k 2]
    [IsAlgClosed k] (t : k) :
    ∃ u : k, (Polynomial.C u * Polynomial.X + 1)^2 =
      Polynomial.C t * Polynomial.X^2 + 1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by decide)
  exact ⟨u, (strata_square_layout_iff _ _).mpr hu⟩

section
variable {X : Type} [TopologicalSpace X] {x : X} {Z s t : Set X}

def strataRel (x : X) (Z s : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ Z, y ∈ U → (y ∈ s ↔ x ∈ s)

theorem strataRelOpen (hx : IsGenericPoint x Z) (hs : IsOpen s) :
    strataRel x Z s := by
  by_cases h : x ∈ s
  · exact ⟨s, hs, h, fun _ _ hy => iff_of_true hy h⟩
  · refine ⟨univ, isOpen_univ, mem_univ _, fun y hy _ => iff_of_false ?_ h⟩
    exact fun hys => h ((hx.mem_open_set_iff hs).mpr ⟨y, hy, hys⟩)

theorem strataRelCompl (hs : strataRel x Z s) : strataRel x Z sᶜ := by
  obtain ⟨U, hU, hx, h⟩ := hs
  exact ⟨U, hU, hx, fun y hy hyU => not_congr (h y hy hyU)⟩

theorem strataRelUnion (hs : strataRel x Z s) (ht : strataRel x Z t) :
    strataRel x Z (s ∪ t) := by
  obtain ⟨U, hU, hx, hu⟩ := hs
  obtain ⟨V, hV, hx', hv⟩ := ht
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hx'⟩,
    fun y hy h => or_congr (hu y hy h.1) (hv y hy h.2)⟩

theorem strataRelInter (hs : strataRel x Z s) (ht : strataRel x Z t) :
    strataRel x Z (s ∩ t) := by
  obtain ⟨U, hU, hx, hu⟩ := hs
  obtain ⟨V, hV, hx', hv⟩ := ht
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hx'⟩,
    fun y hy h => and_congr (hu y hy h.1) (hv y hy h.2)⟩

theorem strataRelConstructible (hx : IsGenericPoint x Z) (hs : IsConstructible s) :
    strataRel x Z s := by
  let B : BooleanSubalgebra (Set X) :=
    { carrier := {t | strataRel x Z t}
      sup_mem' := fun ha hb => strataRelUnion ha hb
      inf_mem' := fun ha hb => strataRelInter ha hb
      compl_mem' := fun ha => strataRelCompl ha
      bot_mem' := strataRelOpen hx isOpen_empty }
  have hB : BooleanSubalgebra.closure {U : Set X | IsOpen U ∧ IsRetrocompact U} ≤ B :=
    BooleanSubalgebra.closure_le.mpr fun _ hU => strataRelOpen hx hU.1
  exact hB hs

theorem strataCommonOpen {ι : Type} (L : ι → Set X) (hx : IsGenericPoint x Z)
    (hL : ∀ i, IsConstructible (L i)) (T : Finset ι) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ i ∈ T, ∀ y ∈ Z, y ∈ U → (y ∈ L i ↔ x ∈ L i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨univ, isOpen_univ, mem_univ _, by simp⟩
  | @insert i T _ ih =>
    obtain ⟨U, hU, hxU, hu⟩ := ih
    obtain ⟨V, hV, hxV, hv⟩ := strataRelConstructible hx (hL i)
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
    intro j hj y hy hUV
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hv y hy hUV.2
    · exact hu j hj y hy hUV.1
end

theorem strata_basic_layouts {A ι : Type} [CommRing A] [Fintype ι]
    {B : ι → Type} [∀ i, CommRing (B i)] (φ : ∀ i, A →+* B i)
    (hφ : ∀ i, (φ i).FinitePresentation) (x : PrimeSpectrum A) :
    ∃ d : A, x ∈ PrimeSpectrum.basicOpen d ∧
      ∀ i y, y ∈ closure ({x} : Set (PrimeSpectrum A)) → y ∈ PrimeSpectrum.basicOpen d →
        (y ∈ range (PrimeSpectrum.comap (φ i)) ↔ x ∈ range (PrimeSpectrum.comap (φ i))) := by
  have hx : IsGenericPoint x (closure {x}) := rfl
  obtain ⟨U, hU, hxU, h⟩ := strataCommonOpen _ hx
    (fun i => PrimeSpectrum.isConstructible_range_comap (hφ i)) Finset.univ
  obtain ⟨_, ⟨d, rfl⟩, hxd, hdU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxU hU
  exact ⟨d, hxd, fun i y hy hyd => h i (Finset.mem_univ _) y hy (hdU hyd)⟩

theorem strata_generic_obstruction {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    (φ : A →+* B)
    (h : (⟨⊥, inferInstance⟩ : PrimeSpectrum A) ∉ range (PrimeSpectrum.comap φ)) :
    ∃ d : A, d ≠ 0 ∧ φ d = 0 := by
  classical
  by_contra hn
  let S : Submonoid B :=
    { carrier := {b | ∃ a : A, a ≠ 0 ∧ φ a = b}
      one_mem' := ⟨1, one_ne_zero, map_one φ⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a*b, mul_ne_zero ha hb, map_mul φ _ _⟩ }
  have hd : Disjoint (↑(⊥ : Ideal B) : Set B) (↑S : Set B) := by
    apply Set.disjoint_left.mpr
    intro z hz hS
    obtain ⟨a, ha, he⟩ := hS
    exact hn ⟨a, ha, he.trans (Ideal.mem_bot.mp hz)⟩
  obtain ⟨q, hq, _, hdis⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal B) S hd
  apply h
  refine ⟨⟨q, hq⟩, ?_⟩
  apply PrimeSpectrum.ext
  apply le_antisymm _ bot_le
  intro a ha
  by_contra h0
  exact Set.disjoint_left.mp hdis (show φ a ∈ q from ha)
    (show φ a ∈ S from ⟨a, fun he => h0 (Ideal.mem_bot.mpr he), rfl⟩)

#check PrimeSpectrum.ext
#check MvPolynomial.zeroLocus
#check MvPolynomial.vanishingIdeal_zeroLocus_eq_radical
#check Ideal.Quotient.eq_zero_iff_mem
#find Module.Finite _ (_ ⧸ _)
#find Algebra.IsAlgebraic _ (_ ⧸ _)
#find Algebra.IsIntegral _ (_ ⧸ _)
#find _ → (PrimeSpectrum.comap _).Surjective
#find ∃ q : PrimeSpectrum _, PrimeSpectrum.comap _ q = _



end Problem
