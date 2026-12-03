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

namespace PathBudget

abbrev Gate (V : Type) (k : ℕ) :=
  V ⊕ (Unit ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k)))

abbrev Wiring (V : Type) (s : ℕ) := (i : Fin s) → Gate V i.val

def step {V A : Type} [Add A] [Mul A] {k : ℕ}
    (x : V → A) (c : A) (prev : Fin k → A) : Gate V k → A
  | .inl v => x v
  | .inr (.inl _) => c
  | .inr (.inr (.inl (a, b))) => prev a + prev b
  | .inr (.inr (.inr (a, b))) => prev a * prev b

def earlier {s : ℕ} (i : Fin s) (j : Fin i.val) : Fin s :=
  ⟨j.val, j.isLt.trans i.isLt⟩

noncomputable def template {V : Type} {s : ℕ} (w : Wiring V s) (i : Fin s) :
    MvPolynomial V (MvPolynomial (Fin s) ℤ) :=
  step X (C (X i)) (fun j => template w (earlier i j)) (w i)
termination_by i.val
decreasing_by exact j.isLt

noncomputable def parameters {K : Type} [Field K] {s : ℕ} (c : Fin s → K) :
    MvPolynomial (Fin s) ℤ →+* K := eval₂Hom (Int.castRingHom K) c

theorem specialize_step {V K : Type} [Field K] {s : ℕ} (w : Wiring V s)
    (c : Fin s → K) (i : Fin s) :
    map (parameters c) (template w i) =
      step X (C (c i)) (fun j => map (parameters c) (template w (earlier i j))) (w i) := by
  rw [template]
  rcases w i with v | u | ab | ab <;> simp [step, parameters]

theorem computes_iff_wiring {V K : Type} [Field K] (p : MvPolynomial V K) (s : ℕ) :
    Computes p s ↔ ∃ (w : Wiring V s) (o : Fin s) (c : Fin s → K),
      map (parameters c) (template w o) = p := by
  classical
  constructor
  · rintro ⟨l, hl, k, hk, hout⟩
    have hex (i : Fin s) : ∃ (t : Gate V i.val) (b : K),
        step X (C b) (fun j => l j.val) t = l i.val := by
      rcases hl i.val i.isLt with ⟨v, h⟩ | ⟨b, h⟩ |
        ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
      · exact ⟨.inl v, 0, h.symm⟩
      · exact ⟨.inr (.inl ()), b, h.symm⟩
      · exact ⟨.inr (.inr (.inl (⟨a, ha⟩, ⟨b, hb⟩))), 0, h.symm⟩
      · exact ⟨.inr (.inr (.inr (⟨a, ha⟩, ⟨b, hb⟩))), 0, h.symm⟩
    choose w c hc using hex
    have agree (t : ℕ) (ht : t < s) : map (parameters c) (template w ⟨t, ht⟩) = l t := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        rw [specialize_step, ← hc ⟨t, ht⟩]
        apply congrArg (fun prev => step X (C (c ⟨t, ht⟩)) prev (w ⟨t, ht⟩))
        exact funext fun j => ih j.val j.isLt (j.isLt.trans ht)
    exact ⟨w, ⟨k, hk⟩, c, (agree k hk).trans hout⟩
  · rintro ⟨w, o, c, ho⟩
    let l (k : ℕ) := if h : k < s then map (parameters c) (template w ⟨k, h⟩) else 0
    refine ⟨l, ?_, o.val, o.isLt, ?_⟩
    · intro k hk
      let i : Fin s := ⟨k, hk⟩
      have hprev (j : Fin i.val) :
          map (parameters c) (template w (earlier i j)) = l j.val := by
        simp [l, j.isLt.trans i.isLt, earlier]
      have hcur : l k = step X (C (c i)) (fun j => l j.val) (w i) :=
        (specialize_step w c i).trans (congrArg (fun prev => step X (C (c i)) prev (w i))
          (funext hprev)) |> fun h => by simpa [l, hk, i] using h
      generalize ht : w i = t at hcur
      rcases t with v | u | ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inl ⟨v, hcur⟩
      · exact Or.inr (Or.inl ⟨c i, hcur⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a.val, a.isLt, b.val, b.isLt, hcur⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a.val, a.isLt, b.val, b.isLt, hcur⟩))
    · simpa [l, o.isLt] using ho

noncomputable def equations {V : Type} {s : ℕ} (p : MvPolynomial V ℤ)
    (w : Wiring V s) (o : Fin s) : Set (MvPolynomial (Fin s) ℤ) :=
  Set.range fun d => (template w o).coeff d - C (p.coeff d)

def Point {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ)) (K : Type) [Field K] : Prop :=
  ∃ c : Fin s → K, ∀ q ∈ S, parameters c q = 0

theorem computes_iff_point {V K : Type} [Field K] (p : MvPolynomial V ℤ) (s : ℕ) :
    Computes (map (Int.castRingHom K) p) s ↔
      ∃ (w : Wiring V s) (o : Fin s), Point (equations p w o) K := by
  rw [computes_iff_wiring]
  apply exists_congr
  intro w
  apply exists_congr
  intro o
  apply exists_congr
  intro c
  have hc (z : ℤ) : parameters c (C z) = (Int.castRingHom K) z := eval₂_C ..
  constructor
  · intro h q hq
    obtain ⟨d, rfl⟩ := hq
    rw [map_sub, sub_eq_zero, hc]
    simpa only [coeff_map] using congrArg (fun f : MvPolynomial V K => f.coeff d) h
  · intro h
    ext d
    have hd := h _ (Set.mem_range_self d)
    change parameters c ((template w o).coeff d - C (p.coeff d)) = 0 at hd
    rwa [map_sub, sub_eq_zero, hc, ← coeff_map, ← coeff_map] at hd

theorem certificate_obstruction {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ))
    {D : ℤ} (hD : C D ∈ Ideal.span S) (K : Type) [Field K] (hn : (D : K) ≠ 0) :
    ¬ Point S K := by
  rintro ⟨c, hc⟩
  have hle : Ideal.span S ≤ RingHom.ker (parameters c) := Ideal.span_le.mpr hc
  have h : parameters c (C D) = 0 := hle hD
  exact hn (by simpa [parameters] using h)

theorem rational_unit {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ))
    (h : ¬ Point S (AlgebraicClosure ℚ)) :
    1 ∈ (Ideal.span S).map (map (Int.castRingHom ℚ)) := by
  classical
  let I := (Ideal.span S).map (map (Int.castRingHom ℚ))
  have hempty : zeroLocus (AlgebraicClosure ℚ) I = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply h
    refine ⟨x, fun q hq => ?_⟩
    have hz := mem_zeroLocus_iff.mp hx _ (Ideal.mem_map_of_mem _
      (Ideal.subset_span hq))
    have conv (f : MvPolynomial (Fin s) ℤ) :
        aeval x (map (Int.castRingHom ℚ) f) = parameters x f := by
      induction f using MvPolynomial.induction_on <;> simp_all [parameters]
    exact (conv q).symm.trans hz
  have hr : 1 ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ), hempty]
    simp [vanishingIdeal]
  obtain ⟨n, hn⟩ := hr
  simpa [I] using hn

end PathBudget

#check IsLocalization.mem_map_algebraMap_iff
#check IsLocalization.mem_map_algebraMap_iff_exists
#check IsLocalization.mem_comap_map
#check IsLocalization.eq_iff_exists
#check IsLocalization.exists_integer_multiples
#check IsLocalization.Away.lift
#check IsLocalization.Away.lift_eq
#check IsLocalization.injective
#check IsLocalization.Away.map
#check Ideal.Quotient.algebraQuotientOfLEComap
#check Algebra.IsIntegral.quotient
#check Ideal.Quotient.algebraMap_quotient
#check Ideal.IsPrime.isMaximal_of_isIntegral_of_isMaximal_comap
#check Ideal.IsMaximal.of_isIntegral_of_isMaximal_comap
#check ZMod.castHom
#check ZMod.charP_iff_prime_eq_zero
#check Int.cast_zmod_eq_zero_iff_dvd
#check IsAlgClosed.exists_ringHom_of_isIntegral
#check IsIntegralClosure.isLocalization
#check IsLocalization.Away.surj



end Problem
