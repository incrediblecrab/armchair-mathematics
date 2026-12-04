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

def probePrimitive (T : Type) : Submonoid (MvPolynomial T ℤ) where
  carrier := {p | ∀ (K : Type) [Field K], MvPolynomial.map (Int.castRingHom K) p ≠ 0}
  one_mem' := by intro K _; simp
  mul_mem' := by
    intro f g hf hg K inst
    rw [map_mul]
    exact mul_ne_zero (hf K) (hg K)

theorem probe_certificate_iff {B A : Type} [CommRing B] [CommRing A]
    (j : B →+* A) (S : Submonoid B) (I : Ideal A) :
    (∃ b ∈ S, j b ∈ I) ↔
      ¬ ∃ (K : Type) (_ : Field K) (φ : A →+* K),
          I ≤ RingHom.ker φ ∧ ∀ b ∈ S, φ (j b) ≠ 0 := by
  classical
  constructor
  · rintro ⟨b, hb, hi⟩ ⟨K, inst, φ, hI, hφ⟩
    exact hφ b hb (hI hi)
  · intro hn
    by_contra h
    let U : Submonoid A := S.map j.toMonoidHom
    have hIU : Disjoint (I : Set A) (U : Set A) := by
      apply Set.disjoint_left.mpr
      intro x hx hU
      obtain ⟨b, hb, rfl⟩ := hU
      exact h ⟨b, hb, hx⟩
    obtain ⟨q, hq, hIq, hqU⟩ := Ideal.exists_le_prime_disjoint I U hIU
    letI : q.IsPrime := hq
    let K := FractionRing (A ⧸ q)
    let ι := algebraMap (A ⧸ q) K
    let φ := ι.comp (Ideal.Quotient.mk q)
    apply hn
    refine ⟨K, inferInstance, φ, ?_, ?_⟩
    · intro x hx
      change ι (Ideal.Quotient.mk q x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIq hx), map_zero]
    · intro b hb he
      have hz : Ideal.Quotient.mk q (j b) = 0 := by
        apply IsFractionRing.injective (A ⧸ q) K
        simpa [φ, ι] using he
      exact Set.disjoint_left.mp hqU (Ideal.Quotient.eq_zero_iff_mem.mp hz)
        (show j b ∈ U from ⟨b, hb, rfl⟩)

noncomputable def probeRootsIdeal (h k : ℕ) :
    Ideal (MvPolynomial (Fin h ⊕ Fin k) ℤ) :=
  Ideal.span (Set.range fun j : Fin k =>
    ∏ i : Fin h, ((X (Sum.inr j) : MvPolynomial (Fin h ⊕ Fin k) ℤ) - X (Sum.inl i)))

theorem probe_roots_threshold (h k : ℕ) :
    (∃ b ∈ probePrimitive (Fin k),
      rename (Sum.inr : Fin k → Fin h ⊕ Fin k) b ∈ probeRootsIdeal h k) ↔ h < k := by
  classical
  constructor
  · rintro ⟨b, hb, hm⟩
    by_contra hn
    have hkh : k ≤ h := Nat.le_of_not_gt hn
    let c : Fin h → MvPolynomial (Fin k) ℤ :=
      fun i => if hi : i.val < k then X ⟨i.val, hi⟩ else 0
    let α : MvPolynomial (Fin h ⊕ Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
      aeval (Sum.elim c X)
    have hk : probeRootsIdeal h k ≤ RingHom.ker α.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change α (∏ i : Fin h, (X (Sum.inr j) - X (Sum.inl i))) = 0
      rw [map_prod]
      let i : Fin h := ⟨j.val, lt_of_lt_of_le j.isLt hkh⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [α, c, i, j.isLt]
    have hfix (p : MvPolynomial (Fin k) ℤ) :
        α (rename (Sum.inr : Fin k → Fin h ⊕ Fin k) p) = p := by
      induction p using MvPolynomial.induction_on <;> simp_all [α]
    have hz : α (rename (Sum.inr : Fin k → Fin h ⊕ Fin k) b) = 0 := hk hm
    rw [hfix] at hz
    exact hb ℚ (by rw [hz, map_zero])
  · intro hlt
    let jhom := (rename (R := ℤ) (Sum.inr : Fin k → Fin h ⊕ Fin k)).toRingHom
    apply (probe_certificate_iff jhom (probePrimitive (Fin k)) (probeRootsIdeal h k)).mpr
    rintro ⟨K, inst, φ, hI, hgen⟩
    let c : Fin h → K := fun i => φ (X (Sum.inl i))
    let t : Fin k → K := fun j => φ (X (Sum.inr j))
    have hr (j : Fin k) : ∃ i, t j = c i := by
      have hm : (∏ i : Fin h, ((X (Sum.inr j) : MvPolynomial (Fin h ⊕ Fin k) ℤ) -
          X (Sum.inl i))) ∈ probeRootsIdeal h k :=
        Ideal.subset_span (Set.mem_range_self j)
      have hz : φ (∏ i : Fin h, (X (Sum.inr j) - X (Sum.inl i))) = 0 := hI hm
      simpa [map_prod, Finset.prod_eq_zero_iff, sub_eq_zero, t, c] using hz
    have ht : Function.Injective t := by
      intro i j he
      by_contra hij
      have hp : (X i - X j : MvPolynomial (Fin k) ℤ) ∈ probePrimitive (Fin k) := by
        intro L instL hz
        have hh := congrArg (MvPolynomial.eval (fun a : Fin k => if a = i then (1 : L) else 0)) hz
        simpa [Ne.symm hij] using hh
      apply hgen _ hp
      change φ (rename (Sum.inr : Fin k → Fin h ⊕ Fin k) (X i - X j)) = 0
      simpa only [map_sub, MvPolynomial.rename_X, sub_eq_zero] using he
    choose f hf using hr
    have hf' : Function.Injective f := by
      intro i j he
      exact ht ((hf i).trans ((congrArg c he).trans (hf j).symm))
    exact (Nat.not_le_of_lt hlt) (by simpa using Fintype.card_le_of_injective f hf')

theorem probe_rank_budget {R K T : Type} [CommRing R] [Field K] [Algebra R K]
    [Nontrivial R] [Fintype T] {t : T → K} (ht : AlgebraicIndependent R t)
    (s : Finset K) [Algebra.IsAlgebraic (↥(Algebra.adjoin R (s : Set K))) K] :
    Fintype.card T ≤ s.card := by
  classical
  have hh := ht.cardinalMk_le_trdeg.trans
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk R (s : Set K))
  simpa [Cardinal.mk_fintype] using hh



end Problem
