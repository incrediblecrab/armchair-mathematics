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

private theorem descent_computes_map {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  refine ⟨fun i => MvPolynomial.map φ (l i), ?_, k, hk,
    congrArg (MvPolynomial.map φ) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl ⟨v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [ha]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hm]⟩))

private theorem descent_finite_model {F E V : Type} [Field F] [Field E] [Algebra F E]
    {f : MvPolynomial V F} {s : ℕ} (h : Computes (MvPolynomial.map (algebraMap F E) f) s) :
    ∃ t : Finset E,
      Computes (MvPolynomial.map (algebraMap F (Algebra.adjoin F (↑t : Set E))) f) s := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let c (i : ℕ) : E := if h : ∃ a : E, l i = C a then h.choose else 0
  let t := (Finset.range s).image c
  let A := Algebra.adjoin F (↑t : Set E)
  let φ : A →+* E := A.val.toRingHom
  have hc (i : ℕ) (hi : i < s) (ha : ∃ a : E, l i = C a) :
      ∃ b : A, MvPolynomial.map φ (C b : MvPolynomial V A) = l i := by
    have hm : c i ∈ A := by
      apply Algebra.subset_adjoin
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    refine ⟨⟨c i, hm⟩, ?_⟩
    rw [MvPolynomial.map_C]
    change C (c i) = l i
    simpa only [c, dite_eq_left ha] using ha.choose_spec.symm
  have hr (i : ℕ) : i < s → ∃ q : MvPolynomial V A, MvPolynomial.map φ q = l i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      rcases hl i hi with ⟨v, hv⟩ | ha | ⟨u, hu, v, hv, hadd⟩ | ⟨u, hu, v, hv, hmul⟩
      · exact ⟨X v, by simpa only [MvPolynomial.map_X] using hv.symm⟩
      · obtain ⟨b, hb⟩ := hc i hi ha
        exact ⟨C b, hb⟩
      · obtain ⟨p, hp⟩ := ih u hu (hu.trans hi)
        obtain ⟨q, hq⟩ := ih v hv (hv.trans hi)
        exact ⟨p + q, by rw [map_add, hp, hq, hadd]⟩
      · obtain ⟨p, hp⟩ := ih u hu (hu.trans hi)
        obtain ⟨q, hq⟩ := ih v hv (hv.trans hi)
        exact ⟨p * q, by rw [map_mul, hp, hq, hmul]⟩
  let L (i : ℕ) : MvPolynomial V A := if hi : i < s then (hr i hi).choose else 0
  have hL (i : ℕ) (hi : i < s) : MvPolynomial.map φ (L i) = l i := by
    simpa only [L, dite_eq_left hi] using (hr i hi).choose_spec
  have hφ : Function.Injective (MvPolynomial.map (σ := V) φ) := by
    apply MvPolynomial.map_injective
    exact fun _ _ hab => Subtype.ext hab
  have hbase (p : MvPolynomial V F) :
      MvPolynomial.map φ (MvPolynomial.map (algebraMap F A) p) =
        MvPolynomial.map (algebraMap F E) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.map_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp => simp only [map_mul, MvPolynomial.map_X, hp]
  refine ⟨t, L, ?_, k, hk, hφ ((hL k hk).trans (hout.trans (hbase f).symm))⟩
  intro i hi
  rcases hl i hi with ⟨v, hv⟩ | ha | ⟨u, hu, v, hv, hadd⟩ | ⟨u, hu, v, hv, hmul⟩
  · exact Or.inl ⟨v, hφ (by simpa only [hL i hi, MvPolynomial.map_X] using hv)⟩
  · obtain ⟨b, hb⟩ := hc i hi ha
    exact Or.inr (Or.inl ⟨b, hφ ((hL i hi).trans hb.symm)⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, hφ ?_⟩))
    simpa only [map_add, hL i hi, hL u (hu.trans hi), hL v (hv.trans hi)] using hadd
  · refine Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, hφ ?_⟩))
    simpa only [map_mul, hL i hi, hL u (hu.trans hi), hL v (hv.trans hi)] using hmul

private theorem descent_zariski (F L : Type) [Field F] [Field L] [Algebra F L]
    [hft : Algebra.FiniteType F L] : Algebra.IsAlgebraic F L := by
  classical
  obtain ⟨n, π, hπ⟩ : ∃ (n : ℕ) (π : MvPolynomial (Fin n) F →ₐ[F] L),
      Function.Surjective π := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let I := RingHom.ker π.toRingHom
  letI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective π.toRingHom hπ
  have hI := MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing I
  let ψ : (MvPolynomial (Fin n) F ⧸ I) →ₐ[F] L :=
    Ideal.Quotient.liftₐ I π (fun _ hp => hp)
  constructor
  intro x
  obtain ⟨p, rfl⟩ := hπ x
  have hh : IsIntegral F (Ideal.Quotient.mk I p) := hI _
  exact (hh.map ψ).isAlgebraic

private theorem descent_embedding (F L K : Type) [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra F K] [Algebra.IsAlgebraic F L] [IsAlgClosed K] :
    Nonempty (L →ₐ[F] K) := by
  classical
  first
  | exact ⟨IsAlgClosed.lift (M := K) (R := F) (S := L)⟩
  | apply IntermediateField.nonempty_algHom_of_splits
    intro x
    constructor
    · have hx : IsAlgebraic F x := by
        first | exact Algebra.IsAlgebraic.isAlgebraic x | exact?
      first | exact hx.isIntegral | exact Algebra.IsIntegral.isIntegral x | exact?
    · first | exact IsAlgClosed.splits _ | exact?

set_option maxHeartbeats 2000000 in
theorem computes_over_algClosed_of_computes_over_extension
    {F E K V : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [IsAlgClosed K] {f : MvPolynomial V F} {s : ℕ}
    (h : Computes (MvPolynomial.map (algebraMap F E) f) s) :
    Computes (MvPolynomial.map (algebraMap F K) f) s := by
  classical
  obtain ⟨t, ht⟩ := descent_finite_model h
  let A := Algebra.adjoin F (↑t : Set E)
  change Computes (MvPolynomial.map (algebraMap F A) f) s at ht
  letI : Algebra.FiniteType F A := by
    have hfg : (Algebra.adjoin F (↑t : Set E)).FG := ⟨t, rfl⟩
    first
    | infer_instance
    | exact hfg.finiteType
    | exact (Subalgebra.fg_iff_finiteType _).mp hfg
    | exact Subalgebra.fg_iff_finiteType.mp hfg
    | exact?
  obtain ⟨m, hm⟩ : ∃ m : Ideal A, m.IsMaximal := Ideal.exists_maximal A
  letI : m.IsMaximal := hm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI : Algebra.FiniteType F (A ⧸ m) := by
    first
    | infer_instance
    | apply Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F m)
      exact Ideal.Quotient.mk_surjective
  letI : Algebra.IsAlgebraic F (A ⧸ m) := descent_zariski F (A ⧸ m)
  obtain ⟨ψ⟩ := descent_embedding F (A ⧸ m) K
  let ρ := ψ.comp (Ideal.Quotient.mkₐ F m)
  have hback (p : MvPolynomial V F) :
      MvPolynomial.map ρ.toRingHom (MvPolynomial.map (algebraMap F A) p) =
        MvPolynomial.map (algebraMap F K) p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.map_C]
      exact congrArg (C : K → MvPolynomial V K) (ρ.commutes a)
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp => simp only [map_mul, MvPolynomial.map_X, hp]
  simpa only [hback] using descent_computes_map ρ.toRingHom ht

private theorem descent_map_bits {F E V : Type} [Field F] [Field E] (φ : F →+* E)
    {r : ℕ} (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) F) :
    MvPolynomial.map φ
        (aeval (Sum.elim (X : V → MvPolynomial V F) (fun i => if e i then 1 else 0)) p) =
      aeval (Sum.elim (X : V → MvPolynomial V E) (fun i => if e i then 1 else 0))
        (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul]
    refine congrArg₂ (fun a b : MvPolynomial V E => a * b) hp ?_
    cases v with
    | inl v => simp
    | inr i => cases h : e i <;> simp [h]

private theorem descent_degree_map_le {F E V : Type} [Field F] [Field E]
    (φ : F →+* E) (p : MvPolynomial V F) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  classical
  first
  | exact MvPolynomial.totalDegree_map_le φ p
  | exact MvPolynomial.totalDegree_map_le p φ
  | exact MvPolynomial.totalDegree_map φ p
  | exact MvPolynomial.totalDegree_map p φ
  | have hs : (MvPolynomial.map φ p).support ⊆ p.support := by
      first
      | exact MvPolynomial.support_map_subset φ p
      | exact MvPolynomial.support_map_subset p φ
      | apply MvPolynomial.support_map_subset
      | intro d hd
        by_contra hn
        have hz : p.coeff d = 0 := by
          by_contra hz
          apply hn
          first
          | exact MvPolynomial.mem_support_iff.mpr hz
          | exact Finsupp.mem_support_iff.mpr hz
          | simpa using hz
        have hm : (MvPolynomial.map φ p).coeff d ≠ 0 := by
          first
          | exact MvPolynomial.mem_support_iff.mp hd
          | exact Finsupp.mem_support_iff.mp hd
          | simpa using hd
        apply hm
        first | simpa [hz] | simpa only [MvPolynomial.coeff_map, hz, map_zero]
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro d hd
    exact Finset.le_sup (hs hd)

theorem strict_over_extension_of_hard_over_algClosed
    {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [IsAlgClosed K] (f : Family F) (hf : f ∈ VNP F)
    (hhard : ∀ a : ℕ, ∃ n, ¬ Computes
      (MvPolynomial.map (algebraMap F K) (f.poly n)) (n ^ a + a)) :
    VP E ⊂ VNP E := by
  classical
  let φ := algebraMap F E
  let f' : Family E := { vars := f.vars, poly := fun n => MvPolynomial.map φ (f.poly n) }
  have hf' : f' ∈ VNP E := by
    obtain ⟨r, g, ⟨a, ha⟩, he⟩ := hf
    refine ⟨r, fun n => MvPolynomial.map φ (g n), ⟨a, fun n => ?_⟩, fun n => ?_⟩
    · obtain ⟨hv, hd, hs⟩ := ha n
      exact ⟨hv, (descent_degree_map_le φ (g n)).trans hd, descent_computes_map φ hs⟩
    · change MvPolynomial.map φ (f.poly n) = _
      rw [he n, map_sum]
      exact Finset.sum_congr rfl fun e _ => descent_map_bits φ e (g n)
  refine ⟨vp_subset_vnp E, ?_⟩
  intro hcollapse
  obtain ⟨a, ha⟩ := hcollapse hf'
  obtain ⟨n, hn⟩ := hhard a
  exact hn (computes_over_algClosed_of_computes_over_extension
    (F := F) (E := E) (K := K) (f := f.poly n) (ha n).2.2)

def HasHardClosureFamily (F : Type) [Field F] : Prop :=
  ∃ f : Family F, f ∈ VNP F ∧ ∀ a : ℕ, ∃ n, ¬ Computes
    (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (f.poly n)) (n ^ a + a)

private theorem descent_strict_of_hard (F E : Type) [Field F] [Field E] [Algebra F E]
    (h : HasHardClosureFamily F) : VP E ⊂ VNP E := by
  obtain ⟨f, hf, hh⟩ := h
  exact strict_over_extension_of_hard_over_algClosed (E := E) (K := AlgebraicClosure F) f hf hh

theorem P_of_hard_prime_fields (hQ : HasHardClosureFamily ℚ)
    (hp : ∀ (p : ℕ) [Fact p.Prime], HasHardClosureFamily (ZMod p)) : P := by
  intro E instE
  obtain ⟨p, hc⟩ : ∃ p : ℕ, CharP E p := ⟨ringChar E, inferInstance⟩
  letI : CharP E p := hc
  have hcases : p.Prime ∨ p = 0 := by
    first | exact CharP.char_is_prime_or_zero E p | exact?
  rcases hcases with hprime | rfl
  · letI : Fact p.Prime := ⟨hprime⟩
    letI : Algebra (ZMod p) E := by
      first
      | infer_instance
      | exact (ZMod.castHom (dvd_refl p) E).toAlgebra
      | exact ZMod.algebra _ _
    exact descent_strict_of_hard (ZMod p) E (hp p)
  · letI : CharZero E := by
      first | infer_instance | exact CharP.charP_to_charZero E | exact?
    exact descent_strict_of_hard ℚ E hQ



end Problem
