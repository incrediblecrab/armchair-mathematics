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

noncomputable def packVerifier {k K V I : Type} [Field k] [Field K]
    (ι : k →+* K) (c : I → Polynomial K) :
    MvPolynomial (V ⊕ I) k →+* Polynomial (MvPolynomial V K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C.comp ι))
    (Sum.elim (fun v => Polynomial.C (MvPolynomial.X v))
      (fun i => (c i).map MvPolynomial.C))

theorem pack_eval_verifier {K V : Type} [Field K] {r : ℕ}
    (ι : ZMod 2 →+* K) (c : Fin r → Polynomial K)
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (t : K) (e : Fin r → Bool)
    (h : ∀ i, (c i).eval t = if e i then 1 else 0) :
    (packVerifier ι c p).eval (MvPolynomial.C t) = MvPolynomial.map ι (plugBits e p) := by
  have hx (v : V ⊕ Fin r) :
      (packVerifier ι c (X v)).eval (MvPolynomial.C t) =
        MvPolynomial.map ι (plugBits e (X v)) := by
    cases v with
    | inl v => simp [packVerifier, plugBits]
    | inr i =>
      cases hb : e i <;>
        simp [packVerifier, plugBits, Polynomial.eval_map, Polynomial.eval₂_at_apply, h, hb]
  induction p using MvPolynomial.induction_on with
  | C a => simp [packVerifier, plugBits]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, Polynomial.eval_mul]
    exact congrArg₂ (· * ·) ih (hx v)

def packBoolEquiv : Bool ≃ ZMod 2 where
  toFun := fun b => if b then 1 else 0
  invFun := fun z => decide (z = 1)
  left_inv := by decide
  right_inv := by decide

noncomputable def packBitIndex {K : Type} [Field K] [Algebra (ZMod 2) K] {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) K) : K ≃ (Fin r → Bool) :=
  b.equivFun.toEquiv.trans (Equiv.piCongrRight fun _ => packBoolEquiv.symm)

theorem pack_bit_coord {K : Type} [Field K] [Algebra (ZMod 2) K] {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) K) (t : K) (i : Fin r) :
    b.equivFun t i = if packBitIndex b t i then 1 else 0 :=
  (packBoolEquiv.apply_symm_apply (b.equivFun t i)).symm

theorem pack_trace_coord {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] [Algebra.IsSeparable (ZMod 2) K] {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) K) (t : K) (i : Fin r) :
    Algebra.trace (ZMod 2) K (b.traceDual i * t) = b.equivFun t i := by
  calc
    _ = Algebra.trace (ZMod 2) K (b.traceDual i * ∑ j, b.repr t j • b j) :=
      congrArg (fun u => Algebra.trace (ZMod 2) K (b.traceDual i * u)) (b.sum_repr t).symm
    _ = _ := by
      rw [Finset.mul_sum, map_sum]
      simp [mul_smul_comm, b.trace_traceDual_mul, smul_ite, Module.Basis.equivFun_apply]

theorem pack_sum_verifier {K V : Type} [Field K] [Fintype K] {r : ℕ}
    (ι : ZMod 2 →+* K) (c : Fin r → Polynomial K) (E : K ≃ (Fin r → Bool))
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2))
    (h : ∀ t i, (c i).eval t = if E t i then 1 else 0) :
    MvPolynomial.map ι (∑ e, plugBits e p) =
      ∑ t : K, (packVerifier ι c p).eval (MvPolynomial.C t) := by
  classical
  rw [map_sum, ← E.sum_comp (fun e => MvPolynomial.map ι (plugBits e p))]
  exact Finset.sum_congr rfl fun t _ => (pack_eval_verifier ι c p t (E t) (h t)).symm

#check Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
#check Polynomial.eq_zero_of_forall_eval_zero_of_natDegree_lt_card
#check Polynomial.eq_zero_of_natDegree_lt_card_of_isRoot
#check Polynomial.card_roots
#check Polynomial.mem_roots
#check Multiset.toFinset_card_le
#check Polynomial.natDegree_sum_le_of_forall_le
#check Polynomial.natDegree_sum_le
#check Polynomial.degree_sum_lt
#check Polynomial.coeff_monomial
#check Polynomial.eval_monomial
#check sum_pow_char_pow
#check Finset.sum_pow_char_pow
#check add_pow_char_pow
#check Finite.injective_iff_surjective
#check LinearMap.injective_iff_map_eq_zero
#check Fintype.bijective_iff_injective_and_card
#check pow_right_strictMono₀
#check Algebra.smul_def
#check CharTwo.neg_eq
#check ZMod.castHom
#check AlgHom.linearIndependent
#check Algebra.trace_eq_sum_automorphisms'
#check Algebra.trace_eq_sum_embeddings_gen
#check Algebra.trace_eq_sum_automorphisms_of_isGalois
#check Algebra.trace_apply



end Problem
