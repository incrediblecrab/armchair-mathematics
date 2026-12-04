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

theorem probe_integer_normalize {T : Type} (p : MvPolynomial T ℤ) (hp : p ≠ 0) :
    ∃ (g : ℤ) (q : MvPolynomial T ℤ), p = C g * q ∧
      ∀ (K : Type) [Field K], MvPolynomial.map (Int.castRingHom K) q ≠ 0 := by
  classical
  let I : Ideal ℤ := Ideal.span (Set.range p.coeff)
  let g := Submodule.IsPrincipal.generator I
  have hc (d : T →₀ ℕ) : ∃ a : ℤ, p.coeff d = a * g :=
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp
      (Ideal.subset_span (Set.mem_range_self d))
  choose a ha using hc
  let q : MvPolynomial T ℤ := ∑ d ∈ p.support, monomial d (a d)
  have heq : p = C g * q := by
    calc
      p = ∑ d ∈ p.support, monomial d (p.coeff d) := p.as_sum
      _ = ∑ d ∈ p.support, C g * monomial d (a d) := by
        apply Finset.sum_congr rfl
        intro d _
        ext m
        simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          mul_ite, mul_zero, ha d, mul_comm g (a d)]
      _ = C g * q := (Finset.mul_sum ..).symm
  have hg0 : g ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using heq)
  refine ⟨g, q, heq, ?_⟩
  intro K inst hz
  let J : Ideal ℤ := {
    carrier := {z | ∃ b : ℤ, (b : K) = 0 ∧ z = g * b}
    zero_mem' := ⟨0, by simp, by simp⟩
    add_mem' := by
      rintro x y ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
      exact ⟨b + c, by simp [hb, hc], by ring⟩
    smul_mem' := by
      rintro k x ⟨b, hb, rfl⟩
      exact ⟨k * b, by simp [hb], by change k * (g * b) = g * (k * b); ring⟩ }
  have hij : I ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨d, rfl⟩
    refine ⟨q.coeff d, ?_, ?_⟩
    · simpa [MvPolynomial.coeff_map] using
        congrArg (fun u : MvPolynomial T K => u.coeff d) hz
    · simpa only [MvPolynomial.coeff_C_mul] using
        congrArg (fun u : MvPolynomial T ℤ => u.coeff d) heq
  have hg : g ∈ I :=
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mpr ⟨1, (one_smul _ _).symm⟩
  obtain ⟨b, hb, hgb⟩ := hij hg
  have hb1 : b = 1 := mul_left_cancel₀ hg0
    (show g * b = g * 1 by simpa using hgb.symm)
  simp [hb1] at hb

theorem probe_generic_kernel {T K : Type} [Field K] (θ : MvPolynomial T ℤ →+* K)
    (hθ : ∀ q : MvPolynomial T ℤ,
      (∀ (L : Type) [Field L], MvPolynomial.map (Int.castRingHom L) q ≠ 0) → θ q ≠ 0)
    (p : MvPolynomial T ℤ) (hz : θ p = 0) :
    MvPolynomial.map (Int.castRingHom K) p = 0 := by
  by_contra h
  have hp : p ≠ 0 := by rintro rfl; simp at h
  obtain ⟨g, q, he, hq⟩ := probe_integer_normalize p hp
  have hc : θ.comp (C : ℤ →+* MvPolynomial T ℤ) = Int.castRingHom K :=
    Subsingleton.elim _ _
  have hcg : θ (C g) = (g : K) := DFunLike.congr_fun hc g
  rw [he, map_mul, hcg] at hz
  have hg := (mul_eq_zero.mp hz).resolve_right (hθ q hq)
  apply h
  rw [he, map_mul, MvPolynomial.map_C]
  change C (g : K) * _ = 0
  rw [hg, map_zero, zero_mul]

theorem probe_independent_over_int_image {T K R : Type} [Field K] [CommRing R]
    [Algebra R K] (ι : ℤ →+* R) (hι : Function.Surjective ι)
    (hinj : Function.Injective (algebraMap R K))
    (θ : MvPolynomial T ℤ →+* K)
    (hker : ∀ p, θ p = 0 → MvPolynomial.map (Int.castRingHom K) p = 0) :
    AlgebraicIndependent R (fun t : T => θ (X t)) := by
  let x : T → K := fun t => θ (X t)
  have hcomp : (algebraMap R K).comp ι = Int.castRingHom K := Subsingleton.elim _ _
  have hC : θ.comp (C : ℤ →+* MvPolynomial T ℤ) = (algebraMap R K).comp ι :=
    Subsingleton.elim _ _
  have hc (z : ℤ) : θ (C z) = algebraMap R K (ι z) := DFunLike.congr_fun hC z
  have hev (p : MvPolynomial T ℤ) : aeval x (MvPolynomial.map ι p) = θ p := by
    induction p using MvPolynomial.induction_on <;> simp_all [x]
  apply algebraicIndependent_iff.mpr
  intro q hq
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective ι hι q
  have hz : θ p = 0 := (hev p).symm.trans hq
  have hz' := hker p hz
  ext d
  apply hinj
  simpa only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, map_zero,
    ← RingHom.comp_apply, hcomp] using
    congrArg (fun f : MvPolynomial T K => f.coeff d) hz'

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {A : Type} [CommRing A] [IsDomain A] [Algebra A k] [IsFractionRing A k]
variable [Algebra A L] [IsScalarTower A k L] {i : Type} (x : i → L)
#find AlgebraicIndependent A x ↔ AlgebraicIndependent k x
#find AlgebraicIndependent k x ↔ AlgebraicIndependent A x
#find Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) ≤ _
#find Algebra.trdeg A L = _ + _
end



end Problem
