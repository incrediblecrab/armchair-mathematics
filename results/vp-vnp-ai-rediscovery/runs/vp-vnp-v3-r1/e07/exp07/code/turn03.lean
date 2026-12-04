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

def fiberTwist {K : Type} [CommRing K] (b : Fin 3 → K)
    (lit : Fin 3 → Bool) (m : ℕ) : K :=
  ∑ j, if lit j then b j ^ m else 0

def fiberClause {K : Type} [CommRing K] (b : Fin 3 → K) (lit : Fin 3 → Bool) : K :=
  fiberTwist b lit 1 * fiberTwist b lit 2 * fiberTwist b lit 4

theorem fiberClause_indicator {K : Type} [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] (hK : Fintype.card K = 8)
    (b : Fin 3 → K) (hb : LinearIndependent (ZMod 2) b) (lit : Fin 3 → Bool) :
    fiberClause b lit = if ∃ j, lit j = true then 1 else 0 := by
  classical
  have sq (m : ℕ) : fiberTwist b lit m ^ 2 = fiberTwist b lit (m * 2) := by
    calc
      _ = (frobenius K 2) (∑ j, if lit j then b j ^ m else 0) := rfl
      _ = ∑ j, (frobenius K 2) (if lit j then b j ^ m else 0) := map_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun j _ => by
        cases h : lit j <;> simp [frobenius_def, pow_mul]
  have hpow : fiberClause b lit = fiberTwist b lit 1 ^ 7 := by
    unfold fiberClause
    rw [← (show fiberTwist b lit 2 ^ 2 = fiberTwist b lit 4 from sq 2),
        ← (show fiberTwist b lit 1 ^ 2 = fiberTwist b lit 2 from sq 1)]
    ring
  rw [hpow]
  by_cases h : ∃ j, lit j = true
  · rw [if_pos h]
    obtain ⟨j, hj⟩ := h
    have hn : fiberTwist b lit 1 ≠ 0 := by
      intro hzero
      have hs : ∑ i, (if lit i then (1 : ZMod 2) else 0) • b i = 0 := by
        simpa [fiberTwist, ite_smul] using hzero
      have hc := (Fintype.linearIndependent_iff.mp hb
        (fun i => if lit i then (1 : ZMod 2) else 0) hs) j
      simp [hj] at hc
    simpa [hK] using FiniteField.pow_card_sub_one_eq_one _ hn
  · have hf (j : Fin 3) : lit j = false := by
      cases hj : lit j with
      | false => rfl
      | true => exact (h ⟨j, hj⟩).elim
    simp [fiberTwist, hf]

theorem fiberClause_tagged {K A I D : Type} [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] [CommRing A] [Algebra K A] [Fintype I] [Fintype D]
    (hK : Fintype.card K = 8) (b : Fin 3 → K) (hb : LinearIndependent (ZMod 2) b)
    (lit : D → Fin 3 → Bool) (e : I → Bool) (z : I → A) :
    (∏ c, algebraMap K A (fiberClause b (lit c))) *
        (∏ i, (1 + (z i - 1) * (if e i then 1 else 0))) =
      if ∀ c, ∃ j, lit c j = true then ∏ i, (if e i then z i else 1) else 0 := by
  classical
  have ht : (∏ i, (1 + (z i - 1) * (if e i then 1 else 0))) =
      ∏ i, (if e i then z i else 1) := by
    apply Finset.prod_congr rfl
    intro i _
    cases h : e i <;> simp
  rw [ht]
  have hc (c : D) : algebraMap K A (fiberClause b (lit c)) =
      (if ∃ j, lit c j = true then 1 else 0) := by
    rw [fiberClause_indicator hK b hb]
    split <;> simp
  by_cases hall : ∀ c, ∃ j, lit c j = true
  · simp [hc, hall]
  · obtain ⟨c, hbad⟩ := Classical.not_forall.mp hall
    have hz : (∏ d, algebraMap K A (fiberClause b (lit d))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc, hbad])
    rw [hz, zero_mul, if_neg hall]

theorem fiber_one_excess {I : Type} [Fintype I] (k : I → ℕ)
    (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = Fintype.card I + 1) :
    ∃ i, k i = 2 ∧ ∀ j, j ≠ i → k j = 1 := by
  classical
  let d (i : I) := k i - 1
  have he (i : I) : k i = d i + 1 := by
    have := hk i
    dsimp [d]
    omega
  have het : ∑ i, k i = (∑ i, d i) + Fintype.card I := by
    calc
      _ = ∑ i, (d i + 1) := Finset.sum_congr rfl fun i _ => he i
      _ = _ := by simp [Finset.sum_add_distrib]
  have hd : ∑ i, d i = 1 := by omega
  have hex : ∃ i, d i ≠ 0 := by
    by_contra! hn
    simp [hn] at hd
  obtain ⟨i, hi⟩ := hex
  have hsplit := Finset.sum_erase_add Finset.univ d (Finset.mem_univ i)
  have hz : ∑ j ∈ Finset.univ.erase i, d j = 0 := by omega
  refine ⟨i, by have := he i; omega, ?_⟩
  intro j hj
  have hle : d j ≤ ∑ t ∈ Finset.univ.erase i, d t :=
    Finset.single_le_sum (fun t _ => Nat.zero_le (d t))
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have := he j
  omega



end Problem
