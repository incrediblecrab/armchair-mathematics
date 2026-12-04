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

noncomputable def wfBitSum {R V : Type} [CommSemiring R] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) R) : MvPolynomial V R :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

structure WFVerifier (F : Type) [Field F] (m : ℕ) where
  v : ℕ
  r : ℕ
  p : MvPolynomial (Fin v ⊕ Fin r) F
  vars_le : v + r ≤ m
  deg_le : p.totalDegree ≤ m
  comp : Computes p m

def WFGood (F : Type) [Field F] (m s : ℕ) : Prop :=
  ∀ c : WFVerifier F m, Computes (wfBitSum c.p) s

private theorem wf_deg_prod {R V I : Type} [CommSemiring R]
    (s : Finset I) (q : I → MvPolynomial V R) :
    (∏ i ∈ s, q i).totalDegree ≤ ∑ i ∈ s, (q i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem wf_degree_subst {F V U : Type} [Field F]
    (f : V → MvPolynomial U F) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial V F) : (aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  have hmon (d : V →₀ ℕ) (c : F) :
      (aeval f (monomial d c)).totalDegree ≤ d.sum (fun _ n => n) := by
    rw [aeval_monomial]
    calc
      _ ≤ ((algebraMap F (MvPolynomial U F)) c).totalDegree +
          (d.prod fun i n => f i ^ n).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = (∏ i ∈ d.support, f i ^ d i).totalDegree := by
        change (C c : MvPolynomial U F).totalDegree + _ = _
        simp [Finsupp.prod]
      _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := wf_deg_prod _ _
      _ ≤ ∑ i ∈ d.support, d i := by
        apply Finset.sum_le_sum
        intro i _
        exact (MvPolynomial.totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (d i) (hf i))
      _ = _ := rfl
  have he : aeval f p = ∑ d ∈ p.support, aeval f (monomial d (p.coeff d)) := by
    rw [← map_sum]
    exact congrArg (fun z => aeval f z) p.as_sum
  rw [he]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro d hd
  exact (hmon d _).trans (MvPolynomial.le_totalDegree hd)

theorem wf_degree_bits {F V : Type} [Field F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : (wfBitSum p).totalDegree ≤ p.totalDegree := by
  classical
  unfold wfBitSum
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro e _
  apply wf_degree_subst
  rintro (v | i)
  · simp
  · cases h : e i <;> simp [h]

theorem wfBitSum_rename {F V U : Type} [Field F] {r : ℕ}
    (h : V → U) (p : MvPolynomial (V ⊕ Fin r) F) :
    wfBitSum (rename (Sum.map h (id : Fin r → Fin r)) p) = rename h (wfBitSum p) := by
  classical
  unfold wfBitSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl v => simp [hp]
    | inr j => cases he : e j <;> simp [he, hp]

theorem wf_budget_dom (b k : ℕ) : ∃ a : ℕ, ∀ n : ℕ,
    n ^ b + b ≤ n ^ a + a ∧ (n ^ b + b) ^ k + k ≤ n ^ a + a := by
  let a := (b + 1) * k + (b + 1) + k + (b + 1) ^ k
  have hba : b + 1 ≤ a := by dsimp [a]; omega
  have hka : k ≤ a := by dsimp [a]; omega
  have hbig : (b + 1) ^ k + k ≤ a := by dsimp [a]; omega
  have hprod : (b + 1) * k ≤ a := by dsimp [a]; omega
  refine ⟨a, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hn' := Nat.pow_le_pow_left hn b
    rw [one_pow] at hn'
    have hsmall : n ^ b + b ≤ b + 1 := by omega
    have hsmall' := Nat.pow_le_pow_left hsmall k
    omega
  · have hpos : 0 < n := by omega
    have h2 : 2 ≤ n := by omega
    have hbn : b ≤ n ^ b :=
      (Nat.le_of_lt (Nat.lt_two_pow_self (n := b))).trans (Nat.pow_le_pow_left h2 b)
    have hBn : n ^ b + b ≤ n ^ (b + 1) := calc
      _ ≤ n ^ b * 2 := by omega
      _ ≤ n ^ b * n := Nat.mul_le_mul_left _ h2
      _ = _ := (pow_succ n b).symm
    constructor
    · exact Nat.add_le_add (Nat.pow_le_pow_right hpos (by omega : b ≤ a)) (by omega)
    · apply Nat.add_le_add _ hka
      calc
        _ ≤ (n ^ (b + 1)) ^ k := Nat.pow_le_pow_left hBn k
        _ = n ^ ((b + 1) * k) := (pow_mul _ _ _).symm
        _ ≤ n ^ a := Nat.pow_le_pow_right hpos hprod

theorem wf_collapse_of_good (F : Type) [Field F] (k : ℕ)
    (hg : ∀ m s : ℕ, m ^ k + k ≤ s → WFGood F m s) : VNP F ⊆ VP F := by
  classical
  rintro f ⟨r, g, ⟨b, hb⟩, he⟩
  obtain ⟨a, ha⟩ := wf_budget_dom b k
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := hb n
  change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ n ^ b + b at hv
  rw [Fintype.card_sum, Fintype.card_fin] at hv
  let m := n ^ b + b
  let iso := Fintype.equivFin (f.vars n)
  let c : WFVerifier F m :=
    { v := Fintype.card (f.vars n)
      r := r n
      p := rename (Sum.map (⇑iso) (id : Fin (r n) → Fin (r n)))) (g n)
      vars_le := hv
      deg_le := (MvPolynomial.totalDegree_rename_le _ _).trans hd
      comp := computes_rename _ hc }
  have ho : f.poly n = wfBitSum (g n) := he n
  rw [ho]
  refine ⟨(Nat.le_add_right _ _).trans (hv.trans (ha n).1),
    (wf_degree_bits _).trans (hd.trans (ha n).1), ?_⟩
  have hs := computes_rename (⇑iso.symm) (hg m _ (ha n).2 c)
  change Computes (rename (⇑iso.symm)
    (wfBitSum (rename (Sum.map (⇑iso) (id : Fin (r n) → Fin (r n)))) (g n)))) _ at hs
  simpa [wfBitSum_rename, MvPolynomial.rename_rename, Function.comp_def] using hs



end Problem
