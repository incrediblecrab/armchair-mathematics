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

open scoped Classical

def walkBit {R : Type} [CommRing R] (b : Bool) : R := if b then 1 else 0

theorem walk_signed_filter {R I K : Type} [CommRing R] [Fintype I] [Fintype K]
    (v : K → I) :
    (∑ e : I → Bool, (∏ i, ((2 : R) * walkBit (e i) - 1)) *
      (∏ k, (walkBit (e (v k)) : R))) =
      if Function.Surjective v then 1 else 0 := by
  classical
  let s (b : Bool) : R := 2 * walkBit b - 1
  change (∑ e : I → Bool, (∏ i, s (e i)) * (∏ k, (walkBit (e (v k)) : R))) = _
  by_cases hv : Function.Surjective v
  · rw [if_pos hv, Finset.sum_eq_single (fun _ => true)]
    · norm_num [s, walkBit]
    · intro e _ he
      by_cases hall : ∀ i, e i = true
      · exact (he (funext hall)).elim
      · obtain ⟨i, hi⟩ : ∃ i, e i ≠ true := by simpa [not_forall] using hall
        obtain ⟨k, hk⟩ := hv i
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        cases hb : e i <;> simp_all [walkBit]
    · simp
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ : ∃ i, ∀ k, v k ≠ i := by
      by_contra! h
      exact hv h
    let flip (e : I → Bool) := Function.update e i (!e i)
    have split (e : I → Bool) : (∏ j, s (e j)) =
        s (e i) * ∏ j ∈ Finset.univ.erase i, s (e j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    apply Finset.sum_ninvolution flip
    · intro e
      have hm : (∏ k, (walkBit (flip e (v k)) : R)) =
          ∏ k, (walkBit (e (v k)) : R) := by
        apply Finset.prod_congr rfl
        intro k _
        simp [flip, Function.update_of_ne (hi k)]
      have hw : (∏ j, s (flip e j)) = -(∏ j, s (e j)) := by
        rw [split (flip e), split e]
        have hr : (∏ j ∈ Finset.univ.erase i, s (flip e j)) =
            ∏ j ∈ Finset.univ.erase i, s (e j) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [flip, Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hn : s (flip e i) = -s (e i) := by
          cases hb : e i <;> simp [flip, s, walkBit, hb] <;> ring
        rw [hr, hn, neg_mul]
      rw [hw, hm]
      ring
    · intro e _ he
      have h := congrFun he i
      cases hb : e i <;> simp [flip, hb] at h
    · simp
    · intro e
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne hj]

noncomputable def walkDP {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) : ℕ → I → A
  | 0, j => y j
  | t+1, j => y j * ∑ i, walkDP x y t i * x i j

def walkEdges {A I : Type} [CommSemiring A] (x : I → I → A) :
    (t : ℕ) → I → (Fin t → I) → A
  | 0, _, _ => 1
  | t+1, j, u => walkEdges x t (u 0) (fun k => u k.succ) * x (u 0) j

theorem walk_uncons_sum {I A : Type} [Fintype I] [AddCommMonoid A]
    {t : ℕ} (f : (Fin (t+1) → I) → A) :
    ∑ u, f u = ∑ j : I, ∑ u : Fin t → I, f (Fin.cons j u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => I)).sum_comp f, Fintype.sum_prod_type] <;> rfl

theorem walkDP_expand {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) (t : ℕ) (j : I) :
    walkDP x y t j = ∑ u : Fin t → I, walkEdges x t j u * (y j * ∏ k, y (u k)) := by
  induction t generalizing j with
  | zero => simp [walkDP, walkEdges]
  | succ t ih =>
    rw [walkDP, walk_uncons_sum]
    simp only [walkEdges, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ih]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    ring

theorem walk_total_expand {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) (t : ℕ) :
    (∑ j, walkDP x y t j) = ∑ v : Fin (t+1) → I,
      walkEdges x t (v 0) (fun k => v k.succ) * ∏ k, y (v k) := by
  rw [walk_uncons_sum]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, walkDP_expand]

theorem walk_weighted {A I : Type} [CommRing A] [Fintype I]
    (x : I → I → A) (t : ℕ) :
    (∑ e : I → Bool, (∏ i, ((2 : A) * walkBit (e i) - 1)) *
      ∑ j, walkDP x (fun i => walkBit (e i)) t j) =
    ∑ v : Fin (t+1) → I, if Function.Surjective v then
      walkEdges x t (v 0) (fun k => v k.succ) else 0 := by
  simp_rw [walk_total_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  let a := walkEdges x t (v 0) (fun k => v k.succ)
  calc
    _ = ∑ e : I → Bool, ((∏ i, ((2 : A) * walkBit (e i) - 1)) *
          ∏ k, walkBit (e (v k))) * a := by
      apply Finset.sum_congr rfl
      intro e _
      dsimp [a]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, walk_signed_filter]
      split <;> simp [a]

#check Finsupp.single_apply
#check Finset.sum_apply
#check Finsupp.single_eq_same
#check Finsupp.coe_finset_sum
#check MvPolynomial.C_mul_monomial
#check MvPolynomial.X
#check MvPolynomial.coeff_sum
#check MvPolynomial.coeff_add
#check MvPolynomial.coeff_C_mul
#check Equiv.ofBijective_apply



end Problem
