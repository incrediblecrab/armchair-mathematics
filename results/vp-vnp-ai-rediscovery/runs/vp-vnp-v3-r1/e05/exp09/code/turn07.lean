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

open Classical in
theorem tri_bit_filter {r : ℕ} {R : Type*} [CommRing R] [CharP R 2]
    (f : Fin r → Fin r) (c : Fin r → R) :
    (∑ e : Fin r → Bool, ∏ i, if e (f i) then c i else 0) =
      if Function.Surjective f then ∏ i, c i else 0 := by
  classical
  let w (e : Fin r → Bool) : R := ∏ i, if e (f i) then c i else 0
  change (∑ e, w e) = _
  by_cases hs : Function.Surjective f
  · rw [if_pos hs]
    calc
      _ = w (fun _ => true) := by
        apply Finset.sum_eq_single (fun _ => true)
        · intro e _ he
          obtain ⟨j, hj⟩ : ∃ j, e j ≠ true :=
            Classical.not_forall.mp (fun h => he (funext h))
          obtain ⟨i, hi⟩ := hs j
          unfold w
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [hi, hj]
        · simp
      _ = _ := by simp [w]
  · rw [if_neg hs]
    obtain ⟨j, hj⟩ : ∃ j, ¬ ∃ i, f i = j := Classical.not_forall.mp hs
    let flip (e : Fin r → Bool) := Function.update e j (!e j)
    apply Finset.sum_ninvolution flip
    · intro e
      have hw : w (flip e) = w e := by
        unfold w
        apply Finset.prod_congr rfl
        intro i _
        have hij : f i ≠ j := fun h => hj ⟨i, h⟩
        simp [flip, Function.update_of_ne hij]
      rw [hw, CharTwo.add_self_eq_zero]
    · intro e _ he
      have h := congrFun he j
      cases hb : e j <;> simp [flip, hb] at h
    · simp
    · intro e
      funext i
      by_cases hi : i = j
      · subst i
        simp [flip]
      · simp [flip, Function.update_of_ne hi]

open Classical in
theorem tri_sum_linear_forms {r : ℕ} {R : Type*} [CommRing R] [CharP R 2]
    (A : Matrix (Fin r) (Fin r) R) :
    (∑ e : Fin r → Bool, ∏ i, ∑ j, if e j then A i j else 0) =
      ∑ f : Fin r → Fin r, if Function.Surjective f then ∏ i, A i (f i) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ f : Fin r → Fin r,
          ∏ i, if e (f i) then A i (f i) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.prod_univ_sum]
      have h : Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (Fin r))) =
          Finset.univ := by ext f; simp
      rw [h]
    _ = ∑ f : Fin r → Fin r, ∑ e : Fin r → Bool,
          ∏ i, if e (f i) then A i (f i) else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun f _ => tri_bit_filter f (fun i => A i (f i))

theorem tri_det_perm {r : ℕ} {R : Type*} [CommRing R] [CharP R 2]
    (A : Matrix (Fin r) (Fin r) R) :
    A.det = ∑ σ : Equiv.Perm (Fin r), ∏ i, A i (σ i) := by
  classical
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [h, Matrix.transpose_apply, CharTwo.neg_eq]

theorem tri_boolean_det {r : ℕ} {R : Type*} [CommRing R] [CharP R 2]
    (A : Matrix (Fin r) (Fin r) R) :
    (∑ e : Fin r → Bool, ∏ i, ∑ j, if e j then A i j else 0) = A.det := by
  classical
  rw [tri_sum_linear_forms, ← Finset.sum_filter, tri_det_perm]
  symm
  apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin r)) _ => (σ : Fin r → Fin r))
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    have hs := (Finset.mem_filter.mp hf).2
    have hi : Function.Injective f := Finite.injective_iff_surjective.mpr hs
    exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl

noncomputable def triFactor {S R : Type*} [CommSemiring R] {r : ℕ}
    (A : Fin r → Fin r → Matrix S S R) (e : Fin r → Bool) (i : Fin r) :
    Matrix S S R := fun s t => ∑ k, if e k then A i k s t else 0

def triEntry {R : Type*} {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) R)
    (j i : Fin n) : R :=
  if i < j then A i 0 0 else if i = j then A i 0 1 else A i 1 1

theorem tri_prod_entries {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Fin n → Matrix (Fin 2) (Fin 2) R) (hA : ∀ i, A i 1 0 = 0) :
    (List.ofFn A).prod 0 0 = ∏ i, A i 0 0 ∧
    (List.ofFn A).prod 0 1 = ∑ j, ∏ i, triEntry A j i := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let B : Fin n → Matrix (Fin 2) (Fin 2) R := fun i => A i.castSucc
    obtain ⟨hb0, hb1⟩ := ih B (fun i => hA i.castSucc)
    have hp : (List.ofFn A).prod = (List.ofFn B).prod * A (Fin.last n) := by
      rw [List.ofFn_succ' A]
      simp [List.concat_eq_append, B]
    have hold (j : Fin n) :
        (∏ i, triEntry A j.castSucc i) =
          (∏ i, triEntry B j i) * A (Fin.last n) 1 1 := by
      rw [Fin.prod_univ_castSucc]
      have h := Fin.castSucc_lt_last j
      simp [triEntry, B, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj,
        not_lt.mpr h.le, ne_of_gt h]
    have hlast : (∏ i, triEntry A (Fin.last n) i) =
        (∏ i, B i 0 0) * A (Fin.last n) 0 1 := by
      rw [Fin.prod_univ_castSucc]
      simp [triEntry, Fin.castSucc_lt_last, B]
    constructor
    · rw [hp, Matrix.mul_apply, Fin.sum_univ_two, hb0, hA, Fin.prod_univ_castSucc]
      simp [B]
    · rw [hp, Matrix.mul_apply, Fin.sum_univ_two, hb0, hb1,
        Fin.sum_univ_castSucc (fun j => ∏ i, triEntry A j i)]
      simp only [hold, hlast, ← Finset.sum_mul]
      exact add_comm _ _

def triTransitionMatrix {R : Type*} {r : ℕ}
    (A : Fin r → Fin r → Matrix (Fin 2) (Fin 2) R) (j : Fin r) :
    Matrix (Fin r) (Fin r) R :=
  fun i k => triEntry (fun m => A m k) j i

theorem tri_two_det {R : Type*} [CommRing R] [CharP R 2] {r : ℕ}
    (A : Fin r → Fin r → Matrix (Fin 2) (Fin 2) R) (hA : ∀ i k, A i k 1 0 = 0) :
    (∑ e : Fin r → Bool, (List.ofFn (triFactor A e)).prod 0 1) =
      ∑ j, (triTransitionMatrix A j).det := by
  classical
  have he (e : Fin r → Bool) (j i : Fin r) :
      triEntry (triFactor A e) j i =
        ∑ k, if e k then triTransitionMatrix A j i k else 0 := by
    by_cases h : i < j <;> by_cases h' : i = j <;>
      simp [triEntry, triFactor, triTransitionMatrix, h, h']
  calc
    _ = ∑ e : Fin r → Bool, ∑ j, ∏ i, triEntry (triFactor A e) j i := by
      apply Finset.sum_congr rfl
      intro e _
      exact (tri_prod_entries (triFactor A e) (fun i => by simp [triFactor, hA])).2
    _ = ∑ j, ∑ e : Fin r → Bool, ∏ i, triEntry (triFactor A e) j i := Finset.sum_comm
    _ = _ := by
      simp_rw [he]
      exact Finset.sum_congr rfl fun j _ => tri_boolean_det (triTransitionMatrix A j)

def triSrc {S : Type*} {n : ℕ} (a : S) (p : Fin n → S) (i : Fin n) : S :=
  (Fin.cons a p : Fin (n + 1) → S) i.castSucc

def triLast {S : Type*} {n : ℕ} (a : S) (p : Fin n → S) : S :=
  (Fin.cons a p : Fin (n + 1) → S) (Fin.last n)

theorem triSrc_cons_zero {S : Type*} {n : ℕ} (a b : S) (p : Fin n → S) :
    triSrc a (Fin.cons b p) 0 = a := by
  change (Fin.cons a (Fin.cons b p) : Fin (n + 2) → S) 0 = a
  simp

theorem triSrc_cons_succ {S : Type*} {n : ℕ} (a b : S) (p : Fin n → S) (i : Fin n) :
    triSrc a (Fin.cons b p) i.succ = triSrc b p i := by
  change (Fin.cons a (Fin.cons b p) : Fin (n + 2) → S) i.castSucc.succ = _
  rw [Fin.cons_succ]
  rfl

theorem triLast_cons {S : Type*} {n : ℕ} (a b : S) (p : Fin n → S) :
    triLast a (Fin.cons b p) = triLast b p := by
  change (Fin.cons a (Fin.cons b p) : Fin (n + 2) → S) (Fin.last n).succ = _
  rw [Fin.cons_succ]
  rfl

theorem tri_sum_cons {S R : Type*} [Fintype S] [AddCommMonoid R] {n : ℕ}
    (g : (Fin (n + 1) → S) → R) :
    (∑ p, g p) = ∑ b : S, ∑ p : Fin n → S, g (Fin.cons b p) := by
  classical
  let E : (S × (Fin n → S)) ≃ (Fin (n + 1) → S) :=
    { toFun := fun q => Fin.cons q.1 q.2
      invFun := fun p => (p 0, fun i => p i.succ)
      left_inv := by rintro ⟨b, p⟩; simp
      right_inv := by
        intro p
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  calc
    _ = ∑ q : S × (Fin n → S), g (E q) := (Equiv.sum_comp E g).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem tri_walk_expansion {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    {n : ℕ} (A : Fin n → Matrix S S R) (a b : S) :
    (List.ofFn A).prod a b =
      ∑ p : Fin n → S, (∏ i, A i (triSrc a p i) (p i)) *
        (if triLast a p = b then 1 else 0) := by
  classical
  induction n generalizing a b with
  | zero => simp [triLast, Matrix.one_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    conv_rhs => rw [tri_sum_cons]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro p _
    rw [Fin.prod_univ_succ]
    simp only [triSrc_cons_zero, triSrc_cons_succ, triLast_cons, Fin.cons_zero,
      Fin.cons_succ, mul_assoc]

def triPathMatrix {S R : Type*} {r : ℕ} (A : Fin r → Fin r → Matrix S S R)
    (a : S) (p : Fin r → S) : Matrix (Fin r) (Fin r) R :=
  fun i k => A i k (triSrc a p i) (p i)

theorem tri_walk_contract {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    [CharP R 2] {r : ℕ} (A : Fin r → Fin r → Matrix S S R) (a b : S) :
    (∑ e : Fin r → Bool, (List.ofFn (triFactor A e)).prod a b) =
      ∑ p : Fin r → S with triLast a p = b, (triPathMatrix A a p).det := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ p : Fin r → S,
          (∏ i, ∑ k, if e k then triPathMatrix A a p i k else 0) *
          (if triLast a p = b then 1 else 0) :=
      Finset.sum_congr rfl fun e _ => tri_walk_expansion (triFactor A e) a b
    _ = ∑ p : Fin r → S, ∑ e : Fin r → Bool,
          (∏ i, ∑ k, if e k then triPathMatrix A a p i k else 0) *
          (if triLast a p = b then 1 else 0) := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : triLast a p = b
      · simp only [if_pos h, mul_one]
        exact tri_boolean_det _
      · simp [h]

def triChanges {S : Type*} [DecidableEq S] {n : ℕ} (a : S) (p : Fin n → S) :
    Finset (Fin n × S) :=
  (Finset.univ.filter (fun i => p i ≠ triSrc a p i)).image (fun i => (i, p i))

theorem tri_mem_changes {S : Type*} [DecidableEq S] {n : ℕ}
    (a : S) (p : Fin n → S) (i : Fin n) (s : S) :
    (i, s) ∈ triChanges a p ↔ p i ≠ triSrc a p i ∧ p i = s := by
  classical
  constructor
  · intro hm
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    have hji : j = i := congrArg Prod.fst he
    subst j
    exact ⟨(Finset.mem_filter.mp hj).2, congrArg Prod.snd he⟩
  · rintro ⟨hn, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩

theorem tri_changes_injective {S : Type*} [DecidableEq S] {n : ℕ} (a : S) :
    Function.Injective (triChanges (n := n) a) := by
  intro p q h
  have H (k : Fin (n + 1)) :
      (Fin.cons a p : Fin (n + 1) → S) k = (Fin.cons a q : Fin (n + 1) → S) k := by
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      change triSrc a p i = triSrc a q i at ih
      simp only [Fin.cons_succ]
      by_cases hp : p i = triSrc a p i
      · by_cases hq : q i = triSrc a q i
        · exact hp.trans (ih.trans hq.symm)
        · have hm := (tri_mem_changes a q i (q i)).mpr ⟨hq, rfl⟩
          rw [← h] at hm
          exact ((tri_mem_changes a p i (q i)).mp hm).2
      · have hm := (tri_mem_changes a p i (p i)).mpr ⟨hp, rfl⟩
        rw [h] at hm
        exact ((tri_mem_changes a q i (p i)).mp hm).2.symm
  funext i
  simpa only [Fin.cons_succ] using H i.succ

theorem tri_encode_small {α : Type*} (u : Finset α) {K : ℕ} (h : u.card ≤ K) :
    ∃ g : Fin K → Option α, ∀ x, x ∈ u ↔ ∃ i, g i = some x := by
  classical
  let E := Fintype.equivFin ↥u
  have hu : Fintype.card ↥u ≤ K := by simpa using h
  let g (i : Fin K) : Option α :=
    if hi : i.val < Fintype.card ↥u then some ((E.symm ⟨i.val, hi⟩ : ↥u) : α) else none
  refine ⟨g, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let z := E ⟨x, hx⟩
    refine ⟨⟨z.val, z.isLt.trans_le hu⟩, ?_⟩
    dsimp only [g]
    rw [dif_pos z.isLt]
    change some ((E.symm (E ⟨x, hx⟩) : ↥u) : α) = some x
    rw [E.symm_apply_apply]
  · rintro ⟨i, hi⟩
    dsimp only [g] at hi
    split at hi
    · rename_i hlt
      exact (Option.some.inj hi) ▸ (E.symm ⟨i.val, hlt⟩).property
    · contradiction

open Classical in
theorem tri_small_graph_count {P α : Type*} [Fintype P] [Fintype α]
    (G : P → Finset α) (hinj : Function.Injective G) (K : ℕ) :
    (Finset.univ.filter (fun p => (G p).card ≤ K)).card ≤ (Fintype.card α + 1) ^ K := by
  classical
  let U := Finset.univ.filter (fun p => (G p).card ≤ K)
  have get (p : ↥U) := tri_encode_small (G p.val) ((Finset.mem_filter.mp p.property).2)
  let C (p : ↥U) : Fin K → Option α := (get p).choose
  have hc : Function.Injective C := by
    intro x y h
    apply Subtype.ext
    apply hinj
    ext z
    rw [(get x).choose_spec z, (get y).choose_spec z]
    change (∃ i, C x i = some z) ↔ ∃ i, C y i = some z
    rw [h]
  calc
    U.card = Fintype.card ↥U := (Fintype.card_coe U).symm
    _ ≤ _ := Fintype.card_le_of_injective C hc
    _ = _ := by simp

theorem tri_few_paths_card {S : Type*} [Fintype S] [DecidableEq S] {r : ℕ} (a : S) (K : ℕ) :
    (Finset.univ.filter (fun p : Fin r → S => (triChanges a p).card ≤ K)).card ≤
      (r * Fintype.card S + 1) ^ K := by
  simpa using tri_small_graph_count (triChanges (n := r) a) (tri_changes_injective a) K

def triPaths {S : Type*} [Fintype S] [DecidableEq S] (r : ℕ) (a b : S) (K : ℕ) :
    Finset (Fin r → S) :=
  Finset.univ.filter (fun p => triLast a p = b ∧ (triChanges a p).card ≤ K)

theorem tri_paths_bound {S : Type*} [Fintype S] [DecidableEq S] {r : ℕ} (a b : S) (K : ℕ) :
    (triPaths r a b K).card ≤ (r * Fintype.card S + 1) ^ K := by
  apply le_trans (Finset.card_le_card ?_) (tri_few_paths_card a K)
  exact fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩

theorem tri_walk_contract_few {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    [CharP R 2] {r : ℕ} (A : Fin r → Fin r → Matrix S S R) (a b : S) (K : ℕ)
    (hK : ∀ p : Fin r → S, triLast a p = b → K < (triChanges a p).card →
      ∃ i, ∀ k, A i k (triSrc a p i) (p i) = 0) :
    (∑ e : Fin r → Bool, (List.ofFn (triFactor A e)).prod a b) =
      ∑ p ∈ triPaths r a b K, (triPathMatrix A a p).det := by
  classical
  rw [tri_walk_contract]
  symm
  apply Finset.sum_subset
  · exact fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  · intro p hp hnot
    have he := (Finset.mem_filter.mp hp).2
    have hlt : K < (triChanges a p).card := by
      by_contra! h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, h⟩)
    obtain ⟨i, hi⟩ := hK p he hlt
    exact Matrix.det_eq_zero_of_row_eq_zero i hi

noncomputable def triFormalFactor {S V F : Type} [CommSemiring F] {r : ℕ}
    (A : Fin r → Fin r → Matrix S S (MvPolynomial V F)) (i : Fin r) :
    Matrix S S (MvPolynomial (V ⊕ Fin r) F) :=
  fun s t => ∑ k, rename (Sum.inl : V → V ⊕ Fin r) (A i k s t) * X (.inr k)

noncomputable def triPlug {V F : Type} [CommSemiring F] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X fun k => if e k then 1 else 0)

theorem tri_formal_eval {S V F : Type} [Fintype S] [DecidableEq S] [CommSemiring F]
    {r : ℕ} (A : Fin r → Fin r → Matrix S S (MvPolynomial V F))
    (e : Fin r → Bool) (a b : S) :
    triPlug e ((List.ofFn (triFormalFactor A)).prod a b) =
      (List.ofFn (triFactor A e)).prod a b := by
  classical
  have hR (p : MvPolynomial V F) :
      triPlug e (rename (Sum.inl : V → V ⊕ Fin r) p) = p := by
    induction p using MvPolynomial.induction_on <;> simp_all [triPlug]
  have HE (i : Fin r) (s t : S) :
      triPlug e (triFormalFactor A i s t) = triFactor A e i s t := by
    unfold triFormalFactor triFactor
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, hR]
    cases hk : e k <;> simp [triPlug, hk]
  simp only [tri_walk_expansion, map_sum, map_mul, map_prod, HE]
  all_goals
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : triLast a p = b <;> simp [h]

theorem tri_formal_two_det {V F : Type} [CommRing F] [CharP F 2] {r : ℕ}
    (A : Fin r → Fin r → Matrix (Fin 2) (Fin 2) (MvPolynomial V F))
    (hA : ∀ i k, A i k 1 0 = 0) :
    (∑ e : Fin r → Bool, triPlug e ((List.ofFn (triFormalFactor A)).prod 0 1)) =
      ∑ j, (triTransitionMatrix A j).det := by
  simp_rw [tri_formal_eval]
  exact tri_two_det A hA

private def triGate {V F : Type} [CommSemiring F] (l : ℕ → MvPolynomial V F) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : F, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem triGate_at {V F : Type} [CommSemiring F] {l L : ℕ → MvPolynomial V F}
    {k : ℕ} (h : triGate l k) (t : ℕ → ℕ) (ht : StrictMono t)
    (he : ∀ i ≤ k, L (t i) = l i) : triGate L (t k) := by
  rcases h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl ⟨v, (he k le_rfl).trans hv⟩
  · exact Or.inr (Or.inl ⟨c, (he k le_rfl).trans hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t i, ht hi, t j, ht hj, by
      rw [he k le_rfl, he i hi.le, he j hj.le, ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t i, ht hi, t j, ht hj, by
      rw [he k le_rfl, he i hi.le, he j hj.le, hm]⟩))

theorem tri_computes_mono {V F : Type} [CommSemiring F] {f : MvPolynomial V F} {s t : ℕ}
    (hf : Computes f s) (hst : s ≤ t) : Computes f t := by
  obtain ⟨l, hl, k, hk, ho⟩ := hf
  let L (i : ℕ) := if i < s then l i else C 0
  refine ⟨L, ?_, k, hk.trans_le hst, by simpa [L, hk] using ho⟩
  intro j _
  by_cases hj : j < s
  · exact triGate_at (hl j hj) id (fun _ _ h => h) (fun i hi => by simp [L, hi.trans_lt hj])
  · exact Or.inr (Or.inl ⟨0, by simp [L, hj]⟩)

theorem tri_computes_add {V F : Type} [CommSemiring F] {f g : MvPolynomial V F} {s t : ℕ}
    (hf : Computes f s) (hg : Computes g t) : Computes (f + g) (s + t + 1) := by
  obtain ⟨l, hl, i, hi, ho⟩ := hf
  obtain ⟨m, hm, j, hj, hp⟩ := hg
  let L (k : ℕ) := if k < s then l k else if k < s + t then m (k-s) else f + g
  have h1 (k : ℕ) (hk : k < s) : L k = l k := by simp [L, hk]
  have h2 (k : ℕ) (hk : k < t) : L (s + k) = m k := by
    simp [L, Nat.not_lt_of_ge (Nat.le_add_right s k), Nat.add_lt_add_left hk s]
  have ho' : L (s+t) = f + g := by simp [L, Nat.not_lt_of_ge (Nat.le_add_right s t)]
  refine ⟨L, ?_, s+t, by omega, ho'⟩
  intro k hk
  by_cases hk1 : k < s
  · exact triGate_at (hl k hk1) id (fun _ _ h => h) (fun i hi => h1 i (hi.trans_lt hk1))
  by_cases hk2 : k < s + t
  · have hk' : s + (k-s) = k := by omega
    rw [← hk']
    exact triGate_at (hm (k-s) (by omega)) (fun d => s+d)
      (fun _ _ h => Nat.add_lt_add_left h s) (fun d hd => h2 d (by omega))
  · have hk' : k = s+t := by omega
    subst k
    exact Or.inr (Or.inr (Or.inl ⟨i, by omega, s+j, by omega, by rw [ho', h1 i hi, h2 j hj, ho, hp]⟩))

theorem tri_computes_finset_sum {V F I : Type} [CommSemiring F] (u : Finset I)
    (g : I → MvPolynomial V F) (D : ℕ) (h : ∀ i ∈ u, Computes (g i) D) :
    Computes (∑ i ∈ u, g i) (1 + u.card * (D+1)) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
    exact ⟨fun _ => C 0, fun _ _ => Or.inr (Or.inl ⟨0, rfl⟩), 0, by decide, by simp⟩
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h' := tri_computes_add (h i (Finset.mem_insert_self i u))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    convert h' using 1 <;> ring

theorem tri_formal_few_computes {S V F : Type} [Fintype S] [DecidableEq S]
    [CommRing F] [CharP F 2] {r : ℕ}
    (A : Fin r → Fin r → Matrix S S (MvPolynomial V F)) (a b : S) (K D : ℕ)
    (hK : ∀ p : Fin r → S, triLast a p = b → K < (triChanges a p).card →
      ∃ i, ∀ k, A i k (triSrc a p i) (p i) = 0)
    (hD : ∀ p ∈ triPaths r a b K, Computes (triPathMatrix A a p).det D) :
    Computes (∑ e : Fin r → Bool, triPlug e ((List.ofFn (triFormalFactor A)).prod a b))
      (1 + (r * Fintype.card S + 1) ^ K * (D + 1)) := by
  classical
  simp_rw [tri_formal_eval]
  rw [tri_walk_contract_few A a b K hK]
  exact tri_computes_mono (tri_computes_finset_sum _ _ _ hD)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (tri_paths_bound a b K)) _)



end Problem
