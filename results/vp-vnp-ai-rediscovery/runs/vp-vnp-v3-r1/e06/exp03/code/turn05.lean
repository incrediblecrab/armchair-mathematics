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

abbrev TriTable (n m : ℕ) := Fin m → Fin 3 → Fin n × Bool

def triLit {n : ℕ} (e : Fin n → Bool) (l : Fin n × Bool) : Bool :=
  if l.2 then e l.1 else !(e l.1)

def triAccept {n m : ℕ} (L : TriTable n m) (s : Fin m → Bool)
    (e : Fin n → Bool) : Bool :=
  decide (∀ j, s j = true → ∃ k, triLit e (L j k) = true)

def triFalseFactor {A : Type} [CommRing A] {n : ℕ}
    (y : Fin n → A) (l : Fin n × Bool) : A :=
  if l.2 then 1 - y l.1 else y l.1

def triCore {A : Type} [CommRing A] {n m : ℕ} (L : TriTable n m)
    (x : Fin m → A) (z y : Fin n → A) : A :=
  (∏ j, (1 - x j * ∏ k, triFalseFactor y (L j k))) *
    ∏ i, (1 + y i * (z i - 1))

theorem triFalseFactor_bits {A : Type} [CommRing A] {n : ℕ}
    (e : Fin n → Bool) (l : Fin n × Bool) :
    triFalseFactor (fun i => if e i then (1 : A) else 0) l =
      if triLit e l then 0 else 1 := by
  obtain ⟨i, b⟩ := l
  cases b <;> cases h : e i <;> simp [triFalseFactor, triLit, h]

theorem tri_prod_test {A I : Type} [CommRing A] [Fintype I]
    (p : I → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : A) else 0) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem triCore_bits {A : Type} [CommRing A] {n m : ℕ} (L : TriTable n m)
    (s : Fin m → Bool) (e : Fin n → Bool) (z : Fin n → A) :
    triCore L (fun j => if s j then 1 else 0) z (fun i => if e i then 1 else 0) =
      (if triAccept L s e then 1 else 0) * ∏ i, (if e i then z i else 1) := by
  classical
  have hc (j : Fin m) :
      1 - (if s j then (1 : A) else 0) *
          (∏ k, triFalseFactor (fun i => if e i then (1 : A) else 0) (L j k)) =
        if s j = true → ∃ k, triLit e (L j k) = true then 1 else 0 := by
    by_cases h : ∃ k, triLit e (L j k) = true
    · obtain ⟨k, hk⟩ := h
      have hz : (∏ k, triFalseFactor (fun i => if e i then (1 : A) else 0) (L j k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [triFalseFactor_bits, hk])
      simp [hz, show ∃ k, triLit e (L j k) = true from ⟨k, hk⟩]
    · have hnot (k : Fin 3) : triLit e (L j k) ≠ true := fun hk => h ⟨k, hk⟩
      cases hs : s j <;> simp [triFalseFactor_bits, hnot, hs, h]
  have ht (i : Fin n) :
      1 + (if e i then (1 : A) else 0) * (z i - 1) = if e i then z i else 1 := by
    cases e i <;> simp <;> ring
  calc
    _ = (∏ j, if s j = true → ∃ k, triLit e (L j k) = true then (1 : A) else 0) *
        ∏ i, (if e i then z i else 1) :=
      congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => hc j)
        (Finset.prod_congr rfl fun i _ => ht i)
    _ = _ := by
      rw [tri_prod_test]
      by_cases h : ∀ j, s j = true → ∃ k, triLit e (L j k) = true <;>
        simp [triAccept, h]

theorem triFalseFactor_map {A B H : Type} [CommRing A] [CommRing B]
    [FunLike H A B] [RingHomClass H A B] (φ : H) {n : ℕ}
    (y : Fin n → A) (l : Fin n × Bool) :
    φ (triFalseFactor y l) = triFalseFactor (fun i => φ (y i)) l := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [triFalseFactor]

theorem triCore_map {A B H : Type} [CommRing A] [CommRing B]
    [FunLike H A B] [RingHomClass H A B] (φ : H) {n m : ℕ} (L : TriTable n m)
    (x : Fin m → A) (z y : Fin n → A) :
    φ (triCore L x z y) =
      triCore L (fun j => φ (x j)) (fun i => φ (z i)) (fun i => φ (y i)) := by
  simp only [triCore, map_mul, map_prod, map_sub, map_one, map_add, triFalseFactor_map]

noncomputable def triVerifier {F : Type} [Field F] {n m : ℕ} (L : TriTable n m) :
    MvPolynomial ((Fin m ⊕ Fin n) ⊕ Fin n) F :=
  triCore L (fun j => X (.inl (.inl j))) (fun i => X (.inl (.inr i)))
    (fun i => X (.inr i))

noncomputable def triSum {F : Type} [Field F] {n m : ℕ} (L : TriTable n m) :
    MvPolynomial (Fin m ⊕ Fin n) F :=
  ∑ e : Fin n → Bool, aeval (Sum.elim X (fun i => if e i then 1 else 0))
    (triVerifier (F := F) L)

theorem triSum_specialize {F A : Type} [Field F] [CommRing A] [Algebra F A]
    {n m : ℕ} (L : TriTable n m) (s : Fin m → Bool) (z : Fin n → A) :
    aeval (Sum.elim (fun j => if s j then (1 : A) else 0) z) (triSum (F := F) L) =
      ∑ e : Fin n → Bool,
        (if triAccept L s e then 1 else 0) * ∏ i, (if e i then z i else 1) := by
  classical
  have hb (b : Bool) :
      aeval (Sum.elim (fun j => if s j then (1 : A) else 0) z)
          (if b then (1 : MvPolynomial (Fin m ⊕ Fin n) F) else 0) =
        (if b then 1 else 0) := by
    cases b <;> simp
  rw [triSum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← triCore_bits]
  simp [triVerifier, triCore_map, hb]

noncomputable def triExp {n : ℕ} (e : Fin n → Bool) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single i (if e i then 1 else 0)

theorem triExp_apply {n : ℕ} (e : Fin n → Bool) (i : Fin n) :
    triExp e i = if e i then 1 else 0 := by
  classical
  simp [triExp, Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem triExp_injective {n : ℕ} : Function.Injective (triExp (n := n)) := by
  intro e f h
  funext i
  have hi := congrArg (fun d : Fin n →₀ ℕ => d i) h
  change triExp e i = triExp f i at hi
  rw [triExp_apply, triExp_apply] at hi
  cases he : e i <;> cases hf : f i <;> simp_all

theorem triTag_monomial {F : Type} [Field F] {n : ℕ} (e : Fin n → Bool) :
    (∏ i, if e i then (X i : MvPolynomial (Fin n) F) else 1) =
      monomial (triExp e) 1 := by
  classical
  have hb (i : Fin n) :
      (if e i then (X i : MvPolynomial (Fin n) F) else 1) =
        monomial (Finsupp.single i (if e i then 1 else 0)) 1 := by
    cases e i <;> simp [MvPolynomial.X] <;> rfl
  have ht (t : Finset (Fin n)) :
      (∏ i ∈ t, if e i then (X i : MvPolynomial (Fin n) F) else 1) =
        monomial (∑ i ∈ t, Finsupp.single i (if e i then 1 else 0)) 1 := by
    induction t using Finset.induction_on with
    | empty => simp <;> rfl
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, hb i, MvPolynomial.monomial_mul] <;>
        simp
  exact ht Finset.univ

theorem triSum_selector_coeff {F : Type} [Field F] {n m : ℕ} (L : TriTable n m)
    (s : Fin m → Bool) (e : Fin n → Bool) :
    (aeval (Sum.elim (fun j => if s j then (1 : MvPolynomial (Fin n) F) else 0) X)
      (triSum (F := F) L)).coeff (triExp e) = (if triAccept L s e then 1 else 0) := by
  classical
  rw [triSum_specialize, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · rw [triTag_monomial]
    cases triAccept L s e <;> simp
  · intro f _ hfe
    have h : triExp f ≠ triExp e := fun heq => hfe (triExp_injective heq)
    rw [triTag_monomial]
    cases triAccept L s f <;> simp [MvPolynomial.coeff_monomial, h, Ne.symm h]
  · simp

noncomputable def tagWeight {K : Type} [CommSemiring K] {n : ℕ}
    (z : Fin n → K) (e : Fin n → Bool) : K :=
  ∏ i, if e i then z i else 1

noncomputable def tagValue {K : Type} [CommSemiring K] {n : ℕ}
    (c : (Fin n → Bool) → K) (z : Fin n → K) : K :=
  ∑ e, c e * tagWeight z e

def tagConsBits (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun e := (e 0, fun j => e j.succ)
  left_inv := by rintro ⟨b, t⟩; rfl
  right_inv := by
    intro e
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

theorem tagWeight_cons {K : Type} [CommSemiring K] {n : ℕ}
    (x : K) (z : Fin n → K) (b : Bool) (e : Fin n → Bool) :
    tagWeight (Fin.cons x z) (Fin.cons b e) =
      (if b then x else 1) * tagWeight z e := by
  simp [tagWeight, Fin.prod_univ_succ]

theorem tagValue_cons {K : Type} [CommSemiring K] {n : ℕ}
    (c : (Fin (n + 1) → Bool) → K) (x : K) (z : Fin n → K) :
    tagValue c (Fin.cons x z) =
      tagValue (fun e => c (Fin.cons false e) + x * c (Fin.cons true e)) z := by
  classical
  unfold tagValue
  calc
    _ = ∑ p : Bool × (Fin n → Bool),
        c (Fin.cons p.1 p.2) * tagWeight (Fin.cons x z) (Fin.cons p.1 p.2) :=
      ((tagConsBits n).sum_comp
        (fun e => c e * tagWeight (Fin.cons x z) e)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [tagWeight_cons, Bool.false_eq_true, if_false, if_true, one_mul]
      ring

theorem tag_common_pivot {K I T : Type} [Field K] [Fintype K] [Fintype I]
    (a b : I → T → K) (hcard : Fintype.card I < Fintype.card K)
    (h : ∀ i, ∃ t, a i t ≠ 0 ∨ b i t ≠ 0) :
    ∃ x : K, ∀ i, ∃ t, a i t + x * b i t ≠ 0 := by
  classical
  choose t ht using h
  let bad (i : I) := -(a i (t i)) / b i (t i)
  have hns : ¬ Function.Surjective bad := fun hs =>
    (Nat.not_le_of_lt hcard) (Fintype.card_le_of_surjective bad hs)
  obtain ⟨x, hx⟩ := Classical.not_forall.mp
    (show ¬ ∀ x, ∃ i, bad i = x from hns)
  refine ⟨x, fun i => ⟨t i, ?_⟩⟩
  intro he
  by_cases hb : b i (t i) = 0
  · have ha : a i (t i) = 0 := by simpa [hb] using he
    exact (ht i).elim (fun hh => hh ha) (fun hh => hh hb)
  · apply hx
    refine ⟨i, (div_eq_iff hb).2 ?_⟩
    linear_combination -he

theorem tag_common_eval {K I : Type} [Field K] [Fintype K] [Fintype I]
    (hcard : Fintype.card I < Fintype.card K) (n : ℕ)
    (c : I → (Fin n → Bool) → K) (hc : ∀ i, ∃ e, c i e ≠ 0) :
    ∃ z : Fin n → K, ∀ i, tagValue (c i) z ≠ 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => ?_⟩
    obtain ⟨e, he⟩ := hc i
    have hall (t : Fin 0 → Bool) : c i t ≠ 0 := (Subsingleton.elim e t) ▸ he
    simp [tagValue, tagWeight]
    exact hall _
  | succ n ih =>
    let a (i : I) (e : Fin n → Bool) := c i (Fin.cons false e)
    let b (i : I) (e : Fin n → Bool) := c i (Fin.cons true e)
    have hh : ∀ i, ∃ t, a i t ≠ 0 ∨ b i t ≠ 0 := by
      intro i
      obtain ⟨e, he⟩ := hc i
      obtain ⟨⟨v, t⟩, rfl⟩ := (tagConsBits n).surjective e
      refine ⟨t, ?_⟩
      cases v with
      | false => exact Or.inl he
      | true => exact Or.inr he
    obtain ⟨x, hx⟩ := tag_common_pivot a b hcard hh
    obtain ⟨z, hz⟩ := ih (fun i e => a i e + x * b i e) hx
    refine ⟨Fin.cons x z, fun i => ?_⟩
    rw [tagValue_cons]
    exact hz i

theorem tag_detect_all {K I : Type} [Field K] [Fintype K] [Fintype I]
    (hcard : Fintype.card I < Fintype.card K) (n : ℕ)
    (accept : I → (Fin n → Bool) → Bool) :
    ∃ z : Fin n → K, ∀ i,
      tagValue (fun e => if accept i e then (1 : K) else 0) z ≠ 0 ↔
        ∃ e, accept i e = true := by
  classical
  let J := {i : I // ∃ e, accept i e = true}
  have hj : Fintype.card J ≤ Fintype.card I :=
    Fintype.card_le_of_injective (fun i : J => i.val) Subtype.val_injective
  let c (i : I) (e : Fin n → Bool) : K := if accept i e then 1 else 0
  have hc (i : J) : ∃ e, c i.val e ≠ 0 := by
    obtain ⟨e, he⟩ := i.property
    exact ⟨e, by simp [c, he]⟩
  obtain ⟨z, hz⟩ := tag_common_eval (lt_of_le_of_lt hj hcard) n (fun i : J => c i.val) hc
  refine ⟨z, fun i => ?_⟩
  by_cases h : ∃ e, accept i e = true
  · exact ⟨fun _ => h, fun _ => hz ⟨i, h⟩⟩
  · have h0 (e : Fin n → Bool) : accept i e = false := by
      cases he : accept i e with
      | false => rfl
      | true => exact (h ⟨e, he⟩).elim
    simp [tagValue, h0]

theorem triSum_detector {F K : Type} [Field F] [Field K] [Fintype K] [Algebra F K]
    {n m : ℕ} (L : TriTable n m) (hcard : 2 ^ m < Fintype.card K) :
    ∃ z : Fin n → K, ∀ s : Fin m → Bool,
      aeval (Sum.elim (fun j => if s j then (1 : K) else 0) z) (triSum (F := F) L) ≠ 0 ↔
        ∃ e, ∀ j, s j = true → ∃ k, triLit e (L j k) = true := by
  have hcard' : Fintype.card (Fin m → Bool) < Fintype.card K := by simpa using hcard
  obtain ⟨z, hz⟩ := tag_detect_all hcard' n (triAccept L)
  refine ⟨z, fun s => ?_⟩
  rw [triSum_specialize]
  simpa only [tagValue, tagWeight, triAccept, decide_eq_true_eq] using hz s



end Problem
