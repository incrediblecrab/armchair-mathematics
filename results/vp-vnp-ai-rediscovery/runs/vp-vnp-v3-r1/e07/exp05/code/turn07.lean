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

namespace BlockCircuit

variable {B V R : Type} [DecidableEq B] [CommSemiring R]

noncomputable def mask (S : Finset B) : B →₀ ℕ :=
  Finsupp.indicator S (fun _ _ => 1)

theorem mask_apply (S : Finset B) (i : B) : mask S i = if i ∈ S then 1 else 0 := by
  by_cases h : i ∈ S
  · simp [mask, Finsupp.indicator_of_mem h, h]
  · simp [mask, Finsupp.indicator_of_notMem h, h]

@[simp] theorem mask_support (S : Finset B) : (mask S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff, mask_apply]

theorem mask_inj : Function.Injective (mask (B := B)) := by
  intro S T h
  simpa using congrArg Finsupp.support h

theorem mask_empty : mask (∅ : Finset B) = 0 := by
  ext i
  simp [mask_apply]

theorem mask_single (i : B) : mask {i} = Finsupp.single i 1 := by
  ext j
  simp [mask_apply, Finsupp.single_apply, eq_comm]

theorem mask_split {S A : Finset B} (h : A ⊆ S) :
    mask A + mask (S \ A) = mask S := by
  ext i
  by_cases ha : i ∈ A
  · simp [Finsupp.add_apply, mask_apply, ha, h ha]
  · by_cases hs : i ∈ S <;> simp [Finsupp.add_apply, mask_apply, hs, ha]

theorem mask_unsplit (S : Finset B) (z : (B →₀ ℕ) × (B →₀ ℕ))
    (hz : z.1 + z.2 = mask S) :
    z.1.support ⊆ S ∧ (mask z.1.support, mask (S \ z.1.support)) = z := by
  obtain ⟨d,e⟩ := z
  change d + e = mask S at hz
  have hb (i : B) : d i + e i = if i ∈ S then 1 else 0 := by
    simpa only [Finsupp.add_apply, mask_apply] using congrArg (fun t : B →₀ ℕ => t i) hz
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · change d.support ⊆ S
    intro i hi
    have hne : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    by_contra hn
    have hzero : d i + e i = 0 := by simpa only [hn, ite_false] using hb i
    exact hne (by omega)
  · change mask d.support = d
    ext i
    have hh := hb i
    rw [mask_apply]
    by_cases hs : i ∈ S <;> by_cases hd : d i = 0 <;>
      simp [Finsupp.mem_support_iff, hs, hd] at hh ⊢ <;> omega
  · change mask (S \ d.support) = e
    ext i
    have hh := hb i
    rw [mask_apply]
    by_cases hs : i ∈ S <;> by_cases hd : d i = 0 <;>
      simp [Finsupp.mem_support_iff, hs, hd] at hh ⊢ <;> omega

theorem coeff_mask_mul {T : Type} [CommSemiring T] (p q : MvPolynomial B T) (S : Finset B) :
    (p*q).coeff (mask S) = ∑ A ∈ S.powerset, p.coeff (mask A) * q.coeff (mask (S \ A)) := by
  rw [MvPolynomial.coeff_mul]
  symm
  apply Finset.sum_bij' (fun A _ => (mask A, mask (S \ A))) (fun z _ => z.1.support)
  · intro A h
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (mask_split (Finset.mem_powerset.mp h))
  · intro z h
    exact Finset.mem_powerset.mpr (mask_unsplit S z (Finset.HasAntidiagonal.mem_antidiagonal.mp h)).1
  · intro A _
    exact mask_support A
  · intro z h
    exact (mask_unsplit S z (Finset.HasAntidiagonal.mem_antidiagonal.mp h)).2
  · intro A _
    rfl

noncomputable def marked (b : V → B) :
    MvPolynomial V R →+* MvPolynomial B (MvPolynomial V R) :=
  eval₂Hom (C.comp (C : R →+* MvPolynomial V R)) (fun v => C (X v) * X (b v))

noncomputable def part (b : V → B) (p : MvPolynomial V R) (S : Finset B) : MvPolynomial V R :=
  (marked b p).coeff (mask S)

theorem marked_X (b : V → B) (v : V) :
    marked b (X v : MvPolynomial V R) = C (X v) * X (b v) := by simp [marked]

theorem marked_C (b : V → B) (c : R) :
    marked b (C c) = C (C c) := by simp [marked]

theorem part_X (b : V → B) (v : V) (S : Finset B) :
    part b (X v : MvPolynomial V R) S = if S = {b v} then X v else 0 := by
  rw [part, marked_X, coeff_C_mul, coeff_X, ← mask_single]
  by_cases hs : S = {b v}
  · subst S
    simp
  · have hn : mask {b v} ≠ mask S := fun he => hs (mask_inj he).symm
    simp [hs, hn]

theorem part_C (b : V → B) (c : R) (S : Finset B) :
    part b (C c) S = if S = ∅ then C c else 0 := by
  rw [part, marked_C, coeff_C]
  have h : (0 : B →₀ ℕ) = mask S ↔ S = ∅ := by
    rw [← mask_empty, mask_inj.eq_iff, eq_comm]
  simp only [h]

theorem part_add (b : V → B) (p q : MvPolynomial V R) (S : Finset B) :
    part b (p+q) S = part b p S + part b q S := by simp [part]

theorem part_mul (b : V → B) (p q : MvPolynomial V R) (S : Finset B) :
    part b (p*q) S = ∑ A ∈ S.powerset, part b p A * part b q (S \ A) := by
  simpa only [part, map_mul] using coeff_mask_mul (marked b p) (marked b q) S

def Rows (b : V → B) (s : ℕ) (g : ℕ → Finset B → MvPolynomial V R) : Prop :=
  ∀ t < s, (∃ v, ∀ S, g t S = if S = {b v} then X v else 0) ∨
    (∃ c, ∀ S, g t S = if S = ∅ then C c else 0) ∨
    (∃ i < t, ∃ j < t, ∀ S, g t S = g i S + g j S) ∨
    (∃ i < t, ∃ j < t, ∀ S, g t S = ∑ A ∈ S.powerset, g i A * g j (S \ A))

set_option maxHeartbeats 1000000 in
theorem rows_of_computes (b : V → B) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    ∃ g, Rows b s g ∧ ∃ t < s, ∀ S, g t S = part b p S := by
  obtain ⟨l, hl, t, ht, he⟩ := h
  refine ⟨fun i => part b (l i), ?_, t, ht, ?_⟩
  · intro k hk
    rcases hl k hk with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨i,hi,j,hj,ha⟩ | ⟨i,hi,j,hj,hm⟩
    · refine Or.inl ⟨v, fun S => ?_⟩
      change part b (l k) S = _
      rw [hv, part_X]
    · refine Or.inr (Or.inl ⟨c, fun S => ?_⟩)
      change part b (l k) S = _
      rw [hc, part_C]
    · refine Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj, fun S => ?_⟩))
      change part b (l k) S = _
      rw [ha, part_add]
    · refine Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj, fun S => ?_⟩))
      change part b (l k) S = _
      rw [hm, part_mul]
  · intro S
    change part b (l t) S = _
    rw [he]

abbrev Item (B V R : Type) [CommSemiring R] := Finset B × MvPolynomial V R

inductive Good (b : V → B) : List (Item B V R) → Prop where
  | nil : Good b []
  | var {L} (h : Good b L) (v : V) : Good b (({b v}, X v) :: L)
  | con {L} (h : Good b L) (c : R) : Good b ((∅, C c) :: L)
  | zero {L} (h : Good b L) (S : Finset B) : Good b ((S, 0) :: L)
  | plus {L S p q} (h : Good b L) (hp : (S,p) ∈ L) (hq : (S,q) ∈ L) :
      Good b ((S, p + q) :: L)
  | times {L A D p q} (h : Good b L) (hd : Disjoint A D) (hp : (A,p) ∈ L) (hq : (D,q) ∈ L) :
      Good b ((A ∪ D, p * q) :: L)

def Grow (b : V → B) (L : List (Item B V R)) (budget : ℕ)
    (Q : List (Item B V R) → Prop) : Prop :=
  ∃ M, Good b M ∧ L ⊆ M ∧ M.length ≤ L.length + budget ∧ Q M

theorem put {b : V → B} {L : List (Item B V R)} {x : Item B V R} {n : ℕ}
    (h : Good b (x :: L)) (hn : 0 < n) : Grow b L n (fun M => x ∈ M) :=
  ⟨x :: L, h, fun _ hx => List.mem_cons_of_mem _ hx, by simp; omega, by simp⟩

theorem gather {ι : Type} (D : Finset ι) (cost : ι → ℕ) (out : ι → Item B V R)
    {b : V → B} (L : List (Item B V R)) (hl : Good b L)
    (one : ∀ i ∈ D, ∀ M, Good b M → L ⊆ M → Grow b M (cost i) (fun N => out i ∈ N)) :
    Grow b L (∑ i ∈ D, cost i) (fun N => ∀ i ∈ D, out i ∈ N) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨L, hl, by simp, by simp, by simp⟩
  | @insert i D hi ih =>
    obtain ⟨M,hM,hlM,hm,hprev⟩ := ih (fun j hj => one j (Finset.mem_insert_of_mem hj))
    obtain ⟨N,hN,hMN,hn,hnew⟩ := one i (Finset.mem_insert_self _ _) M hM hlM
    refine ⟨N,hN,fun _ hx => hMN (hlM hx),?_,?_⟩
    · rw [Finset.sum_insert hi]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hnew
      · exact hMN (hprev j hj)

theorem convolution {b : V → B} (S : Finset B) (f g : Finset B → MvPolynomial V R)
    (D : Finset (Finset B)) (hD : D ⊆ S.powerset)
    (L : List (Item B V R)) (hl : Good b L)
    (hf : ∀ A, (A,f A) ∈ L) (hg : ∀ A, (A,g A) ∈ L) :
    Grow b L (1 + 2 * D.card) (fun N => (S, ∑ A ∈ D, f A * g (S \ A)) ∈ N) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨(S,0) :: L, .zero hl S, fun _ hx => List.mem_cons_of_mem _ hx, by simp, by simp⟩
  | @insert A D hA ih =>
    obtain ⟨M,hM,hlM,hm,hprev⟩ := ih (fun j hj => hD (Finset.mem_insert_of_mem hj))
    have ha : A ⊆ S := Finset.mem_powerset.mp (hD (Finset.mem_insert_self _ _))
    have hu : A ∪ (S \ A) = S := by
      ext x
      by_cases hx : x ∈ A
      · simp [hx, ha hx]
      · simp [hx]
    have dis : Disjoint A (S \ A) :=
      Finset.disjoint_left.mpr fun _ hx hd => (Finset.mem_sdiff.mp hd).2 hx
    let q := f A * g (S \ A)
    let m := ∑ T ∈ D, f T * g (S \ T)
    have hP : Good b ((S,q) :: M) := by
      simpa only [hu] using Good.times hM dis (hlM (hf A)) (hlM (hg (S \ A)))
    have hQ : Good b ((S,q+m) :: (S,q) :: M) :=
      Good.plus hP (by simp) (List.mem_cons_of_mem _ hprev)
    refine ⟨_,hQ,fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hlM hx)),?_,?_⟩
    · simp [hA]
      omega
    · rw [Finset.sum_insert hA]
      exact List.mem_cons_self

theorem row_pair_count [Fintype B] :
    (∑ S ∈ (Finset.univ : Finset B).powerset, 2 ^ S.card) = 3 ^ Fintype.card B := by
  simpa using Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (Finset.univ : Finset B)

theorem compile_rows [Fintype B] {b : V → B} {s : ℕ} {g : ℕ → Finset B → MvPolynomial V R}
    (h : Rows b s g) :
    ∃ L, Good b L ∧ L.length ≤ s * (3 * 3 ^ Fintype.card B) ∧
      ∀ i < s, ∀ S, (S, g i S) ∈ L := by
  classical
  induction s with
  | zero => exact ⟨[], .nil, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨L,hl,hlen,hold⟩ := ih (fun i hi => h i (by omega))
    let D := (Finset.univ : Finset B).powerset
    have one (S : Finset B) (_ : S ∈ D) (M : List (Item B V R)) (hM : Good b M) (hLM : L ⊆ M) :
        Grow b M (3 * 2 ^ S.card) (fun N => (S, g s S) ∈ N) := by
      have hp : 0 < (2 : ℕ) ^ S.card := pow_pos (by decide) _
      rcases h s (by omega) with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨i,hi,j,hj,ha⟩ | ⟨i,hi,j,hj,hm⟩
      · rw [hv S]
        split_ifs with he
        · subst S; exact put (.var hM v) (by omega)
        · exact put (.zero hM S) (by omega)
      · rw [hc S]
        split_ifs with he
        · subst S; exact put (.con hM c) (by omega)
        · exact put (.zero hM S) (by omega)
      · rw [ha S]
        exact put (.plus hM (hLM (hold i hi S)) (hLM (hold j hj S))) (by omega)
      · rw [hm S]
        obtain ⟨N,hN,hMN,hc,hv⟩ :=
          convolution S (g i) (g j) S.powerset (by rfl) M hM
            (fun A => hLM (hold i hi A)) (fun A => hLM (hold j hj A))
        refine ⟨N,hN,hMN,?_,hv⟩
        rw [Finset.card_powerset] at hc
        omega
    obtain ⟨N,hN,hLN,hc,hnew⟩ :=
      gather D (fun S => 3 * 2 ^ S.card) (fun S => (S,g s S)) L hl one
    have hc' : N.length ≤ L.length + 3 * 3 ^ Fintype.card B := by
      simpa only [D, ← Finset.mul_sum, row_pair_count] using hc
    refine ⟨N,hN,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro i hi S
      by_cases he : i = s
      · subst i
        exact hnew S (Finset.mem_powerset.mpr (Finset.subset_univ _))
      · exact hLN (hold i (by omega) S)

theorem parts_of_computes [Fintype B] (b : V → B) {p : MvPolynomial V R} {s : ℕ}
    (hp : Computes p s) :
    ∃ L, Good b L ∧ L.length ≤ s * (3 * 3 ^ Fintype.card B) ∧ ∀ S, (S,part b p S) ∈ L := by
  obtain ⟨g,hg,t,ht,hout⟩ := rows_of_computes b hp
  obtain ⟨L,hL,hsize,hm⟩ := compile_rows hg
  exact ⟨L,hL,hsize,fun S => hout S ▸ hm t ht S⟩

theorem setmultilinear_of_computes [Fintype B] (b : V → B) {p : MvPolynomial V R} {s : ℕ}
    (hp : Computes p s) (hfull : marked b p = monomial (mask Finset.univ) p) :
    ∃ L, Good b L ∧ L.length ≤ s * (3 * 3 ^ Fintype.card B) ∧ (Finset.univ,p) ∈ L := by
  obtain ⟨L,hL,hsize,hm⟩ := parts_of_computes b hp
  refine ⟨L,hL,hsize,?_⟩
  simpa [part, hfull, MvPolynomial.coeff_monomial] using hm Finset.univ

private def Gate (l : ℕ → MvPolynomial V R) (k : ℕ) (q : MvPolynomial V R) : Prop :=
  (∃ v, q = X v) ∨ (∃ c, q = C c) ∨
    (∃ i < k, ∃ j < k, q = l i + l j) ∨ (∃ i < k, ∃ j < k, q = l i * l j)

private theorem regate {l m : ℕ → MvPolynomial V R} {k : ℕ} {q : MvPolynomial V R}
    (h : ∀ i < k, m i = l i) (hg : Gate l k q) : Gate m k q := by
  rcases hg with hv | hc | ⟨i,hi,j,hj,ha⟩ | ⟨i,hi,j,hj,hm⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,by simpa only [h i hi, h j hj] using ha⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,by simpa only [h i hi, h j hj] using hm⟩))

private def Reach (L : List (Item B V R)) (l : ℕ → MvPolynomial V R) : Prop :=
  ∀ x ∈ L, ∃ i < L.length, l i = x.2

private def Trace (L : List (Item B V R)) : Prop :=
  ∃ l, (∀ i < L.length, Gate l i (l i)) ∧ Reach L l

private theorem trace_cons {L : List (Item B V R)} {x : Item B V R} (ht : Trace L)
    (hc : ∀ l, Reach L l → Gate l L.length x.2) : Trace (x :: L) := by
  obtain ⟨l,hg,hr⟩ := ht
  let m := fun i => if i = L.length then x.2 else l i
  have he (i) (hi : i < L.length) : m i = l i := by simp [m, ne_of_lt hi]
  have hx : m L.length = x.2 := by simp [m]
  refine ⟨m,?_,?_⟩
  · intro i hi
    rw [List.length_cons] at hi
    by_cases hh : i = L.length
    · subst i
      rw [hx]
      exact regate he (hc l hr)
    · have hlt : i < L.length := by omega
      rw [he i hlt]
      exact regate (fun j hj => he j (hj.trans hlt)) (hg i hlt)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨L.length,by simp,hx⟩
    · obtain ⟨i,hi,hi'⟩ := hr y hy
      exact ⟨i,by simp only [List.length_cons]; omega,(he i hi).trans hi'⟩

private theorem good_trace {b : V → B} {L : List (Item B V R)} (hl : Good b L) : Trace L := by
  induction hl with
  | nil => exact ⟨fun _ => 0,by simp,by simp [Reach]⟩
  | var h v ih => exact trace_cons ih fun _ _ => Or.inl ⟨v,rfl⟩
  | con h c ih => exact trace_cons ih fun _ _ => Or.inr (Or.inl ⟨c,rfl⟩)
  | zero h S ih => exact trace_cons ih fun _ _ => Or.inr (Or.inl ⟨0,by simp⟩)
  | plus h hp hq ih =>
    apply trace_cons ih
    intro l hr
    obtain ⟨i,hi,he⟩ := hr _ hp
    obtain ⟨j,hj,hf⟩ := hr _ hq
    exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,by rw [he,hf]⟩))
  | times h hd hp hq ih =>
    apply trace_cons ih
    intro l hr
    obtain ⟨i,hi,he⟩ := hr _ hp
    obtain ⟨j,hj,hf⟩ := hr _ hq
    exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,by rw [he,hf]⟩))

theorem Good.computes {b : V → B} {L : List (Item B V R)} (hl : Good b L)
    {S : Finset B} {p : MvPolynomial V R} (hp : (S,p) ∈ L) : Computes p L.length := by
  obtain ⟨l,hg,hr⟩ := good_trace hl
  exact ⟨l,hg,hr _ hp⟩

end BlockCircuit

inductive CutSlice (I F : Type) where
  | x (a : I → F) (b : I → I → F)
  | y (a : I → F) (b : I → I → F)
  | z (a : I → F) (b : I → I → F)

namespace CutSlice
variable {I F : Type} [Field F]

def val : CutSlice I F → I → I → I → F
  | .x a b, i, j, k => a i * b j k
  | .y a b, i, j, k => a j * b k i
  | .z a b, i, j, k => a k * b i j

def rot : CutSlice I F → CutSlice I F
  | .x a b => .z a b
  | .y a b => .x a b
  | .z a b => .y a b

theorem val_rot (t : CutSlice I F) (i j k : I) :
    t.rot.val i j k = t.val k i j := by cases t <;> rfl

def peel {J : Type} (u : J → I) (p : I) (c : J → F) : CutSlice I F → CutSlice J F
  | .x a b => .x (fun i => a (u i) - c i * a p) (fun j k => b (u j) (u k))
  | .y a b => .y (fun j => a (u j)) (fun k i => b (u k) (u i) - c i * b (u k) p)
  | .z a b => .z (fun k => a (u k)) (fun i j => b (u i) (u j) - c i * b p (u j))

theorem val_peel {J : Type} (u : J → I) (p : I) (c : J → F) (t : CutSlice I F) (i j k : J) :
    (peel u p c t).val i j k = t.val (u i) (u j) (u k) - c i * t.val p (u j) (u k) := by
  cases t <;> simp only [peel, val] <;> ring

def tot (ts : List (CutSlice I F)) (i j k : I) : F :=
  (ts.map (fun t => t.val i j k)).sum

theorem tot_rot (ts : List (CutSlice I F)) (i j k : I) :
    tot (ts.map rot) i j k = tot ts k i j := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [tot, val_rot] using congrArg (t.val k i j + ·) ih

theorem tot_peel {J : Type} (u : J → I) (p : I) (c : J → F) (ts : List (CutSlice I F)) (i j k : J) :
    tot (ts.map (peel u p c)) i j k =
      tot ts (u i) (u j) (u k) - c i * tot ts p (u j) (u k) := by
  induction ts with
  | nil => simp [tot]
  | cons t ts ih =>
    change (peel u p c t).val i j k + tot (ts.map _) i j k =
      (t.val _ _ _ + tot ts _ _ _) - c i * (t.val _ _ _ + tot ts _ _ _)
    rw [val_peel, ih]
    ring

def isDiag [DecidableEq I] (ts : List (CutSlice I F)) : Prop :=
  ∀ i j k, tot ts i j k = if i = j ∧ j = k then 1 else 0

theorem isDiag.rotated [DecidableEq I] {ts : List (CutSlice I F)} (h : isDiag ts) :
    isDiag (ts.map rot) := by
  intro i j k
  rw [tot_rot, h]
  have e : (k = i ∧ i = j) ↔ (i = j ∧ j = k) := by
    constructor <;> rintro ⟨h₁,h₂⟩ <;> subst_vars <;> simp
  simp only [e]

theorem discardX {n : ℕ} (a : Fin (n+1) → F) (b : Fin (n+1) → Fin (n+1) → F)
    (ts : List (CutSlice (Fin (n+1)) F)) (h : isDiag (.x a b :: ts)) :
    ∃ us : List (CutSlice (Fin n) F), us.length = ts.length ∧ isDiag us := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, ∀ i, a i / a p * a p = a i := by
    by_cases hn : ∃ p, a p ≠ 0
    · obtain ⟨p,hp⟩ := hn
      exact ⟨p, fun i => div_mul_cancel₀ _ hp⟩
    · push Not at hn
      exact ⟨0, fun i => by simp [hn]⟩
  let c := fun i => a (p.succAbove i) / a p
  refine ⟨ts.map (peel p.succAbove p c), by simp, ?_⟩
  intro i j k
  have hh := tot_peel p.succAbove p c (.x a b :: ts) i j k
  rw [h, h] at hh
  have hj : p ≠ p.succAbove j := (Fin.succAbove_ne p j).symm
  simp only [Fin.succAbove_right_inj, hj, false_and, ite_false, mul_zero, sub_zero] at hh
  change (a (p.succAbove i) - c i * a p) * b _ _ + tot (ts.map _) i j k = _ at hh
  simpa only [c, hp, sub_self, zero_mul, zero_add] using hh

theorem diagonal_lower (n : ℕ) (ts : List (CutSlice (Fin n) F)) (h : isDiag ts) :
    n ≤ ts.length := by
  induction n with
  | zero => omega
  | succ n ih =>
    have step (a : Fin (n+1) → F) (b : Fin (n+1) → Fin (n+1) → F)
        (us : List (CutSlice (Fin (n+1)) F)) (hu : isDiag (.x a b :: us)) :
        n ≤ us.length := by
      obtain ⟨vs, hv, hd⟩ := discardX a b us hu
      exact hv ▸ ih vs hd
    cases ts with
    | nil =>
      have hh := h 0 0 0
      simp [tot] at hh
    | cons t ts =>
      apply Nat.succ_le_succ
      cases t with
      | x a b => exact step a b ts h
      | y a b => simpa using step a b (ts.map rot) h.rotated
      | z a b => simpa using step a b ((ts.map rot).map rot) h.rotated.rotated

end CutSlice

inductive PairCut (I F : Type) where
  | ab (a b : I → I → F)
  | ac (a b : I → I → F)
  | ad (a b : I → I → F)

namespace PairCut
variable {I F : Type} [Field F] [Fintype I]

def val : PairCut I F → I → I → I → I → F
  | .ab a b, i,j,k,l => a i j * b k l
  | .ac a b, i,j,k,l => a i k * b j l
  | .ad a b, i,j,k,l => a i l * b j k

def contract : PairCut I F → CutSlice I F
  | .ab a b => .z (fun k => ∑ l, b k l) a
  | .ac a b => .y (fun j => ∑ l, b j l) (fun k i => a i k)
  | .ad a b => .x (fun i => ∑ l, a i l) b

theorem contract_val (t : PairCut I F) (i j k : I) :
    t.contract.val i j k = ∑ l, t.val i j k l := by
  cases t <;> simp only [contract, CutSlice.val, val, Finset.sum_mul] <;>
    apply Finset.sum_congr rfl <;> intros <;> ac_rfl

def tot (ts : List (PairCut I F)) (i j k l : I) : F :=
  (ts.map (fun t => t.val i j k l)).sum

theorem contract_tot (ts : List (PairCut I F)) (i j k : I) :
    CutSlice.tot (ts.map contract) i j k = ∑ l, tot ts i j k l := by
  induction ts with
  | nil => simp [CutSlice.tot, tot]
  | cons t ts ih =>
    change t.contract.val i j k + CutSlice.tot (ts.map _) i j k =
      ∑ l, (t.val i j k l + tot ts i j k l)
    rw [contract_val, ih, Finset.sum_add_distrib]

theorem mixed_diagonal_lower (n : ℕ) (ts : List (PairCut (Fin n) F))
    (h : ∀ i j k l, tot ts i j k l = if (i = j ∧ j = k) ∧ l = k then 1 else 0) :
    n ≤ ts.length := by
  have h3 : CutSlice.isDiag (ts.map contract) := by
    intro i j k
    rw [contract_tot]
    simp_rw [h]
    by_cases he : i = j ∧ j = k <;> simp [he]
  simpa using CutSlice.diagonal_lower n _ h3

def restrictCut {J : Type} (u v w z : J → I) : PairCut I F → PairCut J F
  | .ab a b => .ab (fun i j => a (u i) (v j)) (fun k l => b (w k) (z l))
  | .ac a b => .ac (fun i k => a (u i) (w k)) (fun j l => b (v j) (z l))
  | .ad a b => .ad (fun i l => a (u i) (z l)) (fun j k => b (v j) (w k))

theorem tot_restrict {J : Type} (u v w z : J → I) (ts : List (PairCut I F)) (i j k l : J) :
    tot (ts.map (restrictCut u v w z)) i j k l = tot ts (u i) (v j) (w k) (z l) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (restrictCut u v w z t).val i j k l + tot (ts.map _) i j k l =
      t.val _ _ _ _ + tot ts _ _ _ _
    rw [ih]
    cases t <;> rfl

abbrev Stub := Bool × Bool × Bool

def agrees (a b c d : Stub) : Prop :=
  a.1 = b.1 ∧ a.2.1 = c.1 ∧ a.2.2 = d.1 ∧
  b.2.1 = c.2.1 ∧ b.2.2 = d.2.1 ∧ c.2.2 = d.2.2

instance (a b c d : Stub) : Decidable (agrees a b c d) := by unfold agrees; infer_instance

def red (i : Fin 4) := i.val.testBit 0
def blue (i : Fin 4) := i.val.testBit 1
def v1 (i : Fin 4) : Stub := (red i, blue i, blue i)
def v2 (i : Fin 4) : Stub := (red i, red i, blue i)
def v3 (i : Fin 4) : Stub := (blue i, red i, red i)
def v4 (i : Fin 4) : Stub := (blue i, blue i, red i)

set_option maxRecDepth 8192 in
theorem path_restriction : ∀ i j k l : Fin 4,
    agrees (v1 i) (v2 j) (v3 k) (v4 l) ↔ (i = j ∧ j = k) ∧ l = k := by decide

theorem k4_mixed_lower (ts : List (PairCut Stub F))
    (h : ∀ a b c d, tot ts a b c d = if agrees a b c d then 1 else 0) :
    4 ≤ ts.length := by
  have hd := mixed_diagonal_lower 4 (ts.map (restrictCut v1 v2 v3 v4)) (by
    intro i j k l
    rw [tot_restrict, h]
    by_cases he : (i = j ∧ j = k) ∧ l = k
    · simp only [(path_restriction i j k l).mpr he, he, ite_true]
    · have hn := mt (path_restriction i j k l).mp he
      simp only [hn, he, ite_false])
  simpa using hd

end PairCut



end Problem
