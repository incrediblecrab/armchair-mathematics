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

def Rows (b : V → B) (s : ℕ) (g : ℕ → Finset B → MvPolynomial V R) : Prop :=
  ∀ t < s, (∃ v, ∀ S, g t S = if S = {b v} then X v else 0) ∨
    (∃ c, ∀ S, g t S = if S = ∅ then C c else 0) ∨
    (∃ i < t, ∃ j < t, ∀ S, g t S = g i S + g j S) ∨
    (∃ i < t, ∃ j < t, ∀ S, g t S = ∑ A ∈ S.powerset, g i A * g j (S \ A))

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

end BlockCircuit



end Problem
