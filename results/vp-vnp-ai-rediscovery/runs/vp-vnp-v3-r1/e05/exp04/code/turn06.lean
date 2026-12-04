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

section SharedLayout

variable {F V : Type} [Field F]
local notation "A" => MvPolynomial V F

def CutSeen (l : ℕ → A) (s : ℕ) : Set A := {q | ∃ i < s, l i = q}

def CutOp (S : Set A) (p : A) : Prop :=
  (∃ i : V, p = X i) ∨ (∃ a : F, p = C a) ∨
    (∃ a ∈ S, ∃ b ∈ S, p = a + b) ∨ (∃ a ∈ S, ∃ b ∈ S, p = a * b)

theorem cutOp_mono {S T : Set A} (h : S ⊆ T) {p : A} (hp : CutOp S p) :
    CutOp T p := by
  rcases hp with hx | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h ha, b, h hb, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, h ha, b, h hb, he⟩))

def CutPool (s : ℕ) (S : Set A) : Prop :=
  ∃ l : ℕ → A, (∀ k, CutOp (CutSeen l k) (l k)) ∧ S ⊆ CutSeen l s

theorem cutPool_mono {s t : ℕ} {S T : Set A} (h : CutPool s S) (hst : s ≤ t)
    (hTS : T ⊆ S) : CutPool t T := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, hl, ?_⟩
  intro q hq
  obtain ⟨i, hi, he⟩ := hs (hTS hq)
  exact ⟨i, hi.trans_le hst, he⟩

theorem cutPool_push {s : ℕ} {S : Set A} (h : CutPool s S) {p : A}
    (hp : CutOp S p) : CutPool (s+1) (insert p S) := by
  obtain ⟨l, hl, hs⟩ := h
  let L (k : ℕ) := if k < s then l k else if k = s then p else C (0 : F)
  have prev {t : ℕ} (ht : t ≤ s) : CutSeen l t ⊆ CutSeen L t := by
    rintro q ⟨i, hi, he⟩
    exact ⟨i, hi, by simpa [L, hi.trans_le ht] using he⟩
  refine ⟨L, ?_, ?_⟩
  · intro k
    by_cases hk : k < s
    · rw [show L k = l k by simp [L, hk]]
      exact cutOp_mono (prev hk.le) (hl k)
    · by_cases he : k = s
      · subst k
        rw [show L s = p by simp [L]]
        exact cutOp_mono (hs.trans (prev le_rfl)) hp
      · exact Or.inr (Or.inl ⟨0, by simp [L, hk, he]⟩)
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨s, Nat.lt_succ_self _, by simp [L]⟩
    · obtain ⟨i, hi, ei⟩ := prev le_rfl (hs hq)
      exact ⟨i, by omega, ei⟩

theorem cutPool_output {s : ℕ} {S : Set A} (h : CutPool s S) {p : A}
    (hp : p ∈ S) : Computes p s := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hp⟩
  intro k _
  rcases hl k with hx | hc |
    ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, he⟩ | ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa [ei, ej] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa [ei, ej] using he⟩))

inductive CutExpr (S : Set A) where
  | ref : S → CutExpr S
  | var : V → CutExpr S
  | lit : F → CutExpr S
  | add : CutExpr S → CutExpr S → CutExpr S
  | mul : CutExpr S → CutExpr S → CutExpr S

namespace CutExpr

variable {S : Set A}

def val : CutExpr S → A
  | .ref a => a.val
  | .var x => X x
  | .lit c => C c
  | .add p q => val p + val q
  | .mul p q => val p * val q

def cost : CutExpr S → ℕ
  | .ref _ => 0
  | .var _ | .lit _ => 1
  | .add p q | .mul p q => cost p + cost q + 1

theorem build (p : CutExpr S) {T : Set A} {n : ℕ} (hST : S ⊆ T) (h : CutPool n T) :
    CutPool (n+p.cost) (insert p.val T) := by
  induction p generalizing n T with
  | ref a =>
    exact cutPool_mono h (by simp [cost]) (Set.insert_subset (hST a.property) (fun _ hx => hx))
  | var x => exact cutPool_push h (Or.inl ⟨x, rfl⟩)
  | lit c => exact cutPool_push h (Or.inr (Or.inl ⟨c, rfl⟩))
  | add p q ih jh =>
    have h₁ := ih hST h
    have h₂ := jh (hST.trans (Set.subset_insert _ _)) h₁
    have h₃ := cutPool_push h₂ (p := p.val + q.val) (Or.inr (Or.inr (Or.inl
      ⟨p.val, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
       q.val, Set.mem_insert _ _, rfl⟩)))
    exact cutPool_mono h₃ (by simp [cost, Nat.add_assoc])
      (Set.insert_subset (Set.mem_insert _ _) (by intro a ha; simp [ha]))
  | mul p q ih jh =>
    have h₁ := ih hST h
    have h₂ := jh (hST.trans (Set.subset_insert _ _)) h₁
    have h₃ := cutPool_push h₂ (p := p.val * q.val) (Or.inr (Or.inr (Or.inr
      ⟨p.val, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
       q.val, Set.mem_insert _ _, rfl⟩)))
    exact cutPool_mono h₃ (by simp [cost, Nat.add_assoc])
      (Set.insert_subset (Set.mem_insert _ _) (by intro a ha; simp [ha]))

end CutExpr

def CutPast (x : ℕ → A) (t : ℕ) : Set A := {p | ∃ i < t, x i = p}

theorem cut_schedule (x : ℕ → A) (N B : ℕ)
    (step : ∀ i < N, ∃ e : CutExpr (CutPast x i), e.val = x i ∧ e.cost ≤ B) :
    CutPool (N*B) (CutPast x N) := by
  induction N with
  | zero =>
    refine ⟨fun _ => C 0, fun _ => Or.inr (Or.inl ⟨0, rfl⟩), ?_⟩
    rintro p ⟨i, hi, _⟩
    omega
  | succ k ih =>
    obtain ⟨e, he, hb⟩ := step k (by omega)
    have h := ih (fun i hi => step i (by omega))
    have hg := e.build (fun _ hx => hx) h
    refine cutPool_mono hg (by rw [Nat.succ_mul]; omega) ?_
    rintro p ⟨i, hi, rfl⟩
    by_cases hki : i = k
    · subst i
      exact Set.mem_insert_iff.mpr (Or.inl he.symm)
    · exact Set.mem_insert_of_mem _ ⟨i, by omega, rfl⟩

theorem cut_cubic_simulation (x : ℕ → A) (s w : ℕ)
    (step : ∀ i < s*w, ∃ e : CutExpr (CutPast x i),
      e.val = x i ∧ e.cost ≤ 5*(w+1)^2) {k : ℕ} (hk : k < s*w) :
    Computes (x k) (5*s*(w+1)^3) := by
  have h := cut_schedule x (s*w) (5*(w+1)^2) step
  have hcost : s*w*(5*(w+1)^2) ≤ 5*s*(w+1)^3 := by
    calc
      _ ≤ s*(w+1)*(5*(w+1)^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      _ = _ := by ring
  exact cutPool_output (cutPool_mono h hcost (fun _ hx => hx)) ⟨k, hk, rfl⟩

end SharedLayout



end Problem
