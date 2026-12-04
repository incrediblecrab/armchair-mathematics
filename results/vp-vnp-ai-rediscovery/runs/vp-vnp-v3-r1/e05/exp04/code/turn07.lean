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

section TensorLayout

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

def CutPay (S : Set A) (d : ℕ) (p : A) : Prop :=
  ∀ {T : Set A} {n : ℕ}, S ⊆ T → CutPool n T → CutPool (n+d) (insert p T)

def CutAtom (S : Set A) (p : A) : Prop :=
  p ∈ S ∨ (∃ v : V, p = X v) ∨ ∃ c : F, p = C c

theorem cutPay_atom {S : Set A} {p : A} (ha : CutAtom S p) : CutPay S 1 p := by
  intro T n hST hn
  rcases ha with hp | hv | hc
  · refine cutPool_mono hn (by omega) ?_
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact hST hp
    · exact hq
  · exact cutPool_push hn (Or.inl hv)
  · exact cutPool_push hn (Or.inr (Or.inl hc))

theorem cutPay_both {S : Set A} {d e : ℕ} {p q z : A}
    (hp : CutPay S d p) (hq : CutPay S e q)
    (op : ∀ T : Set A, p ∈ T → q ∈ T → CutOp T z) : CutPay S (d+e+1) z := by
  intro T n hST hn
  have h₁ := hp hST hn
  have h₂ := hq (hST.trans (Set.subset_insert _ _)) h₁
  have h₃ := cutPool_push h₂ (op _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert _ _))
  refine cutPool_mono h₃ (by omega) ?_
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl | ha
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha))

theorem cutPay_add {S : Set A} {d e : ℕ} {p q : A} (hp : CutPay S d p)
    (hq : CutPay S e q) : CutPay S (d+e+1) (p+q) :=
  cutPay_both hp hq fun _ a b => Or.inr (Or.inr (Or.inl ⟨p, a, q, b, rfl⟩))

theorem cutPay_mul {S : Set A} {d e : ℕ} {p q : A} (hp : CutPay S d p)
    (hq : CutPay S e q) : CutPay S (d+e+1) (p*q) :=
  cutPay_both hp hq fun _ a b => Or.inr (Or.inr (Or.inr ⟨p, a, q, b, rfl⟩))

theorem cutPay_sum {I : Type} (t : Finset I) (f : I → A) {S : Set A} {B : ℕ}
    (h : ∀ i ∈ t, CutPay S B (f i)) : CutPay S (1+t.card*(B+1)) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have hzero : CutAtom S (0 : A) := Or.inr (Or.inr ⟨0, by simp⟩)
    simpa using cutPay_atom hzero
  | @insert i t hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hc : 1 + (insert i t).card*(B+1) = B+(1+t.card*(B+1))+1 := by
      rw [show (insert i t).card = t.card+1 by simp [hi]]
      ring
    rw [Finset.sum_insert hi, hc]
    exact cutPay_add h₁ h₂

theorem cutPay_batch {I : Type} (t : Finset I) (x : I → A) {S : Set A} {B n : ℕ}
    (h : ∀ i ∈ t, CutPay S B (x i)) (hp : CutPool n S) :
    CutPool (n+t.card*B) ({p | ∃ i ∈ t, x i = p} ∪ S) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hp
  | @insert i t hi ih =>
    have h₀ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have h₁ := (h i (Finset.mem_insert_self _ _))
      (show S ⊆ ({p | ∃ j ∈ t, x j = p} ∪ S) from fun _ hz => Or.inr hz) h₀
    refine cutPool_mono h₁ ?_ ?_
    · rw [show (insert i t).card = t.card+1 by simp [hi], Nat.add_mul, Nat.one_mul]
      omega
    · intro z hz
      rcases hz with ⟨j, hj, ej⟩ | hz
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Set.mem_insert_iff.mpr (Or.inl ej.symm)
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨j, hj, ej⟩)
      · exact Set.mem_insert_of_mem _ (Or.inr hz)

def cutTensorPast {D : Type} (x : ℕ → D → A) (g : ℕ) : Set A :=
  {p | ∃ h < g, ∃ i, x h i = p}

theorem cut_tensor_simulation (s w : ℕ) (x : ℕ → Fin (w+1) → A)
    (step : ∀ g < s, ∀ k, ∃ a b : (Fin (w+1) × Fin (w+1)) → A,
      ∃ c : (Fin (w+1) × Fin (w+1)) → F,
        (∀ i, CutAtom (cutTensorPast x g) (a i) ∧ CutAtom (cutTensorPast x g) (b i)) ∧
        x g k = ∑ i, C (c i) * a i * b i)
    {g : ℕ} (hg : g < s) (k : Fin (w+1)) : Computes (x g k) (7*s*(w+1)^3) := by
  classical
  let B := 1 + ((w+1)*(w+1))*6
  have build : ∀ t ≤ s, CutPool (t*((w+1)*B)) (cutTensorPast x t) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun _ => C 0, fun _ => Or.inr (Or.inl ⟨0, rfl⟩), ?_⟩
      rintro p ⟨j, hj, _⟩
      omega
    | succ t ih =>
      have h := ih (by omega)
      have terms (j : Fin (w+1)) : CutPay (cutTensorPast x t) B (x t j) := by
        obtain ⟨a, b, c, hat, hx⟩ := step t (by omega) j
        have hterm (i : Fin (w+1) × Fin (w+1)) :
            CutPay (cutTensorPast x t) 5 (C (c i) * a i * b i) := by
          have hc : CutAtom (cutTensorPast x t) (C (c i)) := Or.inr (Or.inr ⟨_, rfl⟩)
          exact cutPay_mul (cutPay_mul (cutPay_atom hc) (cutPay_atom (hat i).1))
            (cutPay_atom (hat i).2)
        rw [hx]
        simpa [B, Fintype.card_prod] using
          cutPay_sum Finset.univ (fun i => C (c i) * a i * b i) (fun i _ => hterm i)
      have hu := cutPay_batch Finset.univ (x t) (fun i _ => terms i) h
      refine cutPool_mono hu (by simp [Nat.succ_mul]) ?_
      rintro q ⟨j, hj, i, rfl⟩
      by_cases he : j = t
      · subst j
        exact Or.inl ⟨i, Finset.mem_univ _, rfl⟩
      · exact Or.inr ⟨j, by omega, i, rfl⟩
  have hc : s*((w+1)*B) ≤ 7*s*(w+1)^3 := by
    dsimp [B]
    ring_nf <;> omega
  have hout := cutPool_mono (build s le_rfl) hc
    (show cutTensorPast x s ⊆ cutTensorPast x s from fun _ h => h)
  exact cutPool_output hout ⟨g, hg, k, rfl⟩

end TensorLayout

theorem cut_one_bit_factor {F I : Type} [Field F] [Fintype I] (u : Bool → F)
    (c : Bool × I → F) :
    (∑ e : Bool × I, u e.1 * c e) = ∑ b : Bool, u b * ∑ i, c (b,i) := by
  rw [Fintype.sum_prod_type (fun e : Bool × I => u e.1 * c e)]
  simp only [Finset.mul_sum]

theorem cut_disjoint_factor {F I J : Type} [Field F] [Fintype I] [Fintype J]
    (u : I → F) (c : J → F) :
    (∑ e : I × J, u e.1 * c e.2) = (∑ i, u i) * ∑ j, c j := by
  rw [Fintype.sum_prod_type (fun e : I × J => u e.1 * c e.2), Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cut_basis_entry {F M N Z ι κ : Type} [Field F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup Z] [Module F Z] [Fintype ι] [Fintype κ]
    (D : Module.Basis ι F M) (E : Module.Basis κ F N)
    (B : M →ₗ[F] N →ₗ[F] Z) (t : Z →ₗ[F] F) (x : M) (y : N) :
    t (B x y) =
      ∑ i, ∑ j, (D.repr x i) * ((E.repr y j) * t (B (D i) (E j))) := by
  classical
  calc
    _ = t (B (∑ i, D.repr x i • D i) (∑ j, E.repr y j • E j)) := by
      rw [D.sum_repr, E.sum_repr]
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.smul_sum, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]



end Problem
