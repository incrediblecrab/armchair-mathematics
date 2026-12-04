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

-- library carried over from vp-vnp-v3-r1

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

-- Eliminate witnesses directly on a gate DAG. Addition may overlap arbitrarily;
-- multiplication may be disjoint in the witnesses, or may square a shared gate.
-- There is no bound on witness exponents or on the number of squarings.
private def scopeTrace {A : Type*} [Add A] :
    (r : ℕ) → (Fin r → Bool) → ((Fin r → Bool) → A) → A
  | 0, _, f => f Fin.elim0
  | r + 1, t, f =>
    if t 0 then
      scopeTrace r (fun i => t i.succ) (fun e => f (Fin.cons false e)) +
      scopeTrace r (fun i => t i.succ) (fun e => f (Fin.cons true e))
    else scopeTrace r (fun i => t i.succ) (fun e => f (Fin.cons false e))

def WitnessLocal {A : Type*} {r : ℕ} (t : Fin r → Bool)
    (f : (Fin r → Bool) → A) : Prop :=
  ∀ u v, (∀ i, t i = true → u i = v i) → f u = f v

private theorem wl_tail {A : Type*} {r : ℕ} {t : Fin (r+1) → Bool}
    {f : (Fin (r+1) → Bool) → A} (hf : WitnessLocal t f) (b : Bool) :
    WitnessLocal (fun i : Fin r => t i.succ) (fun e => f (Fin.cons b e)) := by
  intro u v huv
  apply hf
  intro i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j hj
    simpa using huv j hj

private theorem wl_skip {A : Type*} {r : ℕ} {t : Fin (r+1) → Bool}
    {f : (Fin (r+1) → Bool) → A} (hf : WitnessLocal t f) (h : t 0 = false) :
    (fun e : Fin r → Bool => f (Fin.cons true e)) =
      (fun e => f (Fin.cons false e)) := by
  funext e
  apply hf
  intro i
  refine Fin.cases ?_ ?_ i
  · simp [h]
  · intro j
    simp

private theorem st_full {A : Type*} [AddCommMonoid A]
    (r : ℕ) (f : (Fin r → Bool) → A) :
    scopeTrace r (fun _ => true) f = ∑ e, f e := by
  classical
  induction r with
  | zero => simp [scopeTrace, Fintype.sum_unique, Subsingleton.elim (default : Fin 0 → Bool) Fin.elim0]
  | succ r ih =>
    let E : Bool × (Fin r → Bool) ≃ (Fin (r+1) → Bool) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun e => (e 0, fun i => e i.succ)
        left_inv := by rintro ⟨b, e⟩; simp
        right_inv := by
          intro e
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have he : (∑ p : Bool × (Fin r → Bool), f (Fin.cons p.1 p.2)) = ∑ e, f e := by
      apply Fintype.sum_equiv E
      intro p
      rfl
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [← he, Fintype.sum_prod_type]
    simp [scopeTrace, ih, hu]

private theorem st_const {A : Type*} [Add A] (r : ℕ) (a : A) :
    scopeTrace r (fun _ => false) (fun _ => a) = a := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [scopeTrace] using ih

private theorem st_C {F V : Type} [CommRing F] (r : ℕ) (t : Fin r → Bool)
    (c : (Fin r → Bool) → F) :
    scopeTrace r t (fun e => (C (c e) : MvPolynomial V F)) =
      C (scopeTrace r t c) := by
  induction r with
  | zero => rfl
  | succ r ih => cases h : t 0 <;> simp [scopeTrace, h, ih, map_add]

private theorem st_add {A : Type*} [AddCommMonoid A] (r : ℕ) (t : Fin r → Bool)
    (f g : (Fin r → Bool) → A) :
    scopeTrace r t (fun e => f e + g e) = scopeTrace r t f + scopeTrace r t g := by
  induction r with
  | zero => rfl
  | succ r ih => cases h : t 0 <;> simp [scopeTrace, h, ih] <;> abel

private theorem st_square {A : Type*} [CommRing A] [CharP A 2] (r : ℕ)
    (t : Fin r → Bool) (f : (Fin r → Bool) → A) :
    scopeTrace r t (fun e => f e * f e) = scopeTrace r t f * scopeTrace r t f := by
  have sq (x y : A) : (x+y)*(x+y) = x*x+y*y := by
    calc
      _ = (x*y+x*y)+(x*x+y*y) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]
  induction r with
  | zero => rfl
  | succ r ih => cases h : t 0 <;> simp [scopeTrace, h, ih, sq]

private theorem st_disjoint {A : Type*} [CommRing A] (r : ℕ) (s t : Fin r → Bool)
    (f g : (Fin r → Bool) → A) (hf : WitnessLocal s f) (hg : WitnessLocal t g)
    (hd : ∀ i, s i = true → t i ≠ true) :
    scopeTrace r (fun i => s i || t i) (fun e => f e * g e) =
      scopeTrace r s f * scopeTrace r t g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have step (b : Bool) :
        scopeTrace r (fun i : Fin r => s i.succ || t i.succ)
            (fun e => f (Fin.cons b e) * g (Fin.cons b e)) =
          scopeTrace r (fun i : Fin r => s i.succ) (fun e => f (Fin.cons b e)) *
          scopeTrace r (fun i : Fin r => t i.succ) (fun e => g (Fin.cons b e)) :=
      ih _ _ _ _ (wl_tail hf b) (wl_tail hg b) (fun i => hd i.succ)
    cases hs : s 0 <;> cases ht : t 0
    · simp [scopeTrace, hs, ht, step]
    · simp [scopeTrace, hs, ht, step, wl_skip hf hs, mul_add]
    · simp [scopeTrace, hs, ht, step, wl_skip hg ht, add_mul]
    · exact (hd 0 hs ht).elim

private theorem st_unused {A : Type*} [CommRing A] [CharP A 2] (r : ℕ)
    (s t : Fin r → Bool) (f : (Fin r → Bool) → A) (hf : WitnessLocal s f)
    (i : Fin r) (ht : t i = true) (hs : s i = false) : scopeTrace r t f = 0 := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    revert ht hs
    refine Fin.cases ?_ ?_ i
    · intro ht hs
      rw [scopeTrace, if_pos ht, wl_skip hf hs, CharTwo.add_self_eq_zero]
    · intro j ht hs
      have hh (b : Bool) :=
        ih (fun i : Fin r => s i.succ) (fun i : Fin r => t i.succ)
          (fun e => f (Fin.cons b e)) (wl_tail hf b) j ht hs
      cases h : t 0 <;> simp [scopeTrace, h, hh]

private theorem st_extend {A : Type*} [CommRing A] [CharP A 2] (r : ℕ)
    (s t : Fin r → Bool) (f : (Fin r → Bool) → A) (hf : WitnessLocal s f)
    (hsub : ∀ i, s i = true → t i = true) :
    scopeTrace r t f = if s = t then scopeTrace r s f else 0 := by
  classical
  by_cases h : s = t
  · simp [h]
  rw [if_neg h]
  have hex : ∃ i, t i = true ∧ s i = false := by
    by_contra hn
    apply h
    funext j
    cases hs : s j <;> cases ht : t j
    · rfl
    · exact (hn ⟨j, ht, hs⟩).elim
    · have hbad := hsub j hs
      simp [ht] at hbad
    · rfl
  obtain ⟨i, ht, hs⟩ := hex
  exact st_unused r s t f hf i ht hs

-- g k e is the ordinary polynomial at gate k after plugging in assignment e.
-- Scalar gates may even depend arbitrarily on e: their local traces are scalars.
theorem computes_boolean_sum_of_scoped_gates {F V : Type} [Field F] [CharP F 2]
    (r s out : ℕ) (hout : out < s) (mask : ℕ → Fin r → Bool)
    (g : ℕ → (Fin r → Bool) → MvPolynomial V F)
    (hloc : ∀ k < s, WitnessLocal (mask k) (g k))
    (hstep : ∀ k < s,
      (∃ v : V, mask k = (fun _ => false) ∧ g k = (fun _ => X v)) ∨
      (∃ c : (Fin r → Bool) → F, g k = (fun e => C (c e))) ∨
      (∃ i < k, ∃ j < k, (∀ u, mask i u = true → mask k u = true) ∧
        (∀ u, mask j u = true → mask k u = true) ∧ g k = (fun e => g i e + g j e)) ∨
      (∃ i < k, mask k = mask i ∧ g k = (fun e => g i e * g i e)) ∨
      (∃ i < k, ∃ j < k, (∀ u, mask i u = true → mask j u ≠ true) ∧
        mask k = (fun u => mask i u || mask j u) ∧ g k = (fun e => g i e * g j e))) :
    Computes (∑ e, g out e) (s+1) := by
  classical
  let L : ℕ → MvPolynomial V F := fun
    | 0 => 0
    | k+1 => scopeTrace r (mask k) (g k)
  let get (i : ℕ) (t : Fin r → Bool) := if mask i = t then i+1 else 0
  have ltget {i k : ℕ} (hi : i < k) (t : Fin r → Bool) : get i t < k+1 := by
    dsimp only [get]
    split <;> omega
  have hget {i : ℕ} (hi : i < s) (t : Fin r → Bool)
      (hs : ∀ u, mask i u = true → t u = true) :
      L (get i t) = scopeTrace r t (g i) := by
    rw [st_extend r (mask i) t (g i) (hloc i hi) hs]
    by_cases h : mask i = t <;> simp [get, h, L]
  refine ⟨L, ?_, get out (fun _ => true), ltget hout _, ?_⟩
  · intro n hn
    cases n with
    | zero => exact Or.inr (Or.inl ⟨0, by simp [L]⟩)
    | succ k =>
      have hk : k < s := by omega
      rcases hstep k hk with ⟨v, hm, hv⟩ | ⟨c, hc⟩ |
        ⟨i, hi, j, hj, his, hjs, ha⟩ | ⟨i, hi, hm, hsq⟩ | ⟨i, hi, j, hj, hd, hm, hp⟩
      · exact Or.inl ⟨v, by simp [L, hm, hv, st_const]⟩
      · exact Or.inr (Or.inl ⟨scopeTrace r (mask k) c, by simp [L, hc, st_C]⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨get i (mask k), ltget hi _, get j (mask k),
          ltget hj _, ?_⟩))
        change scopeTrace r (mask k) (g k) = L (get i (mask k)) + L (get j (mask k))
        rw [hget (hi.trans hk) _ his, hget (hj.trans hk) _ hjs, ha, st_add]
      · refine Or.inr (Or.inr (Or.inr ⟨i+1, by omega, i+1, by omega, ?_⟩))
        change scopeTrace r (mask k) (g k) = scopeTrace r (mask i) (g i) * _
        rw [hm, hsq, st_square]
        rfl
      · refine Or.inr (Or.inr (Or.inr ⟨i+1, by omega, j+1, by omega, ?_⟩))
        change scopeTrace r (mask k) (g k) =
          scopeTrace r (mask i) (g i) * scopeTrace r (mask j) (g j)
        rw [hm, hp]
        exact st_disjoint r _ _ _ _ (hloc i (hi.trans hk)) (hloc j (hj.trans hk)) hd
  · rw [hget hout _ (fun _ _ => rfl), st_full]



end Problem
