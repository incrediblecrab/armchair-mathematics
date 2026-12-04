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

def lbScan {A : Type} [CommRing A] :
    (n : ℕ) → (Fin n → A) → (Fin n → A) → A × A
  | 0, _, _ => (1, 0)
  | n + 1, b, y =>
    let t := lbScan n (fun i => b i.succ) (fun i => y i.succ)
    (t.1 * (1 - b 0), t.2 * (1 - b 0) + t.1 * y 0 * b 0)

def lbBit {A : Type} [CommRing A] (e : Bool) : A := if e then 1 else 0

theorem lbScan_fst {A : Type} [CommRing A] (n : ℕ) (e : Fin n → Bool)
    (y : Fin n → A) :
    (lbScan n (fun i => lbBit (e i)) y).1 =
      if (∀ i, e i = false) then 1 else 0 := by
  classical
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    simp only [lbScan, ih, Fin.forall_fin_succ]
    cases h : e 0 <;> simp [lbBit, h]

def lbDot {A : Type} [CommRing A] {n : ℕ} (e : Fin n → Bool) (x : Fin n → A) : A :=
  ∑ i, lbBit (e i) * x i

theorem lbScan_sum {A : Type} [CommRing A] (n d : ℕ) (x y : Fin n → A) :
    (∑ e : Fin n → Bool, (lbDot e x)^d *
      (lbScan n (fun i => lbBit (e i)) y).2) = ∑ i, (x i)^d * y i := by
  classical
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    let T := fun (e : Fin (n+1) → Bool) =>
      (lbDot e x)^d * (lbScan (n+1) (fun i => lbBit (e i)) y).2
    change (∑ e, T e) = _
    let c : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← c.sum_comp T, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ]
    have hf (e : Fin n → Bool) :
        T (c (false, e)) = (lbDot e (fun i => x i.succ))^d *
          (lbScan n (fun i => lbBit (e i)) (fun i => y i.succ)).2 := by
      simp [T, c, lbDot, Fin.sum_univ_succ, lbScan, lbBit]
    have ht (e : Fin n → Bool) :
        T (c (true, e)) = if (∀ i, e i = false) then (x 0)^d * y 0 else 0 := by
      simp only [T, c, lbDot, Fin.sum_univ_succ, lbScan, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ]
      rw [lbScan_fst]
      by_cases he : ∀ i, e i = false <;> simp [he, lbBit]
    have hall (e : Fin n → Bool) :
        (∀ i, e i = false) ↔ e = fun _ => false :=
      ⟨fun h => funext h, fun h i => congrFun h i⟩
    simp_rw [ht, hf, hall]
    simp [ih]

def lbGate {R V : Type} [CommSemiring R] (avail : MvPolynomial V R → Prop)
    (z : MvPolynomial V R) : Prop :=
  (∃ v, z = X v) ∨ (∃ c, z = C c) ∨
  (∃ a b, avail a ∧ avail b ∧ z = a + b) ∨
  (∃ a b, avail a ∧ avail b ∧ z = a * b)

theorem lbGate_mono {R V : Type} [CommSemiring R] {S T : MvPolynomial V R → Prop}
    (h : ∀ p, S p → T p) {z} (hz : lbGate S z) : lbGate T z := by
  rcases hz with hX | hC | ⟨a,b,ha,hb,he⟩ | ⟨a,b,ha,hb,he⟩
  · exact Or.inl hX
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr (Or.inl ⟨a,b,h _ ha,h _ hb,he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,b,h _ ha,h _ hb,he⟩))

def lbIdx {A : Type} (l : ℕ → A) (s : ℕ) (p : A) : Prop := ∃ i < s, l i = p

def lbPool {R V : Type} [CommSemiring R] (S : List (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R, (∀ k < s, lbGate (lbIdx l k) (l k)) ∧
    ∀ p ∈ S, lbIdx l s p

theorem lbPool_nil {R V : Type} [CommSemiring R] :
    lbPool ([] : List (MvPolynomial V R)) 0 := by
  exact ⟨fun _ => 0, by simp, by simp⟩

theorem lbPool_keep {R V : Type} [CommSemiring R] {S T : List (MvPolynomial V R)} {s}
    (h : lbPool S s) (hT : ∀ p ∈ T, p ∈ S) : lbPool T s := by
  obtain ⟨l,hl,hm⟩ := h
  exact ⟨l,hl,fun p hp => hm p (hT p hp)⟩

theorem lbPool_push {R V : Type} [CommSemiring R] {S : List (MvPolynomial V R)} {s z}
    (h : lbPool S s) (hg : lbGate (fun p => p ∈ S) z) : lbPool (z :: S) (s+1) := by
  obtain ⟨l,hl,hm⟩ := h
  let L := fun i => if i = s then z else l i
  have liftIdx {k p} (hk : k ≤ s) (hp : lbIdx l k p) : lbIdx L k p := by
    obtain ⟨i,hi,he⟩ := hp
    exact ⟨i,hi,by simpa [L, show i ≠ s by omega] using he⟩
  refine ⟨L, ?_, ?_⟩
  · intro k hk
    by_cases hks : k = s
    · subst k
      simpa only [L, if_pos rfl] using
        lbGate_mono (T := lbIdx L s) (fun p hp => liftIdx (le_refl s) (hm p hp)) hg
    · have hlt : k < s := by omega
      change lbGate (lbIdx L k) (if k = s then z else l k)
      rw [if_neg hks]
      exact lbGate_mono (fun _ => liftIdx hlt.le) (hl k hlt)
  · intro p hp
    rcases List.mem_cons.mp hp with he | ho
    · exact ⟨s,by omega,by simp [L, he]⟩
    · obtain ⟨i,hi,he⟩ := liftIdx (le_refl s) (hm p ho)
      exact ⟨i,by omega,he⟩

theorem lbPool_out {R V : Type} [CommSemiring R] {S : List (MvPolynomial V R)} {s p}
    (h : lbPool S s) (hp : p ∈ S) : Computes p s := by
  obtain ⟨l, hl, hm⟩ := h
  refine ⟨l, ?_, hm p hp⟩
  intro k hk
  rcases hl k hk with hX | hC |
    ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,he⟩ | ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,he⟩
  · exact Or.inl hX
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,by simpa [hai,hbj] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,by simpa [hai,hbj] using he⟩))

#check Submodule.finrank_map_le
#check Submodule.equivMapOfInjective
#check Submodule.finiteDimensional_map
#check Submodule.finrank_mono
#check MvPolynomial.totalDegree_sum
#check MvPolynomial.totalDegree_mul
#check MvPolynomial.totalDegree_pow
#check MvPolynomial.totalDegree_sub



end Problem
