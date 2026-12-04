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

namespace BorchardtTape

variable {V : Type}
local notation "Pol" => MvPolynomial V ℚ

theorem const_gate (c : ℚ) : Computes (C c : Pol) 1 :=
  ⟨fun _ => C c, fun _ _ => Or.inr (Or.inl ⟨c, rfl⟩), 0, by decide, rfl⟩

theorem var_gate (v : V) : Computes (X v : Pol) 1 :=
  ⟨fun _ => X v, fun _ _ => Or.inl ⟨v, rfl⟩, 0, by decide, rfl⟩

theorem join_gate (op : Pol → Pol → Pol) (hop : op = (· + ·) ∨ op = (· * ·))
    {p q : Pol} {a b : ℕ} (hp : Computes p a) (hq : Computes q b) :
    Computes (op p q) (a + b + 1) := by
  obtain ⟨l, hl, i, hi, hpi⟩ := hp
  obtain ⟨m, hm, j, hj, hqj⟩ := hq
  let tape (t : ℕ) := if t < a then l t else if t < a + b then m (t-a) else op p q
  have left (t : ℕ) (ht : t < a) : tape t = l t := by simp [tape, ht]
  have right (t : ℕ) (ht : t < b) : tape (a+t) = m t := by
    simp [tape, show ¬ a+t < a by omega, show a+t < a+b by omega]
  have last : tape (a+b) = op p q := by simp [tape, show ¬ a+b < a by omega]
  refine ⟨tape, ?_, a+b, by omega, last⟩
  intro t ht
  by_cases h₁ : t < a
  · rw [left t h₁]
    rcases hl t h₁ with h | h | ⟨u, hu, v, hv, h⟩ | ⟨u, hu, v, hv, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, by
        simpa only [left u (hu.trans h₁), left v (hv.trans h₁)] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, by
        simpa only [left u (hu.trans h₁), left v (hv.trans h₁)] using h⟩))
  · by_cases h₂ : t < a+b
    · obtain ⟨k, rfl⟩ : ∃ k, t = a+k := ⟨t-a, by omega⟩
      have hk : k < b := by omega
      rw [right k hk]
      rcases hm k hk with h | h | ⟨u, hu, v, hv, h⟩ | ⟨u, hu, v, hv, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨a+u, by omega, a+v, by omega, by
          simpa only [right u (hu.trans hk), right v (hv.trans hk)] using h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a+u, by omega, a+v, by omega, by
          simpa only [right u (hu.trans hk), right v (hv.trans hk)] using h⟩))
    · have he : t = a+b := by omega
      subst t
      have hlout : tape i = p := (left i hi).trans hpi
      have hrout : tape (a+j) = q := (right j hj).trans hqj
      rcases hop with hop | hop
      · exact Or.inr (Or.inr (Or.inl ⟨i, by omega, a+j, by omega, by
          rw [last, hlout, hrout, hop]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, a+j, by omega, by
          rw [last, hlout, hrout, hop]⟩))

theorem weighted_product {I : Type} (s : Finset I) (v : I → V) (c : ℚ) :
    Computes (C c * ∏ i ∈ s, (X (v i) : Pol)) (1 + 2*s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const_gate (V := V) c)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_left_comm]
    convert join_gate (· * ·) (Or.inr rfl) (var_gate (v i)) ih using 1 <;> ring

theorem sum_gate {I : Type} (s : Finset I) (p : I → Pol) {b : ℕ}
    (h : ∀ i, Computes (p i) b) :
    Computes (∑ i ∈ s, p i) (1 + s.card * (b+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const_gate (V := V) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    convert join_gate (· + ·) (Or.inl rfl) (h i) ih using 1 <;> ring

theorem table_computes {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (v : I → J → V) (w : (I → J) → ℚ) :
    Computes (∑ c : I → J, C (w c) * ∏ i : I, (X (v i (c i)) : Pol))
      (1 + Fintype.card J ^ Fintype.card I * ((1 + 2*Fintype.card I) + 1)) := by
  classical
  simpa using sum_gate (V := V) Finset.univ
    (fun c : I → J => C (w c) * ∏ i : I, (X (v i (c i)) : Pol))
    (fun c => weighted_product Finset.univ (fun i => v i (c i)) (w c))

theorem grouped_computes {I J E : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype E] (v : I → J → V) (key : E → I → J) (weight : E → ℚ) :
    Computes (∑ e : E, C (weight e) * ∏ i : I, (X (v i (key e i)) : Pol))
      (1 + Fintype.card J ^ Fintype.card I * ((1 + 2*Fintype.card I) + 1)) := by
  classical
  let w (c : I → J) : ℚ := ∑ e : E, if key e = c then weight e else 0
  let M (c : I → J) : Pol := ∏ i : I, X (v i (c i))
  have hs : (∑ c : I → J, C (w c) * M c) = ∑ e : E, C (weight e) * M (key e) := by
    calc
      _ = ∑ c : I → J, ∑ e : E, if key e = c then C (weight e) * M c else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [w, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : key e = c <;> simp [h]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp
  change Computes (∑ e : E, C (weight e) * M (key e)) _
  rw [← hs]
  exact table_computes v w

theorem mixed_permanent_computes {I K J : Type} [Fintype I] [Fintype K] [Fintype J]
    [DecidableEq I] [DecidableEq K] [DecidableEq J] (v : I → J → V) (d : K → J → ℚ) :
    Computes (∑ σ : ((I ⊕ K) ≃ J), C (∏ k : K, d k (σ (.inr k))) *
      ∏ i : I, (X (v i (σ (.inl i))) : Pol))
      (1 + Fintype.card J ^ Fintype.card I * ((1 + 2*Fintype.card I) + 1)) := by
  classical
  exact grouped_computes v (fun (σ : (I ⊕ K) ≃ J) i => σ (.inl i))
    (fun σ => ∏ k : K, d k (σ (.inr k)))

-- Choosing one permutation per distinct left image gives an identity submatrix
-- of the permutation-indicator tensor flattened across these two row sets.
theorem cut_diagonal {I K J S : Type} (p : S → ((I ⊕ K) ≃ J))
    (distinct : Function.Injective (fun s => Set.range (fun i : I => p s (.inl i))))
    (s t : S) :
    Function.Bijective (Sum.elim (fun i : I => p s (.inl i)) (fun k : K => p t (.inr k))) ↔
      s = t := by
  have compl (f : I ⊕ K → J) (hf : Function.Bijective f) (j : J) :
      (∃ i : I, f (.inl i) = j) ↔ ¬ ∃ k : K, f (.inr k) = j := by
    constructor
    · rintro ⟨i, hi⟩ ⟨k, hk⟩
      cases hf.1 (hi.trans hk.symm)
    · intro h
      obtain ⟨i | k, he⟩ := hf.2 j
      · exact ⟨i, he⟩
      · exact (h ⟨k, he⟩).elim
  constructor
  · intro h
    apply distinct
    apply Set.ext
    intro j
    exact (compl _ h j).trans (compl (p t) (p t).bijective j).symm
  · intro h
    subst t
    have he : Sum.elim (fun i : I => p s (.inl i)) (fun k : K => p s (.inr k)) = ⇑(p s) := by
      funext x
      cases x <;> rfl
    rw [he]
    exact (p s).bijective

end BorchardtTape



end Problem
