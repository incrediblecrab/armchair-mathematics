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

section TwoCircuit
variable {R V : Type} [CommSemiring R]

def twoGate (l : ℕ → MvPolynomial V R) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)

theorem two_gate_lift {l l' : ℕ → MvPolynomial V R} {k : ℕ}
    (e : ℕ → ℕ) (he : StrictMono e) (hv : ∀ i ≤ k, l' (e i) = l i)
    (h : twoGate l k) : twoGate l' (e k) := by
  unfold twoGate
  rw [hv k le_rfl]
  rcases h with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl
      ⟨e i, he hi, e j, he hj, by rw [hv i hi.le, hv j hj.le]; exact h⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨e i, he hi, e j, he hj, by rw [hv i hi.le, hv j hj.le]; exact h⟩))

theorem two_leaf {p : MvPolynomial V R}
    (h : (∃ i : V, p = X i) ∨ ∃ a : R, p = C a) : Computes p 1 :=
  ⟨fun _ => p, fun _ _ => h.imp_right Or.inl, 0, Nat.zero_lt_one, rfl⟩

theorem two_pad {p : MvPolynomial V R} {s t : ℕ} (h : Computes p s)
    (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  let L (i : ℕ) := if i < s then l i else C (0 : R)
  have old (i : ℕ) (hi : i < s) : L i = l i := by simp [L, hi]
  refine ⟨L, ?_, o, lt_of_lt_of_le ho hst, (old o ho).trans hout⟩
  intro k _
  by_cases hk : k < s
  · exact two_gate_lift id strictMono_id (fun i hi => old i (lt_of_le_of_lt hi hk)) (hl k hk)
  · exact Or.inr (Or.inl ⟨0, by simp [L, hk]⟩)

theorem two_join {p q z : MvPolynomial V R} {s t : ℕ}
    (hp : Computes p s) (hq : Computes q t) (hz : z = p + q ∨ z = p * q) :
    Computes z (s + t + 1) := by
  obtain ⟨l, hl, u, hu, hout⟩ := hp
  obtain ⟨m, hm, v, hv, mout⟩ := hq
  let L (i : ℕ) := if i < s then l i else if i < s+t then m (i-s) else z
  have left (i : ℕ) (hi : i < s) : L i = l i := by simp [L, hi]
  have right (i : ℕ) (hi : i < t) : L (s+i) = m i := by
    simp [L, show ¬ s+i < s by omega, show s+i < s+t by omega]
  have last : L (s+t) = z := by simp [L, show ¬ s+t < s by omega]
  refine ⟨L, ?_, s+t, by omega, last⟩
  intro k hk
  by_cases h₁ : k < s
  · exact two_gate_lift id strictMono_id (fun i hi => left i (lt_of_le_of_lt hi h₁)) (hl k h₁)
  by_cases h₂ : k < s+t
  · obtain ⟨i, rfl⟩ : ∃ i, k = s+i := ⟨k-s, by omega⟩
    have hi : i < t := by omega
    exact two_gate_lift (fun j => s+j) (fun _ _ h => Nat.add_lt_add_left h s)
      (fun j hj => right j (lt_of_le_of_lt hj hi)) (hm i hi)
  have he : k = s+t := by omega
  subst k
  rcases hz with h | h
  · exact Or.inr (Or.inr (Or.inl
      ⟨u, by omega, s+v, by omega, by rw [last, left u hu, right v hv, hout, mout, h]⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨u, by omega, s+v, by omega, by rw [last, left u hu, right v hv, hout, mout, h]⟩))

theorem two_prod_cost {I : Type} (w : I → MvPolynomial V R) (a : I → ℕ)
    (S : Finset I) :
    (∀ i ∈ S, Computes (w i) (a i)) → S.Nonempty →
    ∃ k, Computes (∏ i ∈ S, w i) k ∧ k+1 = ∑ i ∈ S, (a i+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro _ h; simp at h
  | @insert i S hi ih =>
    intro h _
    have hc := h i (Finset.mem_insert_self i S)
    by_cases hs : S.Nonempty
    · obtain ⟨k, hk, he⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) hs
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact ⟨a i+k+1, two_join hc hk (Or.inr rfl), by omega⟩
    · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      exact ⟨a i, by simpa using hc, by simp⟩
end TwoCircuit

section TwoFactorCost
variable {I K A : Type} [DecidableEq K] [CommSemiring A]

def twoFactor (S : Finset I) (k : I → K) (U : Finset K) (on off : I → A) (j : K) : A :=
  if j ∈ U then (∏ i ∈ S with k i = j, on i) + ∏ i ∈ S with k i = j, off i
  else ∏ i ∈ S with k i = j, off i

theorem two_fiber_product [Fintype K] (S : Finset I) (k : I → K) (w : I → A) :
    (∏ j ∈ S.image k, ∏ i ∈ S with k i = j, w i) = ∏ i ∈ S, w i := by
  classical
  calc
    _ = ∏ j : K, ∏ i ∈ S with k i = j, w i := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      have h : (S.filter fun i => k i = j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hmem := Finset.mem_filter.mp hi
        exact hj (hmem.2 ▸ Finset.mem_image_of_mem k hmem.1)
      simp [h]
    _ = _ := Finset.prod_fiberwise S k w

variable {V R : Type} [CommSemiring R]

theorem two_fiber_nonempty (S : Finset I) (k : I → K) {j : K} (hj : j ∈ S.image k) :
    (S.filter fun i => k i = j).Nonempty := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩

theorem two_factor_cost (S : Finset I) (k : I → K) (U : Finset K)
    (on off : I → MvPolynomial V R)
    (hon : ∀ i ∈ S, Computes (on i) 1) (hoff : ∀ i ∈ S, Computes (off i) 1)
    (j : K) (hj : j ∈ S.image k) :
    Computes (twoFactor S k U on off j) (4*(S.filter fun i => k i = j).card-1) := by
  classical
  let D := S.filter fun i => k i = j
  have hd : D.Nonempty := two_fiber_nonempty S k hj
  have block (w : I → MvPolynomial V R) (hw : ∀ i ∈ S, Computes (w i) 1) :
      ∃ a, Computes (∏ i ∈ D, w i) a ∧ a+1 = 2*D.card := by
    obtain ⟨a, ha, he⟩ := two_prod_cost w (fun _ => 1) D
      (fun i hi => hw i (Finset.mem_filter.mp hi).1) hd
    exact ⟨a, ha, by simpa [mul_comm] using he⟩
  obtain ⟨b, hb, eb⟩ := block off hoff
  change Computes
    (if j ∈ U then (∏ i ∈ D, on i) + ∏ i ∈ D, off i else ∏ i ∈ D, off i) (4*D.card-1)
  split_ifs
  · obtain ⟨a, ha, ea⟩ := block on hon
    exact two_pad (two_join ha hb (Or.inl rfl)) (by omega)
  · exact two_pad hb (by omega)

theorem two_factored_cost (S : Finset I) (k : I → K) (U : Finset K)
    (on off : I → MvPolynomial V R)
    (hon : ∀ i ∈ S, Computes (on i) 1) (hoff : ∀ i ∈ S, Computes (off i) 1) :
    Computes (∏ j ∈ S.image k, twoFactor S k U on off j) (max 1 (4*S.card-1)) := by
  classical
  by_cases hn : S.Nonempty
  · let cost (j : K) := 4*(S.filter fun i => k i = j).card-1
    have hn' : (S.image k).Nonempty := by
      obtain ⟨i, hi⟩ := hn
      exact ⟨k i, Finset.mem_image_of_mem k hi⟩
    obtain ⟨g, hg, he⟩ := two_prod_cost (twoFactor S k U on off) cost (S.image k)
      (two_factor_cost S k U on off hon hoff) hn'
    have hc (j : K) (hj : j ∈ S.image k) :
        cost j + 1 = 4*(S.filter fun i => k i = j).card := by
      have := Finset.card_pos.mpr (two_fiber_nonempty S k hj)
      dsimp [cost]
      omega
    have hsum : g+1 = 4*S.card := by
      rw [he, Finset.sum_congr rfl hc, ← Finset.mul_sum]
      rw [← Finset.card_eq_sum_card_fiberwise (s := S) (t := S.image k) (f := k)
        (fun i hi => Finset.mem_image_of_mem k hi)]
    exact two_pad hg (by omega)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
    subst S
    simpa using (two_leaf (p := (1 : MvPolynomial V R)) (Or.inr ⟨1, by simp⟩))
end TwoFactorCost

#check Finite.injective_iff_surjective
#check Finite.surjective_iff_bijective
#check Equiv.ofBijective
#check Function.Surjective.of_comp
#check Equiv.surjective_comp
#check Finset.prod_fiberwise_of_maps_to
#check Finset.prod_const_one



end Problem
