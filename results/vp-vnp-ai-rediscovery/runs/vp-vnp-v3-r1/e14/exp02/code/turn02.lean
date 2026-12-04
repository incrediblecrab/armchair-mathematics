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

namespace WireRows

abbrev Row (R : Type) (K n : ℕ) := Fin n → Fin K → R
abbrev Wires (R Ω : Type) (n : ℕ) := Fin n → Ω → R

def term {R : Type} [CommSemiring R] {K n : ℕ}
    (u : Row R K n) (d : Fin n → Fin K) : R := ∏ j, u j (d j)

def point {R Ω : Type} [CommSemiring R] {K n : ℕ}
    (z : Wires R Ω n) (o : Ω) (d : Fin n → Fin K) : R :=
  ∏ j, z j o ^ (d j).val

def Correct {R Ω A : Type} [CommSemiring R] [Fintype Ω] [Fintype A]
    {K n : ℕ} (z : Wires R Ω n) (u : A → Row R K n) : Prop :=
  ∀ d : Fin n → Fin K, (∑ o, point z o d) = ∑ a, term (u a) d

section
variable {R Ω A : Type} [CommSemiring R] [Fintype Ω] [Fintype A] {K n : ℕ}

theorem term_cons (x : Fin K → R) (u : Row R K n) (d : Fin (n+1) → Fin K) :
    term (Fin.cons x u) d = x (d 0) * term u (fun j => d j.succ) := by
  simp [term, Fin.prod_univ_succ]

theorem point_cons (x : Ω → R) (z : Wires R Ω n) (o : Ω) (d : Fin (n+1) → Fin K) :
    point (Fin.cons x z) o d = x o ^ (d 0).val * point z o (fun j => d j.succ) := by
  simp [point, Fin.prod_univ_succ]

theorem copy (red : ℕ → Fin K) (x : Ω → R) (z : Wires R Ω n)
    (hx : ∀ o j, x o ^ j = x o ^ (red j).val)
    (v : A → Fin K → R) (u : A → Row R K n)
    (h : Correct (Fin.cons x z) (fun a => Fin.cons (v a) (u a))) :
    Correct (Fin.cons x (Fin.cons x z))
      (fun p : A × Fin K => Fin.cons (fun i => if p.2 = i then (1 : R) else 0)
        (Fin.cons (fun j => v p.1 (red (p.2.val + j.val))) (u p.1))) := by
  classical
  intro d
  let i := d 0
  let j := d (Fin.succ 0)
  let ds : Fin n → Fin K := fun k => d k.succ.succ
  have H := h (Fin.cons (red (i.val + j.val)) ds)
  simp only [point_cons, term_cons, Fin.cons_zero, Fin.cons_succ] at H
  simp only [point_cons, term_cons, Fintype.sum_prod_type]
  change (∑ o, x o ^ i.val * (x o ^ j.val * point z o ds)) =
    ∑ a, ∑ h : Fin K, (if h = i then (1 : R) else 0) *
      (v a (red (h.val + j.val)) * term (u a) ds)
  calc
    _ = ∑ o, x o ^ (red (i.val + j.val)).val * point z o ds := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← mul_assoc, ← pow_add, hx o (i.val + j.val)]
    _ = ∑ a, v a (red (i.val + j.val)) * term (u a) ds := H
    _ = _ := by simp [ite_mul]

theorem product (x y : Ω → R) (z : Wires R Ω n)
    (v w : A → Fin K → R) (u : A → Row R K n)
    (h : Correct (Fin.cons x (Fin.cons y z))
      (fun a => Fin.cons (v a) (Fin.cons (w a) (u a)))) :
    Correct (Fin.cons (fun o => x o * y o) z)
      (fun a => Fin.cons (fun i => v a i * w a i) (u a)) := by
  intro d
  simpa only [point_cons, term_cons, Fin.cons_zero, Fin.cons_succ, mul_pow, mul_assoc]
    using h (Fin.cons (d 0) (Fin.cons (d 0) (fun j => d j.succ)))

def blend (red : ℕ → Fin K) (v w : Fin K → R) (i : Fin K) : R :=
  ∑ j ∈ Finset.range (i.val+1),
    (i.val.choose j : R) * (v (red j) * w (red (i.val-j)))

theorem addition (red : ℕ → Fin K) (x y : Ω → R) (z : Wires R Ω n)
    (hx : ∀ o j, x o ^ j = x o ^ (red j).val)
    (hy : ∀ o j, y o ^ j = y o ^ (red j).val)
    (v w : A → Fin K → R) (u : A → Row R K n)
    (h : Correct (Fin.cons x (Fin.cons y z))
      (fun a => Fin.cons (v a) (Fin.cons (w a) (u a)))) :
    Correct (Fin.cons (fun o => x o + y o) z)
      (fun a => Fin.cons (blend red (v a) (w a)) (u a)) := by
  classical
  intro d
  let i := d 0
  let ds : Fin n → Fin K := fun j => d j.succ
  have H (p q : Fin K) := h (Fin.cons p (Fin.cons q ds))
  simp only [point_cons, term_cons, Fin.cons_zero, Fin.cons_succ] at H
  simp only [point_cons, term_cons]
  change (∑ o, (x o + y o)^i.val * point z o ds) =
    ∑ a, blend red (v a) (w a) i * term (u a) ds
  let c (j : ℕ) : R := i.val.choose j
  calc
    _ = ∑ o, ∑ j ∈ Finset.range (i.val+1), c j *
        (x o ^ (red j).val * (y o ^ (red (i.val-j)).val * point z o ds)) := by
      apply Finset.sum_congr rfl
      intro o _
      rw [add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hx o j, hy o (i.val-j)]
      dsimp [c]
      ac_rfl
    _ = ∑ j ∈ Finset.range (i.val+1), ∑ o, c j *
        (x o ^ (red j).val * (y o ^ (red (i.val-j)).val * point z o ds)) :=
      Finset.sum_comm
    _ = ∑ j ∈ Finset.range (i.val+1), ∑ a, c j *
        (v a (red j) * (w a (red (i.val-j)) * term (u a) ds)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← Finset.mul_sum, H]
    _ = ∑ a, ∑ j ∈ Finset.range (i.val+1), c j *
        (v a (red j) * (w a (red (i.val-j)) * term (u a) ds)) := Finset.sum_comm
    _ = _ := by simp only [blend, Finset.sum_mul, mul_assoc, c]

theorem reorder (e : Fin n ≃ Fin n) (z : Wires R Ω n) (u : A → Row R K n)
    (h : Correct z u) :
    Correct (fun j => z (e j)) (fun a j => u a (e j)) := by
  classical
  intro d
  have hp (o : Ω) : point (fun j => z (e j)) o d =
      point z o (fun j => d (e.symm j)) := by
    unfold point
    simpa using e.prod_comp (fun j => z j o ^ (d (e.symm j)).val)
  have ht (a : A) : term (fun j => u a (e j)) d =
      term (u a) (fun j => d (e.symm j)) := by
    unfold term
    simpa using e.prod_comp (fun j => u a j (d (e.symm j)))
  simpa only [hp, ht] using h (fun j => d (e.symm j))

end

theorem scalar_bit (c : ZMod 2) : c = 0 ∨ c = 1 :=
  (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) c

end WireRows



end Problem
