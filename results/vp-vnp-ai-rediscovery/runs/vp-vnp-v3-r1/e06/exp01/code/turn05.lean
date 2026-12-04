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

def LabelledSteps {A : Type*} [CommSemiring A] (s : ℕ)
    (p : ℕ → A) (w : ℕ → ℕ) : Prop :=
  ∀ k < s, w k ≤ 1 ∨
    (∃ i < k, ∃ j < k, w i = w k ∧ w j = w k ∧ p k = p i + p j) ∨
    (∃ i < k, ∃ j < k, w k = w i + w j ∧ p k = p i * p j)

def BalancedGate (s d : ℕ) (w : ℕ → ℕ) (i : ℕ) : Prop :=
  i < s ∧ d ≤ 3 * w i ∧ 3 * w i ≤ 2 * d

theorem balanced_frontier {A : Type*} [CommSemiring A]
    {s d : ℕ} (hd : 2 ≤ d) {p : ℕ → A} {w : ℕ → ℕ}
    (steps : LabelledSteps s p w) :
    ∀ k < s, d ≤ 3 * w k →
      p k ∈ Ideal.span (p '' {i | BalancedGate s d w i}) := by
  let I := Ideal.span (p '' {i | BalancedGate s d w i})
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hw
    change p k ∈ I
    by_cases hm : 3 * w k ≤ 2 * d
    · exact Ideal.subset_span ⟨k, ⟨hk, hw, hm⟩, rfl⟩
    rcases steps k hk with hsmall | ⟨i, hi, j, hj, hwi, hwj, he⟩ |
      ⟨i, hi, j, hj, hwij, he⟩
    · omega
    · rw [he]
      exact I.add_mem (ih i hi (by omega) (by omega)) (ih j hj (by omega) (by omega))
    · rw [he]
      by_cases h : d ≤ 3 * w j
      · exact I.mul_mem_left _ (ih j hj (by omega) h)
      · rw [mul_comm]
        exact I.mul_mem_left _ (ih i hi (by omega) (by omega))

section Balanced
variable {F V : Type} [Field F]

def HasBalancedProducts (p : MvPolynomial V F) (d r : ℕ) : Prop :=
  ∃ (w : Fin r → ℕ) (a b : Fin r → MvPolynomial V F),
    (∀ t, d ≤ 3 * w t ∧ 3 * w t ≤ 2 * d ∧
      (a t).IsHomogeneous (w t) ∧ (b t).IsHomogeneous (d - w t)) ∧
    p = ∑ t, a t * b t

abbrev MidIdx (s d : ℕ) (w : ℕ → ℕ) :=
  {i : Fin s // d ≤ 3 * w i ∧ 3 * w i ≤ 2 * d}

def FrontRep {J : Type} [Fintype J] (g : J → MvPolynomial V F) (u : J → ℕ)
    (x : MvPolynomial V F) (m : ℕ) : Prop :=
  ∃ c : J → MvPolynomial V F,
    (∀ i, (c i).IsHomogeneous (m - u i) ∧ (m < u i → c i = 0)) ∧
    x = ∑ i, g i * c i

section Reps
variable {J : Type} [Fintype J] {g : J → MvPolynomial V F} {u : J → ℕ}
    {x y : MvPolynomial V F} {m e : ℕ}

theorem FrontRep.gen (g : J → MvPolynomial V F) (u : J → ℕ) (t : J) :
    FrontRep g u (g t) (u t) := by
  classical
  refine ⟨fun i => if i = t then 1 else 0, ?_, ?_⟩
  · intro i
    by_cases h : i = t
    · subst i
      simp [isHomogeneous_one]
    · simp [h, isHomogeneous_zero]
  · simp [mul_ite]

theorem FrontRep.add (hx : FrontRep g u x m) (hy : FrontRep g u y m) :
    FrontRep g u (x + y) m := by
  obtain ⟨a, ha, he⟩ := hx
  obtain ⟨b, hb, hf⟩ := hy
  refine ⟨fun i => a i + b i, fun i => ⟨(ha i).1.add (hb i).1, fun hi => ?_⟩, ?_⟩
  · change a i + b i = 0
    rw [(ha i).2 hi, (hb i).2 hi, add_zero]
  · rw [he, hf]
    simp only [mul_add, Finset.sum_add_distrib]

theorem FrontRep.mul (hx : FrontRep g u x m) (hy : y.IsHomogeneous e) :
    FrontRep g u (x * y) (m + e) := by
  obtain ⟨a, ha, he⟩ := hx
  refine ⟨fun i => a i * y, ?_, ?_⟩
  · intro i
    obtain ⟨hh, hz⟩ := ha i
    by_cases h : m < u i
    · simp [hz h, isHomogeneous_zero]
    · refine ⟨?_, fun hi => False.elim (by omega)⟩
      rw [show m + e - u i = (m - u i) + e by omega]
      exact hh.mul hy
  · rw [he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
end Reps

theorem frontier_rep {s d : ℕ} (hd : 2 ≤ d) {p : ℕ → MvPolynomial V F}
    {w : ℕ → ℕ} (steps : LabelledSteps s p w)
    (hom : ∀ i < s, (p i).IsHomogeneous (w i)) :
    ∀ k < s, d ≤ 3 * w k →
      FrontRep (fun i : MidIdx s d w => p i.1) (fun i => w i.1) (p k) (w k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hw
    by_cases hm : 3 * w k ≤ 2 * d
    · exact FrontRep.gen (fun i : MidIdx s d w => p i.1) (fun i => w i.1)
        ⟨⟨k, hk⟩, hw, hm⟩
    rcases steps k hk with hsmall | ⟨i, hi, j, hj, hwi, hwj, he⟩ |
      ⟨i, hi, j, hj, hwij, he⟩
    · omega
    · have ha := ih i hi (by omega) (by omega)
      have hb := ih j hj (by omega) (by omega)
      rw [hwi] at ha
      rw [hwj] at hb
      rw [he]
      exact ha.add hb
    · rw [he, hwij]
      by_cases hh : d ≤ 3 * w i
      · exact (ih i hi (by omega) hh).mul (hom j (by omega))
      · rw [mul_comm (p i), Nat.add_comm (w i)]
        exact (ih j hj (by omega) (by omega)).mul (hom i (by omega))

theorem balanced_products_of_labelled {s d k : ℕ} (hd : 2 ≤ d) {p : ℕ → MvPolynomial V F}
    {w : ℕ → ℕ} (steps : LabelledSteps s p w)
    (hom : ∀ i < s, (p i).IsHomogeneous (w i)) (hk : k < s) (hw : w k = d) :
    ∃ r ≤ s, HasBalancedProducts (p k) d r := by
  classical
  let J := MidIdx s d w
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  obtain ⟨c, hc, he⟩ := frontier_rep hd steps hom k hk (by omega)
  refine ⟨Fintype.card J, ?_, fun i => w (e i).1, fun i => p (e i).1,
    fun i => c (e i), ?_, ?_⟩
  · simpa using Fintype.card_le_of_injective (fun i : J => i.1) Subtype.val_injective
  · intro i
    refine ⟨(e i).2.1, (e i).2.2, hom _ (e i).1.isLt, ?_⟩
    simpa only [hw] using (hc (e i)).1
  · exact he.trans (e.sum_comp (fun j : J => p j.1 * c j)).symm

noncomputable def grad0 (p : MvPolynomial V F) (i : V) : F :=
  eval (fun _ => 0) (pderiv i p)

noncomputable def hess0 (p : MvPolynomial V F) (i j : V) : F :=
  eval (fun _ => 0) (pderiv i (pderiv j p))

theorem hess0_mul {a b : MvPolynomial V F}
    (ha : eval (fun _ => 0) a = 0) (hb : eval (fun _ => 0) b = 0) (i j : V) :
    hess0 (a*b) i j = grad0 a i * grad0 b j + grad0 b i * grad0 a j := by
  have hca : constantCoeff a = 0 := by simpa using ha
  have hcb : constantCoeff b = 0 := by simpa using hb
  simp [hess0, grad0, Derivation.leibniz, smul_eq_mul, hca, hcb]
  ring

theorem hess0_triple {a b c : MvPolynomial V F}
    (ha : eval (fun _ => 0) a = 0) (hb : eval (fun _ => 0) b = 0)
    (hc : eval (fun _ => 0) c = 0) (i j : V) :
    hess0 ((a*b)*c) i j = 0 := by
  have hca : constantCoeff a = 0 := by simpa using ha
  have hcb : constantCoeff b = 0 := by simpa using hb
  have hab : eval (fun _ => 0) (a*b) = 0 := by rw [map_mul, ha, zero_mul]
  have hg (k : V) : grad0 (a*b) k = 0 := by
    simp [grad0, Derivation.leibniz, smul_eq_mul, hca, hcb]
  simp only [hess0_mul hab hc, hg, zero_mul, mul_zero, add_zero]

theorem hess0_sum {T : Type} [Fintype T] (f : T → MvPolynomial V F) (i j : V) :
    hess0 (∑ t, f t) i j = ∑ t, hess0 (f t) i j := by
  classical
  simp [hess0, map_sum]

noncomputable def pairQuad (F : Type) [Field F] (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∑ t : Fin n, X (.inl t) * X (.inr t)

theorem grad0_X (v i : V) [DecidableEq V] :
    grad0 (X v : MvPolynomial V F) i = if v = i then 1 else 0 := by
  by_cases h : v = i
  · subst i
    simp [grad0, pderiv_X]
  · simp [grad0, pderiv_X, h]

theorem hess0_XX (u v i j : V) [DecidableEq V] :
    hess0 (X u * X v : MvPolynomial V F) i j =
      (if u = i then 1 else 0) * (if v = j then 1 else 0) +
      (if v = i then 1 else 0) * (if u = j then 1 else 0) := by
  rw [hess0_mul (by simp) (by simp)]
  simp only [grad0_X]

theorem hess0_pairQuad (n : ℕ) (i j : Fin n ⊕ Fin n) :
    hess0 (pairQuad F n) i (Sum.swap j) =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) i j := by
  classical
  rw [pairQuad, hess0_sum]
  cases i <;> cases j <;> simp [hess0_XX, Matrix.one_apply, mul_ite, eq_comm]

theorem pairQuad_lower {n r : ℕ}
    (a b : Fin r → MvPolynomial (Fin n ⊕ Fin n) F)
    (ha : ∀ t, eval (fun _ => 0) (a t) = 0) (hb : ∀ t, eval (fun _ => 0) (b t) = 0)
    (he : pairQuad F n = ∑ t, a t * b t) : n ≤ r := by
  classical
  let A : Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) F := fun i q =>
    Sum.elim (fun t => grad0 (a t) i) (fun t => grad0 (b t) i) q
  let B : Matrix (Fin r ⊕ Fin r) (Fin n ⊕ Fin n) F := fun q j =>
    Sum.elim (fun t => grad0 (b t) (Sum.swap j)) (fun t => grad0 (a t) (Sum.swap j)) q
  have hid : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) = A * B := by
    ext i j
    rw [← hess0_pairQuad, he, hess0_sum]
    change _ = ∑ q, A i q * B q j
    rw [Fintype.sum_sum_type]
    simp only [A, B, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => hess0_mul (ha t) (hb t) i (Sum.swap j)
  have h := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [← hid, Matrix.rank_one] at h
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem linear_origin {p : MvPolynomial V F} (hp : p.IsHomogeneous 1) :
    eval (fun _ => 0) p = 0 := by
  change eval (0 : V → F) p = 0
  rw [eval_zero, constantCoeff_eq]
  exact hp.coeff_eq_zero (by simp)

theorem pairQuad_balanced_min (n : ℕ) :
    IsLeast {r | HasBalancedProducts (pairQuad F n) 2 r} n := by
  constructor
  · refine ⟨fun _ => 1, fun t => X (.inl t), fun t => X (.inr t), ?_, rfl⟩
    intro t
    exact ⟨by change 2 ≤ 3; decide, by change 3 ≤ 4; decide,
      isHomogeneous_X _ _, isHomogeneous_X _ _⟩
  · rintro r ⟨w, a, b, hab, he⟩
    have hlin (t : Fin r) : (a t).IsHomogeneous 1 ∧ (b t).IsHomogeneous 1 := by
      obtain ⟨hl, hu, ha, hb⟩ := hab t
      have h : w t = 1 := by omega
      rw [h] at ha hb
      exact ⟨ha, hb⟩
    exact pairQuad_lower a b (fun t => linear_origin (hlin t).1)
      (fun t => linear_origin (hlin t).2) he

theorem pairQuad_labelled_lower {n s k : ℕ}
    {p : ℕ → MvPolynomial (Fin n ⊕ Fin n) F} {w : ℕ → ℕ}
    (steps : LabelledSteps s p w) (hom : ∀ i < s, (p i).IsHomogeneous (w i))
    (hk : k < s) (hw : w k = 2) (he : p k = pairQuad F n) : n ≤ s := by
  obtain ⟨r, hrs, hr⟩ := balanced_products_of_labelled (d := 2) (by decide) steps hom hk hw
  rw [he] at hr
  exact ((pairQuad_balanced_min (F := F) n).2 hr).trans hrs
end Balanced



end Problem
