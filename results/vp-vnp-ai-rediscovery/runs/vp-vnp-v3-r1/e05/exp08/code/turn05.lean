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

namespace DescBuild

variable {F E V : Type} [Field F] [Field E] [Algebra F E]
local notation "A" => MvPolynomial V F

noncomputable def scale {K : Type} [Field K] :
    MvPolynomial V K →ₐ[K] Polynomial (MvPolynomial V K) :=
  aeval (fun v => Polynomial.C (X v : MvPolynomial V K) * Polynomial.X)

theorem scale_C {K : Type} [Field K] (a : K) :
    scale (C a : MvPolynomial V K) = Polynomial.C (C a) := by
  simp [scale, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem scale_X {K : Type} [Field K] (v : V) :
    scale (X v : MvPolynomial V K) = Polynomial.C (X v) * Polynomial.X := by
  simp [scale]

theorem scale_zero {K : Type} [Field K] (p : MvPolynomial V K) :
    (scale p).coeff 0 = C (constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scale_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v _ => simp [scale_X]

theorem scale_one {K : Type} [Field K] (p : MvPolynomial V K) :
    (scale p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scale_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp, scale_X]

inductive Gate (V : Type) (i : ℕ) where
  | var (v : V)
  | scalar
  | plus (j h : Fin i)
  | times (j h : Fin i)

def Valid (l : ℕ → MvPolynomial V E) (i : ℕ) : Gate V i → Prop
  | .var v => l i = X v
  | .scalar => ∃ c : E, l i = C c
  | .plus j h => l i = l j + l h
  | .times j h => l i = l j * l h

theorem choose_gates {l : ℕ → MvPolynomial V E} {s : ℕ}
    (hl : ∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : E, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) :
    ∃ G : ∀ i, Gate V i, ∀ i < s, Valid l i (G i) := by
  classical
  have H (i : ℕ) : ∃ g : Gate V i, i < s → Valid l i g := by
    by_cases hi : i < s
    · rcases hl i hi with ⟨v,h⟩ | ⟨c,h⟩ | ⟨j,hj,k,hk,h⟩ | ⟨j,hj,k,hk,h⟩
      · exact ⟨.var v, fun _ => h⟩
      · exact ⟨.scalar, fun _ => ⟨c,h⟩⟩
      · exact ⟨.plus ⟨j,hj⟩ ⟨k,hk⟩, fun _ => h⟩
      · exact ⟨.times ⟨j,hj⟩ ⟨k,hk⟩, fun _ => h⟩
    · exact ⟨.scalar, fun h => (hi h).elim⟩
  exact ⟨fun i => (H i).choose, fun i => (H i).choose_spec⟩

noncomputable def affine (a b : F) : Polynomial A :=
  Polynomial.C (C a) + Polynomial.C (C b) * Polynomial.X

noncomputable def next {i : ℕ} (a b : F) (g : Gate V i)
    (u : Fin i → ℕ → Polynomial A) : ℕ → Polynomial A
  | 0 => affine a b
  | n+1 =>
    match g with
    | .var v => if n = 0 then Polynomial.C (X v) else 0
    | .scalar => 0
    | .plus j h => u j (n+1) + u h (n+1)
    | .times j h => ∑ z ∈ Finset.range (n+2), u j z * u h (n+1-z)

theorem coeff_product {R : Type} [CommSemiring R] (p q : Polynomial R) (n : ℕ) :
    (p*q).coeff n = ∑ z ∈ Finset.range (n+1), p.coeff z * q.coeff (n-z) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun z y => p.coeff z * q.coeff y) n

noncomputable def liftRows (a b : ℕ → F) (G : ∀ i, Gate V i)
    (i : ℕ) : ℕ → Polynomial A :=
  next (a i) (b i) (G i) (fun j => liftRows a b G j.val)
termination_by i
decreasing_by exact j.isLt

noncomputable def spec (α : E) : Polynomial A →+* MvPolynomial V E :=
  Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap F E)) (C α)

theorem spec_affine (α : E) (a b : F) :
    spec (V := V) α (affine a b) = C (algebraMap F E a + algebraMap F E b * α) := by
  simp [spec, affine, Polynomial.eval₂_add, Polynomial.eval₂_mul]

theorem liftRows_correct (α : E) (a b : ℕ → F) (G : ∀ i, Gate V i)
    (l : ℕ → MvPolynomial V E) (s : ℕ)
    (hv : ∀ i < s, Valid l i (G i))
    (hc : ∀ i < s, constantCoeff (l i) = algebraMap F E (a i) + algebraMap F E (b i) * α)
    (i : ℕ) (hi : i < s) (k : ℕ) :
    spec α (liftRows a b G i k) = (scale (l i)).coeff k := by
  induction i using Nat.strong_induction_on generalizing k with
  | ind i ih =>
    rw [liftRows]
    cases k with
    | zero => rw [next, spec_affine, scale_zero, hc i hi]
    | succ n =>
      have hg := hv i hi
      cases he : G i with
      | var v =>
        rw [he] at hg
        change l i = X v at hg
        rw [hg, scale_X]
        cases n <;> simp [next, spec, Polynomial.coeff_mul_X, Polynomial.coeff_C]
      | scalar =>
        rw [he] at hg
        obtain ⟨c, hc'⟩ := hg
        rw [hc', scale_C]
        simp [next, Polynomial.coeff_C]
      | plus j h =>
        rw [he] at hg
        change l i = l j + l h at hg
        simp [next, hg, ih j j.isLt (j.isLt.trans hi), ih h h.isLt (h.isLt.trans hi)]
      | times j h =>
        rw [he] at hg
        change l i = l j * l h at hg
        simp [next, hg, coeff_product, ih j j.isLt (j.isLt.trans hi),
          ih h h.isLt (h.isLt.trans hi)]

theorem degree_sum {ι : Type} (t : Finset ι) (f : ι → Polynomial A) (D : ℕ)
    (h : ∀ x ∈ t, (f x).natDegree ≤ D) : (∑ x ∈ t, f x).natDegree ≤ D := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem affine_degree (a b : F) : (affine (V := V) a b).natDegree ≤ 1 := by
  unfold affine
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact Polynomial.natDegree_mul_le.trans (by simp)

theorem liftRows_degree (a b : ℕ → F) (G : ∀ i, Gate V i) (i k : ℕ) :
    (liftRows a b G i k).natDegree ≤ (i+1)*k+1 := by
  induction i using Nat.strong_induction_on generalizing k with
  | ind i ih =>
    rw [liftRows]
    cases k with
    | zero => simpa [next] using affine_degree (V := V) (a i) (b i)
    | succ n =>
      have hp (j : Fin i) (k : ℕ) :
          (liftRows a b G j k).natDegree ≤ i*k+1 :=
        (ih j j.isLt k).trans (Nat.add_le_add_right (Nat.mul_le_mul_right k j.isLt) 1)
      cases he : G i with
      | var v => cases n <;> simp [next]
      | scalar => simp [next]
      | plus j h =>
        simp only [next]
        apply (Polynomial.natDegree_add_le _ _).trans
        exact (max_le (hp j _) (hp h _)).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ i)) 1)
      | times j h =>
        simp only [next]
        apply degree_sum
        intro z hz
        have hle := Finset.mem_range.mp hz
        apply Polynomial.natDegree_mul_le.trans
        apply (Nat.add_le_add (hp j _) (hp h _)).trans
        calc
          _ = i * (z + (n+1-z)) + 2 := by ring
          _ ≤ (i+1)*(n+1)+1 := by rw [show z+(n+1-z) = n+1 by omega]; nlinarith

theorem scale_monomial_degree {K : Type} [Field K] (d : V →₀ ℕ) (c : K) :
    (scale (monomial d c)).natDegree ≤ d.sum (fun _ n => n) := by
  rw [scale, aeval_monomial, Polynomial.algebraMap_apply]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, Nat.zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro v _
  apply Polynomial.natDegree_pow_le.trans
  calc
    _ ≤ d v * (0+1) := Nat.mul_le_mul_left _ (Polynomial.natDegree_mul_le.trans (by simp))
    _ = _ := by simp

theorem scale_image_degree (f : A) :
    (scale (MvPolynomial.map (algebraMap F E) f)).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, MvPolynomial.map_monomial]
  apply degree_sum
  intro z hz
  exact (scale_monomial_degree _ _).trans (le_totalDegree hz)

theorem coeff_sum' {ι R : Type} [CommSemiring R] (I : Finset ι) (u : ι → Polynomial R)
    (t : ℕ) : (∑ x ∈ I, u x).coeff t = ∑ x ∈ I, (u x).coeff t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

theorem expand' {R : Type} [CommSemiring R] (p : Polynomial R) (B : ℕ) (hp : p.natDegree ≤ B) :
    p = ∑ t ∈ Finset.range (B+1), Polynomial.C (p.coeff t) * Polynomial.X^t := by
  classical
  ext t
  rw [coeff_sum']
  by_cases ht : t ∈ Finset.range (B+1)
  · rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj
      simp [Polynomial.coeff_C_mul_X_pow, hj, Ne.symm hj]
    · simp [ht]
  · have hlt : p.natDegree < t := by
      simp only [Finset.mem_range] at ht
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ t := fun e => ht (e ▸ hj)
    simp [Polynomial.coeff_C_mul_X_pow, hne, Ne.symm hne]

theorem eval_padded {R : Type} [CommSemiring R] (p : Polynomial R) (B : ℕ) (hp : p.natDegree ≤ B) :
    p.eval 1 = ∑ t ∈ Finset.range (B+1), p.coeff t := by
  have h := congrArg (Polynomial.evalRingHom (1:R)) (expand' p B hp)
  simpa only [map_sum, map_mul, map_pow, Polynomial.evalRingHom_apply, Polynomial.eval_C,
    Polynomial.eval_X, one_pow, mul_one] using h

theorem spec_padded (α : E) (p : Polynomial A) (B : ℕ) (hp : p.natDegree ≤ B) :
    spec α p = ∑ t ∈ Finset.range (B+1), C (α^t) *
      MvPolynomial.map (algebraMap F E) (p.coeff t) := by
  have h := congrArg (spec (F := F) (V := V) α) (expand' p B hp)
  simp only [map_sum, map_mul, map_pow] at h
  simpa [spec, mul_comm] using h

theorem retract_exists : ∃ φ : E →ₗ[F] F, φ 1 = 1 := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F E))
  exact ⟨φ, by simpa using LinearMap.congr_fun hφ 1⟩

theorem reconstruct {ι : Type} (I : Finset ι) (w : ι → E)
    (q : ι → A) (f : A) (φ : E →ₗ[F] F) (hφ : φ 1 = 1)
    (he : MvPolynomial.map (algebraMap F E) f =
      ∑ i ∈ I, C (w i) * MvPolynomial.map (algebraMap F E) (q i)) :
    f = ∑ i ∈ I, C (φ (w i)) * q i := by
  classical
  ext d
  have h := congrArg (fun p : MvPolynomial V E => φ (p.coeff d)) he
  have hr (a : F) (b : E) : φ (b * algebraMap F E a) = a * φ b := by
    rw [mul_comm, ← Algebra.smul_def, φ.map_smul]
    rfl
  have h1 (a : F) : φ (algebraMap F E a) = a := by simpa [hφ] using hr a 1
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    h1, map_sum, hr] at h ⊢
  simpa only [mul_comm] using h

def rect (d B : ℕ) := Finset.range (d+1) ×ˢ Finset.range (B+1)

theorem output_formula (α : E) (a b : ℕ → F) (G : ∀ i, Gate V i)
    (l : ℕ → MvPolynomial V E) (s : ℕ)
    (hv : ∀ i < s, Valid l i (G i))
    (hc : ∀ i < s, constantCoeff (l i) = algebraMap F E (a i) + algebraMap F E (b i) * α)
    (o : ℕ) (ho : o < s) (f : A) (hout : l o = MvPolynomial.map (algebraMap F E) f)
    (d B : ℕ) (hd : f.totalDegree ≤ d) (hB : s*d+1 ≤ B) :
    ∃ φ : E →ₗ[F] F, f = ∑ kt ∈ rect d B,
      C (φ (α ^ kt.2)) * ((liftRows a b G o kt.1).coeff kt.2) := by
  obtain ⟨φ,hφ⟩ := retract_exists (E := E) (F := F)
  refine ⟨φ, reconstruct (rect d B) (fun kt => α^kt.2)
    (fun kt => (liftRows a b G o kt.1).coeff kt.2) f φ hφ ?_⟩
  rw [rect, Finset.sum_product]
  calc
    _ = (scale (l o)).eval 1 := by rw [scale_one, hout]
    _ = _ := eval_padded _ d (by rw [hout]; exact (scale_image_degree f).trans hd)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← liftRows_correct α a b G l s hv hc o ho k]
      apply spec_padded
      exact (liftRows_degree _ _ _ _ _).trans ((Nat.add_le_add_right
        (Nat.mul_le_mul ho (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) 1).trans hB)

end DescBuild



end Problem
