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

namespace MiddlePadding

variable {V R : Type} [CommSemiring R]

/-- A decomposition of a degree-`3*m` form into products whose two degrees
both lie between `m` and `2*m`. -/
def Balanced (m : ℕ) (p : MvPolynomial V R) (ι : Type) [Fintype ι] : Prop :=
  ∃ (k : ι → ℕ) (a b : ι → MvPolynomial V R),
    (∀ i, m ≤ k i ∧ k i ≤ 2*m ∧
      (a i).IsHomogeneous (k i) ∧ (b i).IsHomogeneous (3*m - k i)) ∧
    p = ∑ i, a i * b i

/-- Homogeneity counting both the original variables and one fresh variable,
represented by the outer polynomial indeterminate. -/
def HomAt (D : ℕ) (q : Polynomial (MvPolynomial V R)) : Prop :=
  ∀ j, (q.coeff j).IsHomogeneous (D - j) ∧ (D < j → q.coeff j = 0)

/-- Equal-degree product decomposition of `Z^m * p`, with no restriction
on how either factor uses the fresh variable `Z`. -/
def Padded (m : ℕ) (p : MvPolynomial V R) (ι : Type) [Fintype ι] : Prop :=
  ∃ a b : ι → Polynomial (MvPolynomial V R),
    (∀ i, HomAt (2*m) (a i) ∧ HomAt (2*m) (b i)) ∧
    Polynomial.monomial m p = ∑ i, a i * b i

private theorem mono_hom {D j : ℕ} {a : MvPolynomial V R}
    (hj : j ≤ D) (ha : a.IsHomogeneous (D - j)) :
    HomAt D (Polynomial.monomial j a) := by
  intro t
  by_cases ht : t = j
  · subst t
    exact ⟨by simpa [Polynomial.coeff_monomial] using ha,
      fun h => (Nat.not_lt_of_ge hj h).elim⟩
  · have hz : (Polynomial.monomial j a).coeff t = 0 := by
      simp [Polynomial.coeff_monomial, ht, Ne.symm ht]
    exact ⟨by simpa only [hz] using isHomogeneous_zero V R (D - t), fun _ => hz⟩

private theorem anti_sum {M : Type} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ → M) :
    (∑ z ∈ Finset.HasAntidiagonal.antidiagonal m, g z) =
      ∑ j : Fin (m+1), g (j.val, m - j.val) := by
  classical
  have deg {z : ℕ × ℕ} (hz : z ∈ Finset.HasAntidiagonal.antidiagonal m) :
      z.1 + z.2 = m := by simpa using hz
  let ix (z : ℕ × ℕ) (hz : z ∈ Finset.HasAntidiagonal.antidiagonal m) : Fin (m+1) :=
    ⟨z.1, by have h := deg hz; omega⟩
  apply Finset.sum_bij ix
  · intro z hz
    exact Finset.mem_univ _
  · intro z hz t ht he
    have hfst : z.1 = t.1 := congrArg (fun j : Fin (m+1) => j.val) he
    have h₁ := deg hz
    have h₂ := deg ht
    exact Prod.ext hfst (by omega)
  · intro t _
    have ht := t.isLt
    have hd : t.val + (m - t.val) = m := by omega
    have hz : (t.val, m - t.val) ∈ Finset.HasAntidiagonal.antidiagonal m := by
      simpa using hd
    exact ⟨_, hz, Fin.ext rfl⟩
  · intro z hz
    have hd := deg hz
    change g z = g (z.1, m - z.1)
    apply congrArg g
    exact Prod.ext rfl (by dsimp; omega)

/-- Padding turns the middle-degree circuit cut into an equal-degree product
rank problem without increasing its number of products. Conversely, extracting
the padding coefficient costs at most `m+1` balanced products per product. -/
theorem compare_ranks (m : ℕ) (p : MvPolynomial V R) (ι : Type) [Fintype ι] :
    (Balanced m p ι → Padded m p ι) ∧
    (Padded m p ι → Balanced m p (ι × Fin (m+1))) := by
  classical
  constructor
  · rintro ⟨k, a, b, hab, he⟩
    refine ⟨fun i => Polynomial.monomial (2*m - k i) (a i),
      fun i => Polynomial.monomial (k i - m) (b i), ?_, ?_⟩
    · intro i
      obtain ⟨hlo, hhi, ha, hb⟩ := hab i
      constructor
      · apply mono_hom
        · omega
        · rwa [show 2*m - (2*m - k i) = k i by omega]
      · apply mono_hom
        · omega
        · rwa [show 2*m - (k i - m) = 3*m - k i by omega]
    · calc
        Polynomial.monomial m p = ∑ i, Polynomial.monomial m (a i * b i) := by
          rw [he]
          first
          | exact map_sum (Polynomial.monomial m) _ _
          | classical
            have aux (s : Finset ι) :
                Polynomial.monomial m (∑ i ∈ s, a i * b i) =
                  ∑ i ∈ s, Polynomial.monomial m (a i * b i) := by
              induction s using Finset.induction_on with
              | empty => simp
              | insert i s hi ih => simp [hi, Polynomial.monomial_add, ih]
            exact aux _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          obtain ⟨hlo, hhi, _, _⟩ := hab i
          have hd : 2*m - k i + (k i - m) = m := by omega
          change Polynomial.monomial m (a i * b i) =
            Polynomial.monomial (2*m - k i) (a i) * Polynomial.monomial (k i - m) (b i)
          rw [Polynomial.monomial_mul_monomial, hd]
  · rintro ⟨a, b, hab, he⟩
    refine ⟨fun t => 2*m - t.2.val,
      fun t => (a t.1).coeff t.2.val, fun t => (b t.1).coeff (m - t.2.val), ?_, ?_⟩
    · rintro ⟨i, t⟩
      have ht := t.isLt
      change m ≤ 2*m - t.val ∧ 2*m - t.val ≤ 2*m ∧
        ((a i).coeff t.val).IsHomogeneous (2*m - t.val) ∧
        ((b i).coeff (m - t.val)).IsHomogeneous (3*m - (2*m - t.val))
      refine ⟨by omega, by omega, ((hab i).1 t.val).1, ?_⟩
      rw [show 3*m - (2*m - t.val) = 2*m - (m - t.val) by omega]
      exact ((hab i).2 (m - t.val)).1
    · have sumCoeff (s : Finset ι) :
          (∑ i ∈ s, a i * b i).coeff m = ∑ i ∈ s, (a i * b i).coeff m := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih => simp only [Finset.sum_insert hi, Polynomial.coeff_add, ih]
      calc
        p = (Polynomial.monomial m p).coeff m := by simp [Polynomial.coeff_monomial]
        _ = (∑ i, a i * b i).coeff m :=
          congrArg (fun q : Polynomial (MvPolynomial V R) => q.coeff m) he
        _ = ∑ i, (a i * b i).coeff m := sumCoeff Finset.univ
        _ = ∑ i, ∑ j : Fin (m+1), (a i).coeff j.val * (b i).coeff (m - j.val) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Polynomial.coeff_mul]
          exact anti_sum m (fun z => (a i).coeff z.1 * (b i).coeff z.2)
        _ = _ := by simp only [Fintype.sum_prod_type]

end MiddlePadding



end Problem
