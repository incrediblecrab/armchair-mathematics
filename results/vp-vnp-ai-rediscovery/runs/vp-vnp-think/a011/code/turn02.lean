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

noncomputable def sparseCubeRule {A : Type*} [CommRing A] (t : A) :
    (r k : ℕ) → ((Fin r → A) → A) → A
  | 0, _, f => f Fin.elim0
  | r + 1, 0, f =>
      sparseCubeRule t r 0 (fun z => f (Fin.cons t z))
  | r + 1, k + 1, f =>
      sparseCubeRule t r (k + 1) (fun z => f (Fin.cons t z)) +
        ((1 - t) * sparseCubeRule t r k (fun z => f (Fin.cons 0 z)) +
          t * sparseCubeRule t r k (fun z => f (Fin.cons 1 z)) -
          sparseCubeRule t r k (fun z => f (Fin.cons t z)))

private theorem sparseRule_scale {A : Type*} [CommRing A] (t : A)
    (r k : ℕ) (a : A) (f : (Fin r → A) → A) :
    sparseCubeRule t r k (fun z => a * f z) = a * sparseCubeRule t r k f := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    cases k <;> simp only [sparseCubeRule, ih] <;> ring

private theorem sparseRule_sum {A D : Type*} [CommRing A] (t : A)
    (r k : ℕ) (s : Finset D) (f : D → (Fin r → A) → A) :
    sparseCubeRule t r k (fun z => ∑ d ∈ s, f d z) =
      ∑ d ∈ s, sparseCubeRule t r k (f d) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    cases k <;>
      simp only [sparseCubeRule, ih, Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]

private theorem sparseRule_moment {A : Type*} [CommRing A] (t : A)
    (r k : ℕ) (d : Fin r → ℕ)
    (h : (∑ i, if 1 < d i then 1 else 0) ≤ k) :
    sparseCubeRule t r k (fun z => ∏ i, z i ^ d i) =
      ∏ i, if d i = 0 then 1 else t := by
  induction r generalizing k with
  | zero => simp [sparseCubeRule]
  | succ r ih =>
    let f : (Fin r → A) → A := fun z => ∏ i, z i ^ d i.succ
    have head_eq (u : A) :
        (fun z : Fin r → A => ∏ i, (Fin.cons u z : Fin (r+1) → A) i ^ d i) =
          (fun z => u ^ d 0 * f z) := by
      funext z
      simp [Fin.prod_univ_succ, f]
    rw [Fin.sum_univ_succ] at h
    rw [Fin.prod_univ_succ (fun i : Fin (r+1) => if d i = 0 then (1 : A) else t)]
    have tail_eq (j : ℕ) (hj : (∑ i : Fin r, if 1 < d i.succ then 1 else 0) ≤ j) :
        sparseCubeRule t r j f = ∏ i : Fin r, if d i.succ = 0 then 1 else t :=
      ih (k := j) (d := fun i => d i.succ) hj
    have big := tail_eq k (by omega)
    cases k with
    | zero =>
      have hn : ¬ 1 < d 0 := by
        intro hn
        simp only [if_pos hn] at h
        omega
      simp only [sparseCubeRule, head_eq, sparseRule_scale, big]
      rcases (show d 0 = 0 ∨ d 0 = 1 by omega) with hz | ho <;> simp [*]
    | succ k =>
      by_cases hn : 1 < d 0
      · have small := tail_eq k (by simp only [if_pos hn] at h; omega)
        have hne : d 0 ≠ 0 := by omega
        simp only [sparseCubeRule, head_eq, sparseRule_scale, big, small]
        simp [hne]
      · simp only [sparseCubeRule, head_eq, sparseRule_scale, big]
        rcases (show d 0 = 0 ∨ d 0 = 1 by omega) with hz | ho
        · simp [hz] <;> ring
        · simp [ho]

private theorem sparseRule_expand {R A : Type*} [CommRing R] [CommRing A]
    {r : ℕ} (φ : R →+* A) (z : Fin r → A) (p : MvPolynomial (Fin r) R) :
    MvPolynomial.eval₂Hom φ z p =
      ∑ d ∈ p.support, φ (p.coeff d) * ∏ i, z i ^ d i := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  change MvPolynomial.eval₂ φ z (MvPolynomial.monomial d (p.coeff d)) = _
  rw [MvPolynomial.eval₂_monomial]
  apply congrArg (φ (p.coeff d) * ·)
  change (∏ i ∈ d.support, z i ^ d i) = _
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have hdi : d i = 0 := by simpa using hi
  simp [hdi]

theorem sparseCubeRule_eq_diagonal {R A : Type*} [CommRing R] [CommRing A]
    (φ : R →+* A) (t : A) (r k : ℕ) (p : MvPolynomial (Fin r) R)
    (h : ∀ d ∈ p.support, (∑ i, if 1 < d i then 1 else 0) ≤ k) :
    sparseCubeRule t r k (fun z => MvPolynomial.eval₂Hom φ z p) =
      ∑ d ∈ p.support, φ (p.coeff d) * ∏ i, if d i = 0 then 1 else t := by
  classical
  let m (d : Fin r →₀ ℕ) (z : Fin r → A) := φ (p.coeff d) * ∏ i, z i ^ d i
  have he : (fun z => MvPolynomial.eval₂Hom φ z p) =
      (fun z : Fin r → A => ∑ d ∈ p.support, m d z) :=
    funext fun z => sparseRule_expand φ z p
  rw [he, sparseRule_sum t r k p.support m]
  apply Finset.sum_congr rfl
  intro d hd
  dsimp only [m]
  rw [sparseRule_scale, sparseRule_moment t r k d (h d hd)]

private theorem sparseRule_topMoment {R : Type*} [CommRing R] [CharP R 2]
    {r : ℕ} (d : Fin r → ℕ) (c : R) :
    (Polynomial.C c * ∏ i, if d i = 0 then 1 else (Polynomial.X : Polynomial R)).coeff r =
      ∑ e : Fin r → Bool, c * ∏ i, (if e i then (1 : R) else 0) ^ d i := by
  classical
  have hsep :
      (∏ i, ∑ b : Bool, (if b then (1 : R) else 0) ^ d i) =
        ∑ e : Fin r → Bool, ∏ i, (if e i then (1 : R) else 0) ^ d i := by
    first
    | exact Fintype.prod_sum _
    | exact Fintype.prod_sum (fun i b => (if b then (1 : R) else 0) ^ d i)
    | simpa using Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset Bool))
        (fun i b => (if b then (1 : R) else 0) ^ d i)
    | exact?
  have htwo : (2 : R) = 0 := by
    simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1 : R)
  have hb (m : ℕ) :
      (∑ b : Bool, (if b then (1 : R) else 0) ^ m) = if m = 0 then 0 else 1 := by
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    by_cases hm : m = 0 <;> simp [hu, hm, htwo]
  rw [← Finset.mul_sum, ← hsep, Polynomial.coeff_C_mul]
  simp only [hb]
  apply congrArg (c * ·)
  by_cases hall : ∀ i, d i ≠ 0
  · simp [hall]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp hall
    have hz : d i = 0 := by simpa using hi
    have hr : (∏ j, if d j = 0 then (0 : R) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])
    rw [hr]
    let u := Finset.univ.filter fun j : Fin r => d j ≠ 0
    have hu : u < Finset.univ := lt_of_le_of_ne (Finset.subset_univ _) (by
      intro he
      have hiu : i ∈ u := by rw [he]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hiu).2 hz)
    have hlt : u.card < r := by simpa using Finset.card_lt_card hu
    have hp : (∏ j, if d j = 0 then 1 else (Polynomial.X : Polynomial R)) =
        Polynomial.X ^ u.card := by
      calc
        _ = ∏ _j ∈ u, (Polynomial.X : Polynomial R) := by
          unfold u
          rw [Finset.prod_filter]
          apply Finset.prod_congr rfl
          intro j _
          by_cases hj : d j = 0 <;> simp [hj]
        _ = _ := by simp
    rw [hp]
    simp [Polynomial.coeff_X_pow, Nat.ne_of_gt hlt]

private theorem sparseRule_coeff_sum {R D : Type*} [CommRing R]
    (s : Finset D) (q : D → Polynomial R) (n : ℕ) :
    (∑ d ∈ s, q d).coeff n = ∑ d ∈ s, (q d).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem sparse_nonlinearity_boolean_sum_char_two {R : Type*} [CommRing R] [CharP R 2]
    (r k : ℕ) (p : MvPolynomial (Fin r) R)
    (h : ∀ d ∈ p.support, (∑ i, if 1 < d i then 1 else 0) ≤ k) :
    (sparseCubeRule (Polynomial.X : Polynomial R) r k
      (fun z => MvPolynomial.eval₂Hom Polynomial.C z p)).coeff r =
      ∑ e : Fin r → Bool,
        MvPolynomial.eval₂Hom (RingHom.id R) (fun i => if e i then 1 else 0) p := by
  classical
  rw [sparseCubeRule_eq_diagonal Polynomial.C (Polynomial.X : Polynomial R) r k p h,
    sparseRule_coeff_sum]
  calc
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool,
          p.coeff d * ∏ i, (if e i then (1 : R) else 0) ^ d i := by
      apply Finset.sum_congr rfl
      intro d _
      exact sparseRule_topMoment d (p.coeff d)
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support,
          p.coeff d * ∏ i, (if e i then (1 : R) else 0) ^ d i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      exact (sparseRule_expand (RingHom.id R) (fun i => if e i then (1 : R) else 0) p).symm



end Problem
