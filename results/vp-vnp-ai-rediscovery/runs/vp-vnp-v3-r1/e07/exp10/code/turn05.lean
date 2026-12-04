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

theorem pencil_counts (m b : ℕ) (c : Fin m → ℕ)
    (hw : b + (∑ i, c i * 2 ^ (i : ℕ)) + 1 = 2 ^ m)
    (hc : b + ∑ i, c i ≤ m) :
    b + ∑ i, c i = m ∧ (b = 0 → ∀ i, c i = 1) := by
  induction m generalizing b with
  | zero => exact ⟨Nat.le_zero.mp hc, fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    let t (i : Fin m) := c i.succ
    rw [Fin.sum_univ_succ] at hw hc ⊢
    have hw' : b + c 0 + (∑ i, t i * 2 ^ (i : ℕ)) * 2 + 1 = 2 ^ m * 2 := by
      simpa only [t, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        ← Nat.mul_assoc, ← Finset.sum_mul, Nat.add_assoc] using hw
    change b + (c 0 + ∑ i, t i) ≤ m + 1 at hc
    let k := (b + c 0) / 2
    have hpar : b + c 0 = 2 * k + 1 := by dsimp [k]; omega
    have htw : k + (∑ i, t i * 2 ^ (i : ℕ)) + 1 = 2 ^ m := by omega
    have htc : k + ∑ i, t i ≤ m := by omega
    obtain ⟨heq, hall⟩ := ih k t htw htc
    have hk : k = 0 := by omega
    change b + (c 0 + ∑ i, t i) = m + 1 ∧ _
    refine ⟨by omega, fun hb i => ?_⟩
    exact Fin.cases (by omega : c 0 = 1) (fun j => hall hk j) i

theorem pencil_weight_iff (m : ℕ) (f : Fin m → Fin m) :
    (∑ i, 2 ^ (f i : ℕ)) = 2 ^ m - 1 ↔ Function.Bijective f := by
  classical
  let c (j : Fin m) : ℕ := ∑ i, if f i = j then 1 else 0
  have count_weight (w : Fin m → ℕ) :
      (∑ j, c j * w j) = ∑ i, w (f i) := by
    simp only [c, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  constructor
  · intro h
    have hpos : 0 < 2 ^ m := pow_pos (by decide) _
    have hw := count_weight (fun j => 2 ^ (j : ℕ))
    have hc : ∑ j, c j = m := by simpa using count_weight (fun _ => 1)
    have hall := (pencil_counts m 0 c (by simpa only [Nat.zero_add] using
      (show (∑ i, c i * 2 ^ (i : ℕ)) + 1 = 2 ^ m by omega))
      (by omega)).2 rfl
    have hs : Function.Surjective f := by
      intro j
      by_contra! hmiss
      have hz : c j = 0 := by simp [c, hmiss]
      have := hall j
      omega
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · intro h
    calc
      _ = ∑ j : Fin m, (2 : ℕ) ^ (j : ℕ) :=
        (Equiv.ofBijective f h).sum_comp (fun j => (2 : ℕ) ^ (j : ℕ))
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j)]
        simpa using Nat.geomSum_eq (m := 2) (by decide) m

theorem pencil_prod_monomial {R I : Type*} [CommSemiring R] (s : Finset I)
    (w : I → ℕ) (a : I → R) :
    (∏ i ∈ s, Polynomial.monomial (w i) (a i)) =
      Polynomial.monomial (∑ i ∈ s, w i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact (map_one (Polynomial.C : R →+* Polynomial R)).symm
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      Polynomial.monomial_mul_monomial]

theorem pencil_sign_trivial {R : Type*} [Ring R] [CharP R 2]
    (u : ℤˣ) (x : R) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def, CharTwo.neg_eq]

theorem pencil_det_coeff {R : Type*} [CommRing R] [CharP R 2] (m : ℕ)
    (a : Fin m → Fin m → Fin m → R) :
    (Matrix.det (Matrix.of fun i j : Fin m =>
      ∑ k : Fin m, Polynomial.monomial (2 ^ (k : ℕ)) (a i j k))).coeff (2 ^ m - 1) =
      ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
        ∏ i : Fin m, a (σ i) i (τ i) := by
  classical
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply, pencil_sign_trivial, Fintype.prod_sum, pencil_prod_monomial,
    Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  let W (f : Fin m → Fin m) : R := ∏ i, a (σ i) i (f i)
  calc
    _ = ∑ f : Fin m → Fin m, if Function.Bijective f then W f else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases h : Function.Bijective f
      · rw [if_pos h, (pencil_weight_iff m f).mpr h, Polynomial.coeff_monomial_same]
      · have hn := (pencil_weight_iff m f).not.mpr h
        rw [if_neg h]
        simp [Polynomial.coeff_monomial, Ne.symm hn, hn]
    _ = _ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij'
        (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
        (fun (τ : Equiv.Perm (Fin m)) _ => ⇑τ)
        (fun _ _ => Finset.mem_univ _)
        (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.bijective⟩)
        (fun _ _ => rfl) (fun _ _ => Equiv.ext fun _ => rfl) (fun _ _ => rfl)

def pencilEdges {m : ℕ} (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :
    Finset (Fin m × Fin m × Fin m) :=
  Finset.univ.image fun i => (p.1 i, i, p.2 i)

theorem pencilEdges_inj (m : ℕ) : Function.Injective (@pencilEdges m) := by
  intro p q hpq
  have he (i : Fin m) : p.1 i = q.1 i ∧ p.2 i = q.2 i := by
    have hm : (p.1 i, i, p.2 i) ∈ pencilEdges p :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [hpq] at hm
    unfold pencilEdges at hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have hji : j = i := congrArg (fun z : Fin m × Fin m × Fin m => z.2.1) hj
    subst j
    exact ⟨(congrArg Prod.fst hj).symm,
      (congrArg (fun z : Fin m × Fin m × Fin m => z.2.2) hj).symm⟩
  exact Prod.ext (Equiv.ext fun i => (he i).1) (Equiv.ext fun i => (he i).2)

theorem pencilEdges_card (m : ℕ) :
    (Finset.univ.image (@pencilEdges m)).card = m.factorial * m.factorial := by
  rw [Finset.card_image_of_injective _ (pencilEdges_inj m), Finset.card_univ]
  simp [Fintype.card_perm]

example : (Finset.univ.image (@pencilEdges 3)).card = 36 := by
  rw [pencilEdges_card]
  decide



end Problem
