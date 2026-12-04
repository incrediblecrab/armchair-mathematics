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

namespace BlockCircuit

variable {B V R : Type} [DecidableEq B] [CommSemiring R]

noncomputable def mask (S : Finset B) : B →₀ ℕ :=
  Finsupp.indicator S (fun _ _ => 1)

theorem mask_apply (S : Finset B) (i : B) : mask S i = if i ∈ S then 1 else 0 := by
  by_cases h : i ∈ S
  · simp [mask, Finsupp.indicator_of_mem h, h]
  · simp [mask, Finsupp.indicator_of_notMem h, h]

@[simp] theorem mask_support (S : Finset B) : (mask S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff, mask_apply]

theorem mask_inj : Function.Injective (mask (B := B)) := by
  intro S T h
  simpa using congrArg Finsupp.support h

theorem mask_empty : mask (∅ : Finset B) = 0 := by
  ext i
  simp [mask_apply]

theorem mask_single (i : B) : mask {i} = Finsupp.single i 1 := by
  ext j
  simp [mask_apply, Finsupp.single_apply, eq_comm]

theorem mask_split {S A : Finset B} (h : A ⊆ S) :
    mask A + mask (S \ A) = mask S := by
  ext i
  by_cases ha : i ∈ A
  · simp [Finsupp.add_apply, mask_apply, ha, h ha]
  · by_cases hs : i ∈ S <;> simp [Finsupp.add_apply, mask_apply, hs, ha]

theorem mask_unsplit (S : Finset B) (z : (B →₀ ℕ) × (B →₀ ℕ))
    (hz : z.1 + z.2 = mask S) :
    z.1.support ⊆ S ∧ (mask z.1.support, mask (S \ z.1.support)) = z := by
  obtain ⟨d,e⟩ := z
  change d + e = mask S at hz
  have hb (i : B) : d i + e i = if i ∈ S then 1 else 0 := by
    simpa only [Finsupp.add_apply, mask_apply] using congrArg (fun t : B →₀ ℕ => t i) hz
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · intro i hi
    have hne := Finsupp.mem_support_iff.mp hi
    by_contra hn
    have hh := hb i
    simp [hn] at hh
    omega
  · change mask d.support = d
    ext i
    have hh := hb i
    rw [mask_apply]
    by_cases hs : i ∈ S <;> by_cases hd : d i = 0 <;>
      simp [Finsupp.mem_support_iff, hs, hd] at hh ⊢ <;> omega
  · change mask (S \ d.support) = e
    ext i
    have hh := hb i
    rw [mask_apply]
    by_cases hs : i ∈ S <;> by_cases hd : d i = 0 <;>
      simp [Finsupp.mem_support_iff, hs, hd] at hh ⊢ <;> omega

theorem coeff_mask_mul {T : Type} [CommSemiring T] (p q : MvPolynomial B T) (S : Finset B) :
    (p*q).coeff (mask S) = ∑ A ∈ S.powerset, p.coeff (mask A) * q.coeff (mask (S \ A)) := by
  rw [MvPolynomial.coeff_mul]
  symm
  apply Finset.sum_bij' (fun A _ => (mask A, mask (S \ A))) (fun z _ => z.1.support)
  · intro A h
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (mask_split (Finset.mem_powerset.mp h))
  · intro z h
    exact Finset.mem_powerset.mpr (mask_unsplit S z (Finset.HasAntidiagonal.mem_antidiagonal.mp h)).1
  · intro A _
    exact mask_support A
  · intro z h
    exact (mask_unsplit S z (Finset.HasAntidiagonal.mem_antidiagonal.mp h)).2
  · intro A _
    rfl

noncomputable def marked (b : V → B) :
    MvPolynomial V R →+* MvPolynomial B (MvPolynomial V R) :=
  eval₂Hom (C.comp (C : R →+* MvPolynomial V R)) (fun v => C (X v) * X (b v))

noncomputable def part (b : V → B) (p : MvPolynomial V R) (S : Finset B) : MvPolynomial V R :=
  (marked b p).coeff (mask S)

theorem marked_X (b : V → B) (v : V) :
    marked b (X v : MvPolynomial V R) = C (X v) * X (b v) := by simp [marked]

theorem marked_C (b : V → B) (c : R) :
    marked b (C c) = C (C c) := by simp [marked]

theorem part_X (b : V → B) (v : V) (S : Finset B) :
    part b (X v : MvPolynomial V R) S = if S = {b v} then X v else 0 := by
  rw [part, marked_X, coeff_C_mul, coeff_X, ← mask_single, mask_inj.eq_iff]
  split_ifs <;> simp_all

theorem part_C (b : V → B) (c : R) (S : Finset B) :
    part b (C c) S = if S = ∅ then C c else 0 := by
  rw [part, marked_C, coeff_C]
  have h : (0 : B →₀ ℕ) = mask S ↔ S = ∅ := by
    rw [← mask_empty, mask_inj.eq_iff, eq_comm]
  simp only [h]

theorem part_add (b : V → B) (p q : MvPolynomial V R) (S : Finset B) :
    part b (p+q) S = part b p S + part b q S := by simp [part]

theorem part_mul (b : V → B) (p q : MvPolynomial V R) (S : Finset B) :
    part b (p*q) S = ∑ A ∈ S.powerset, part b p A * part b q (S \ A) := by
  simpa only [part, map_mul] using coeff_mask_mul (marked b p) (marked b q) S

def Rows (b : V → B) (s : ℕ) (g : ℕ → Finset B → MvPolynomial V R) : Prop :=
  ∀ t < s, (∃ v, ∀ S, g t S = if S = {b v} then X v else 0) ∨
    (∃ c, ∀ S, g t S = if S = ∅ then C c else 0) ∨
    (∃ i < t, ∃ j < t, ∀ S, g t S = g i S + g j S) ∨
    (∃ i < t, ∃ j < t, ∀ S, g t S = ∑ A ∈ S.powerset, g i A * g j (S \ A))

theorem rows_of_computes (b : V → B) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    ∃ g, Rows b s g ∧ ∃ t < s, ∀ S, g t S = part b p S := by
  obtain ⟨l, hl, t, ht, he⟩ := h
  refine ⟨fun i => part b (l i), ?_, t, ht, by simp [he]⟩
  intro k hk
  rcases hl k hk with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨i,hi,j,hj,ha⟩ | ⟨i,hi,j,hj,hm⟩
  · exact Or.inl ⟨v, hv ▸ part_X b v⟩
  · exact Or.inr (Or.inl ⟨c, hc ▸ part_C b c⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,ha ▸ part_add b _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,hm ▸ part_mul b _ _⟩))

theorem row_pair_count [Fintype B] :
    (∑ S ∈ (Finset.univ : Finset B).powerset, 2 ^ S.card) = 3 ^ Fintype.card B := by
  simpa using Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (Finset.univ : Finset B)

end BlockCircuit



end Problem
