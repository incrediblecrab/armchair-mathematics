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

namespace BoolDiagonal

variable {R V : Type} [CommSemiring R] {r : ℕ}

noncomputable def sample (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

noncomputable def bits (d : (V ⊕ Fin r) →₀ ℕ) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i => d (.inr i) ≠ 0

noncomputable def oneMon (d : (V ⊕ Fin r) →₀ ℕ) (a : R) : MvPolynomial V R :=
  sample (fun _ => true) (monomial d a)

theorem bits_card_le (d : (V ⊕ Fin r) →₀ ℕ) : (bits d).card ≤ r := by
  simpa using Finset.card_le_univ (bits d)

theorem sample_monomial (d : (V ⊕ Fin r) →₀ ℕ) (a : R) (e : Fin r → Bool) :
    sample e (monomial d a) =
      if ∀ i ∈ bits d, e i = true then oneMon d a else 0 := by
  classical
  by_cases h : ∀ i ∈ bits d, e i = true
  · rw [if_pos h]
    unfold oneMon sample
    rw [aeval_monomial, aeval_monomial]
    congr 1
    apply Finset.prod_congr rfl
    rintro (v | i) hi
    · rfl
    · have he := h i (by simpa [bits] using Finsupp.mem_support_iff.mp hi)
      simp [he]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, he⟩ := h
    have hn : d (.inr i) ≠ 0 := by simpa [bits] using hi
    unfold sample
    rw [aeval_monomial]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hn)
    simp [he, hn]

theorem card_extensions (S : Finset (Fin r)) :
    (Finset.univ.filter (fun e : Fin r → Bool => ∀ i ∈ S, e i = true)).card =
      2 ^ (r - S.card) := by
  classical
  let G := Finset.univ.filter (fun e : Fin r → Bool => ∀ i ∈ S, e i = true)
  let A := (Sᶜ : Finset (Fin r))
  let E : ↥G ≃ (↥A → Bool) :=
    { toFun := fun e i => e.val i.val
      invFun := fun f =>
        ⟨fun i => if hi : i ∈ S then true else f ⟨i, by simpa [A] using hi⟩,
          by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro i hi
            simp [hi]⟩
      left_inv := by
        intro e
        apply Subtype.ext
        funext i
        have hg : ∀ j ∈ S, e.val j = true := (Finset.mem_filter.mp e.property).2
        by_cases hi : i ∈ S <;> simp [hi, hg]
      right_inv := by
        intro f
        funext i
        have hi : i.val ∉ S := Finset.mem_compl.mp i.property
        simp [hi] }
  calc
    G.card = Fintype.card ↥G := (Fintype.card_coe _).symm
    _ = Fintype.card (↥A → Bool) := Fintype.card_congr E
    _ = _ := by simp [A]

theorem sum_sample_monomial (d : (V ⊕ Fin r) →₀ ℕ) (a : R) :
    (∑ e : Fin r → Bool, sample e (monomial d a)) =
      (2 : MvPolynomial V R) ^ (r - (bits d).card) * oneMon d a := by
  classical
  simp_rw [sample_monomial]
  rw [← Finset.sum_filter, Finset.sum_const, card_extensions, nsmul_eq_mul]
  simp

noncomputable def diagonal (p : MvPolynomial (V ⊕ Fin r) R) :
    Polynomial (MvPolynomial V R) :=
  ∑ d ∈ p.support, Polynomial.monomial (bits d).card (oneMon d (p.coeff d))

theorem coeff_sum {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial V R)) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, Polynomial.coeff_add, ih]

theorem diagonal_coeff_zero (p : MvPolynomial (V ⊕ Fin r) R) {j : ℕ}
    (hj : r < j) : (diagonal p).coeff j = 0 := by
  classical
  rw [diagonal, coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hn := ne_of_lt ((bits_card_le d).trans_lt hj)
  simp [Polynomial.coeff_monomial, hn, Ne.symm hn]

theorem sum_sample (p : MvPolynomial (V ⊕ Fin r) R) :
    (∑ e : Fin r → Bool, sample e p) =
      ∑ d ∈ p.support, (2 : MvPolynomial V R) ^ (r - (bits d).card) *
        oneMon d (p.coeff d) := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, sample e (monomial d (p.coeff d)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (sample e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, sample e (monomial d (p.coeff d)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_sample_monomial d (p.coeff d)

theorem sum_sample_eq_weighted_coeff (p : MvPolynomial (V ⊕ Fin r) R) :
    (∑ e : Fin r → Bool, sample e p) =
      ∑ j ∈ Finset.range (r + 1),
        (2 : MvPolynomial V R) ^ (r - j) * (diagonal p).coeff j := by
  classical
  rw [sum_sample]
  simp only [diagonal, coeff_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_eq_single (bits d).card]
  · simp
  · intro j hj hne
    simp [Polynomial.coeff_monomial, hne, Ne.symm hne]
  · intro hmiss
    exact (hmiss (Finset.mem_range.mpr (Nat.lt_succ_of_le (bits_card_le d)))).elim

theorem sum_sample_eq_top [CharP R 2] (p : MvPolynomial (V ⊕ Fin r) R) :
    (∑ e : Fin r → Bool, sample e p) = (diagonal p).coeff r := by
  classical
  rw [sum_sample_eq_weighted_coeff, Finset.sum_eq_single r]
  · simp
  · intro j hj hne
    have hjr := Finset.mem_range.mp hj
    have hpos : r - j ≠ 0 := by omega
    have htwo : (2 : MvPolynomial V R) = 0 := by
      simpa only [one_add_one_eq_two] using
        (CharTwo.add_self_eq_zero (1 : MvPolynomial V R))
    simp [htwo, hpos]
  · simp

theorem scale_half_pow {A : Type} [CommSemiring A] (u : A) (hu : 2 * u = 1)
    {j r : ℕ} (hj : j ≤ r) : (2 : A) ^ r * u ^ j = 2 ^ (r - j) := by
  calc
    _ = (2 : A) ^ (r - j) * (2 ^ j * u ^ j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ = _ := by rw [← mul_pow, hu, one_pow, mul_one]

theorem sum_sample_eq_eval (p : MvPolynomial (V ⊕ Fin r) R) (u : MvPolynomial V R)
    (hu : 2 * u = 1) :
    (∑ e : Fin r → Bool, sample e p) = 2 ^ r * (diagonal p).eval u := by
  classical
  have heval (s : Finset ((V ⊕ Fin r) →₀ ℕ)) :
      (∑ d ∈ s, Polynomial.monomial (bits d).card (oneMon d (p.coeff d))).eval u =
        ∑ d ∈ s, oneMon d (p.coeff d) * u ^ (bits d).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd, Polynomial.eval_add, ih, Finset.sum_insert hd,
        Polynomial.eval_monomial]
  rw [sum_sample, diagonal, heval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← scale_half_pow u hu (bits_card_le d)]
  ac_rfl

theorem sum_sample_eq_half {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (p : MvPolynomial (V ⊕ Fin r) F) :
    (∑ e : Fin r → Bool, sample e p) =
      2 ^ r * (diagonal p).eval (C ((2 : F)⁻¹)) := by
  apply sum_sample_eq_eval
  simpa only [map_mul, map_ofNat, map_one] using
    congrArg (C : F →+* MvPolynomial V F) (mul_inv_cancel₀ h2)

end BoolDiagonal



end Problem
