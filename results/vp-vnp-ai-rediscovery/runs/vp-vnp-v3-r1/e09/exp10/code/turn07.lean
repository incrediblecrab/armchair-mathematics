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

theorem e3NoBaseTable (readout : (ZMod 3 → ZMod 3) → ZMod 3) :
    ¬ (∀ d : ℕ, d ≤ 3 →
      readout (fun a => a ^ d) = if 3 ∣ d then 1 else 0) := by
  intro h
  have h1 := h 1 (by decide)
  have h3 := h 3 (by decide)
  have hc : (fun a : ZMod 3 => a ^ 3) = (fun a => a ^ 1) := by
    funext a
    fin_cases a <;> decide
  rw [hc, if_pos (dvd_refl 3)] at h3
  rw [if_neg (show ¬ 3 ∣ (1 : ℕ) by decide)] at h1
  exact zero_ne_one (h1.symm.trans h3)

open scoped Classical

private theorem e3GlueRanges {L H V : Type} (S T : Set V)
    (l : L ≃ ↥S) (r : H ≃ ↥(Tᶜ : Set V)) :
    Function.Bijective (Sum.elim (fun a => (l a).val) (fun b => (r b).val)) ↔
      S = T := by
  constructor
  · intro h
    ext x
    constructor
    · intro hs
      by_contra ht
      let a := l.symm ⟨x, hs⟩
      let b := r.symm ⟨x, ht⟩
      have he : (l a).val = (r b).val := by simp [a, b]
      have hc : (Sum.inl a : L ⊕ H) = .inr b := h.1 he
      cases hc
    · intro ht
      obtain ⟨a | b, he⟩ := h.2 x
      · change (l a).val = x at he
        exact he ▸ (l a).property
      · change (r b).val = x at he
        exact ((r b).property (he.symm ▸ ht)).elim
  · rintro rfl
    constructor
    · rintro (a | a) (b | b) he
      · exact congrArg Sum.inl (l.injective (Subtype.ext he))
      · change (l a).val = (r b).val at he
        exact ((r b).property (he ▸ (l a).property)).elim
      · change (r a).val = (l b).val at he
        exact ((r a).property (he.symm ▸ (l b).property)).elim
      · exact congrArg Sum.inr (r.injective (Subtype.ext he))
    · intro x
      by_cases hx : x ∈ S
      · exact ⟨.inl (l.symm ⟨x, hx⟩), by simp⟩
      · exact ⟨.inr (r.symm ⟨x, hx⟩), by simp⟩

abbrev e3MinorSet (V : Type) [Fintype V] (k : ℕ) :=
  ↥((Finset.univ : Finset V).powersetCard k)

private theorem e3MinorSize {V : Type} [Fintype V] {k : ℕ} (s : e3MinorSet V k) :
    s.val.card = k := (Finset.mem_powersetCard.mp s.property).2

private noncomputable def e3MinorLo {V : Type} [Fintype V] {k : ℕ} (s : e3MinorSet V k) :
    Fin k ≃ ↥(s.val : Set V) :=
  Fintype.equivOfCardEq (by simpa using (e3MinorSize s).symm)

private noncomputable def e3MinorHi {V : Type} [Fintype V] {k : ℕ} (s : e3MinorSet V k) :
    Fin (Fintype.card V - k) ≃ ↥((s.val : Set V)ᶜ : Set V) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set]
    simp [e3MinorSize s])

private theorem e3MinorGlue {V : Type} [Fintype V] {k : ℕ} (s t : e3MinorSet V k) :
    Function.Bijective (Sum.elim (fun a => (e3MinorLo s a).val)
      (fun b => (e3MinorHi t b).val)) ↔ s = t := by
  rw [e3GlueRanges (s.val : Set V) (t.val : Set V) (e3MinorLo s) (e3MinorHi t)]
  constructor
  · intro he
    exact Subtype.ext (Finset.coe_injective he)
  · rintro rfl
    rfl

private theorem e3IdentityCost {K A H : Type} [Field K] [Fintype A] [Fintype H]
    (l : Matrix A H K) (r : Matrix H A K)
    (h : ∀ a b, (∑ j, l a j * r j b) = if a = b then 1 else 0) :
    Fintype.card A ≤ Fintype.card H := by
  have he : l * r = (1 : Matrix A A K) := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h i j
  have hh : (l * r).rank ≤ Fintype.card H :=
    (Matrix.rank_mul_le_left l r).trans (Matrix.rank_le_card_width l)
  simpa only [he, Matrix.rank_one] using hh

noncomputable def e3Entry {L H V K : Type} [Field K]
    (p q : L → V) (u v : H → V) : K :=
  if Function.Bijective (Sum.elim p u) ∧ Function.Bijective (Sum.elim q v) then 1 else 0

theorem e3MatchingSplitCost {V K H : Type} [Fintype V] [Field K] [Fintype H]
    (k : ℕ)
    (U : (Fin k → V) → (Fin k → V) → H → K)
    (W : H → (Fin (Fintype.card V - k) → V) → (Fin (Fintype.card V - k) → V) → K)
    (h : ∀ p q u v, (∑ j, U p q j * W j u v) = e3Entry p q u v) :
    (Fintype.card V).choose k ^ 2 ≤ Fintype.card H := by
  let M := e3MinorSet V k
  let lo (s : M) : Fin k → V := fun a => (e3MinorLo s a).val
  let hi (s : M) : Fin (Fintype.card V - k) → V := fun b => (e3MinorHi s b).val
  let lm : Matrix (M × M) H K := Matrix.of fun s j => U (lo s.1) (lo s.2) j
  let rm : Matrix H (M × M) K := Matrix.of fun j t => W j (hi t.1) (hi t.2)
  have hh := e3IdentityCost lm rm (by
    intro s t
    change (∑ j, U (lo s.1) (lo s.2) j * W j (hi t.1) (hi t.2)) = _
    rw [h, e3Entry]
    simp only [lo, hi, e3MinorGlue, Prod.ext_iff])
  simpa [M, e3MinorSet, pow_two, Finset.card_powersetCard] using hh



end Problem
