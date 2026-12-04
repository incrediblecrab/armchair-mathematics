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

section TwoOption
variable {I : Type} [Fintype I] [DecidableEq I]

-- Reindex an axis by a reference matching. Keeping color i selects i;
-- switching it selects h i. Surjectivity is exact coverage since the two
-- finite sides have equal size.
theorem two_axis {h : I → I} {s : Finset I} :
    Function.Surjective (fun i => if i ∈ s then h i else i) ↔ s.image h = s := by
  classical
  constructor
  · intro hs
    have sub : s ⊆ s.image h := by
      intro i hi
      obtain ⟨j, hj⟩ := hs i
      by_cases hj' : j ∈ s
      · exact Finset.mem_image.mpr ⟨j, hj', by simpa [hj'] using hj⟩
      · have : j = i := by simpa [hj'] using hj
        exact (hj' (this.symm ▸ hi)).elim
    exact (Finset.eq_of_subset_of_card_le sub Finset.card_image_le).symm
  · intro hs i
    by_cases hi : i ∈ s
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (hs.symm ▸ hi)
      exact ⟨j, by simpa [hj] using he⟩
    · exact ⟨i, by simp [hi]⟩

def twoGood (r c : I → I) (s : Finset I) : Prop :=
  s.image r = s ∧ s.image c = s

noncomputable def twoActive (r c : I → I) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ s, twoGood r c s ∧ i ∈ s

theorem two_mem_active {r c : I → I} {i : I} :
    i ∈ twoActive r c ↔ ∃ s, twoGood r c s ∧ i ∈ s := by
  classical
  simp [twoActive]

def twoKey (r c : I → I) (i : I) : Set (Finset I) :=
  {s | twoGood r c s ∧ i ∈ s}

noncomputable def twoBuild (r c : I → I) (t : Finset (Set (Finset I))) : Finset I := by
  classical
  exact (twoActive r c).filter fun i => twoKey r c i ∈ t

theorem two_active_image {r c h : I → I}
    (axis : ∀ s, twoGood r c s → s.image h = s) :
    (twoActive r c).image h = twoActive r c := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨s, hs, hj⟩ := two_mem_active.mp hj
    exact two_mem_active.mpr ⟨s, hs, axis s hs ▸ Finset.mem_image_of_mem h hj⟩
  · intro hi
    obtain ⟨s, hs, hi⟩ := two_mem_active.mp hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ((axis s hs).symm ▸ hi)
    exact Finset.mem_image.mpr ⟨j, two_mem_active.mpr ⟨s, hs, hj⟩, he⟩

theorem two_build_axis {r c h : I → I}
    (axis : ∀ s, twoGood r c s → s.image h = s) (t : Finset (Set (Finset I))) :
    (twoBuild r c t).image h = twoBuild r c t := by
  classical
  have inv := two_active_image axis
  have inj : Set.InjOn h (↑(twoActive r c) : Set I) :=
    Finset.card_image_iff.mp (congrArg Finset.card inv)
  have key {i : I} (hi : i ∈ twoActive r c) : twoKey r c i = twoKey r c (h i) := by
    ext s
    change (twoGood r c s ∧ i ∈ s) ↔ (twoGood r c s ∧ h i ∈ s)
    constructor
    · rintro ⟨hs, his⟩
      exact ⟨hs, axis s hs ▸ Finset.mem_image_of_mem h his⟩
    · rintro ⟨hs, hh⟩
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ((axis s hs).symm ▸ hh)
      have eji : j = i := inj (two_mem_active.mpr ⟨s, hs, hj⟩) hi he
      exact ⟨hs, eji ▸ hj⟩
  have sub : (twoBuild r c t).image h ⊆ twoBuild r c t := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hia, hit⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr
      ⟨inv ▸ Finset.mem_image_of_mem h hia, key hia ▸ hit⟩
  apply Finset.eq_of_subset_of_card_le sub
  have inj' : Set.InjOn h (↑(twoBuild r c t) : Set I) :=
    inj.mono (fun _ hx => (Finset.mem_filter.mp hx).1)
  exact (Finset.card_image_of_injOn inj').ge

theorem two_build_good {r c : I → I} (t : Finset (Set (Finset I))) :
    twoGood r c (twoBuild r c t) :=
  ⟨two_build_axis (fun _ hs => hs.1) t, two_build_axis (fun _ hs => hs.2) t⟩

theorem two_build_image {r c : I → I} {s : Finset I} (hs : twoGood r c s) :
    twoBuild r c (s.image (twoKey r c)) = s := by
  classical
  ext i
  simp only [twoBuild, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, j, hj, he⟩
    have h : s ∈ twoKey r c j := ⟨hs, hj⟩
    rw [he] at h
    exact h.2
  · intro hi
    exact ⟨two_mem_active.mpr ⟨s, hs, hi⟩, i, hi, rfl⟩

theorem two_image_build {r c : I → I} {t : Finset (Set (Finset I))}
    (ht : t ⊆ (twoActive r c).image (twoKey r c)) :
    (twoBuild r c t).image (twoKey r c) = t := by
  classical
  ext k
  constructor
  · intro hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact (Finset.mem_filter.mp hi).2
  · intro hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (ht hk)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hk⟩, rfl⟩

end TwoOption



end Problem
