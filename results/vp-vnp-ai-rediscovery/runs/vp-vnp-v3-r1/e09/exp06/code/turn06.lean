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

open scoped Classical

section TwoMatching
variable {I V R : Type} [Fintype I] [DecidableEq I] [CommSemiring R]

def tmPick {A : Type} (s : Finset I) (a b : I → A) (i : I) : A :=
  if i ∈ s then a i else b i

def tmOK (a b c d : I → I) (s : Finset I) : Prop :=
  Function.Surjective (tmPick s a b) ∧ Function.Surjective (tmPick s c d)

noncomputable def tmSum {A : Type} [CommSemiring A] (a b c d : I → I)
    (on off : I → A) : A := by
  classical
  exact ∑ s ∈ Finset.univ.filter (tmOK a b c d), ∏ i, tmPick s on off i

def tmFlip (z s : Finset I) : Finset I :=
  Finset.univ.filter fun i => ¬ (i ∈ z ↔ i ∈ s)

theorem tm_flip_twice (z s : Finset I) : tmFlip z (tmFlip z s) = s := by
  ext i
  by_cases hz : i ∈ z <;> by_cases hs : i ∈ s <;> simp [tmFlip, hz, hs]

theorem tm_pick_flip {A : Type} (z s : Finset I) (a b : I → A) :
    tmPick (tmFlip z s) a b = tmPick s (tmPick z b a) (tmPick z a b) := by
  funext i
  by_cases hz : i ∈ z <;> by_cases hs : i ∈ s <;> simp [tmPick, tmFlip, hz, hs]

theorem tm_axis {h : I → I} {s : Finset I} :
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

theorem tm_relative_axis (z s : Finset I) (a b : I → I) (e : I ≃ I)
    (he : ∀ i, e i = tmPick z a b i) :
    Function.Surjective (tmPick (tmFlip z s) a b) ↔
      s.image (fun i => e.symm (tmPick z b a i)) = s := by
  let h (i : I) := e.symm (tmPick z b a i)
  have heq : tmPick (tmFlip z s) a b = e ∘ (fun i => if i ∈ s then h i else i) := by
    rw [tm_pick_flip]
    funext i
    by_cases hi : i ∈ s
    · simp [Function.comp_apply, tmPick, hi, h]
    · simpa only [Function.comp_apply, tmPick, if_neg hi] using (he i).symm
  change Function.Surjective _ ↔ s.image h = s
  rw [heq, ← tm_axis]
  constructor
  · intro hs j
    obtain ⟨i, hi⟩ := hs (e j)
    exact ⟨i, e.injective hi⟩
  · exact fun hs => e.surjective.comp hs

def tmGood (r c : I → I) (s : Finset I) : Prop := s.image r = s ∧ s.image c = s

theorem tm_rebase {A : Type} [CommSemiring A] (a b c d : I → I)
    (on off : I → A) (z : Finset I) (hz : tmOK a b c d z) :
    ∃ r q : I → I, tmSum a b c d on off =
      ∑ s ∈ Finset.univ.filter (tmGood r q),
        ∏ i, tmPick s (tmPick z off on) (tmPick z on off) i := by
  classical
  let er := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp hz.1)
  let ec := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp hz.2)
  let r (i : I) := er.symm (tmPick z b a i)
  let q (i : I) := ec.symm (tmPick z d c i)
  have ok (s : Finset I) : tmOK a b c d (tmFlip z s) ↔ tmGood r q s :=
    and_congr (tm_relative_axis z s a b er (fun _ => rfl))
      (tm_relative_axis z s c d ec (fun _ => rfl))
  refine ⟨r, q, ?_⟩
  unfold tmSum
  apply Finset.sum_bij' (fun s _ => tmFlip z s) (fun s _ => tmFlip z s)
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ok _).mp
      (by rw [tm_flip_twice]; exact (Finset.mem_filter.mp hs).2)⟩
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ok _).mpr (Finset.mem_filter.mp hs).2⟩
  · exact fun s _ => tm_flip_twice z s
  · exact fun s _ => tm_flip_twice z s
  · intro s _
    have h := tm_pick_flip z (tmFlip z s) on off
    rw [tm_flip_twice] at h
    rw [h]

noncomputable def tmActive (r c : I → I) : Finset I :=
  Finset.univ.filter fun i => ∃ s, tmGood r c s ∧ i ∈ s

theorem tm_active {r c : I → I} {i : I} :
    i ∈ tmActive r c ↔ ∃ s, tmGood r c s ∧ i ∈ s := by simp [tmActive]

def tmKey (r c : I → I) (i : I) : Set (Finset I) := {s | tmGood r c s ∧ i ∈ s}

theorem tm_plan (r c : I → I) :
    ∃ U : Finset (Set (Finset I)), U ⊆ Finset.univ.image (tmKey r c) ∧
      ∀ s : Finset I, tmGood r c s ↔
        ∃ t ⊆ U, s = Finset.univ.filter fun i => tmKey r c i ∈ t := by
  classical
  let A := tmActive r c
  let k := tmKey r c
  let U := A.image k
  refine ⟨U, ?_, ?_⟩
  · exact Finset.image_subset_image (Finset.subset_univ _)
  have act {i : I} (hi : k i ∈ U) : i ∈ A := by
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    obtain ⟨s, hs, hjs⟩ := tm_active.mp hj
    have hmem : s ∈ k j := ⟨hs, hjs⟩
    rw [hji] at hmem
    exact tm_active.mpr ⟨s, hs, hmem.2⟩
  have build_axis (h : I → I) (axis : ∀ s, tmGood r c s → s.image h = s)
      (t : Finset (Set (Finset I))) (ht : t ⊆ U) :
      (Finset.univ.filter fun i => k i ∈ t).image h = Finset.univ.filter fun i => k i ∈ t := by
    have inv : A.image h = A := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨s, hs, hj⟩ := tm_active.mp hj
        exact tm_active.mpr ⟨s, hs, axis s hs ▸ Finset.mem_image_of_mem h hj⟩
      · intro hi
        obtain ⟨s, hs, hi⟩ := tm_active.mp hi
        obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ((axis s hs).symm ▸ hi)
        exact Finset.mem_image.mpr ⟨j, tm_active.mpr ⟨s, hs, hj⟩, he⟩
    have inj : Set.InjOn h (↑A : Set I) := Finset.card_image_iff.mp (congrArg Finset.card inv)
    have key {i : I} (hi : i ∈ A) : k i = k (h i) := by
      ext s
      change (tmGood r c s ∧ i ∈ s) ↔ (tmGood r c s ∧ h i ∈ s)
      constructor
      · rintro ⟨hs, his⟩
        exact ⟨hs, axis s hs ▸ Finset.mem_image_of_mem h his⟩
      · rintro ⟨hs, hh⟩
        obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ((axis s hs).symm ▸ hh)
        have eji : j = i := inj (tm_active.mpr ⟨s, hs, hj⟩) hi he
        exact ⟨hs, eji ▸ hj⟩
    let B := Finset.univ.filter fun i => k i ∈ t
    have sub : B ⊆ A := fun _ hi => act (ht (Finset.mem_filter.mp hi).2)
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, key (sub hi) ▸ (Finset.mem_filter.mp hi).2⟩
    · exact (Finset.card_image_of_injOn (s := B) (inj.mono sub)).ge
  intro s
  constructor
  · intro hs
    refine ⟨s.image k, ?_, ?_⟩
    · exact Finset.image_subset_image fun i hi => tm_active.mpr ⟨s, hs, hi⟩
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · exact fun hi => ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, he⟩
        have h : s ∈ k j := ⟨hs, hj⟩
        rw [he] at h
        exact h.2
  · rintro ⟨t, ht, rfl⟩
    exact ⟨build_axis r (fun _ hs => hs.1) t ht, build_axis c (fun _ hs => hs.2) t ht⟩

end TwoMatching

section TwoExpansion
variable {I K A : Type} [CommSemiring A] [DecidableEq I] [DecidableEq K]

theorem tm_split (T U : Finset K) (hu : U ⊆ T) (a b : K → A) :
    (∏ j ∈ U, a j) * (∏ j ∈ T \ U, b j) =
      ∏ j ∈ T, if j ∈ U then a j else b j := by
  classical
  have he : T.filter (· ∈ U) = U := Finset.ext fun j =>
    Finset.mem_filter.trans ⟨And.right, fun h => ⟨hu h, h⟩⟩
  have hc : T.filter (· ∉ U) = T \ U := by ext; simp
  let f (j : K) := if j ∈ U then a j else b j
  calc
    _ = (∏ j ∈ T with j ∈ U, f j) * ∏ j ∈ T with j ∉ U, f j := by
      rw [he, hc]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => by simp [f, hj]
      · exact Finset.prod_congr rfl fun j hj => by simp [f, (Finset.mem_sdiff.mp hj).2]
    _ = _ := Finset.prod_filter_mul_prod_filter_not T (· ∈ U) f

theorem tm_expand (T U : Finset K) (hu : U ⊆ T) (a b : K → A) :
    (∏ j ∈ T, if j ∈ U then a j + b j else b j) =
      ∑ t ∈ U.powerset, ∏ j ∈ T, if j ∈ t then a j else b j := by
  classical
  rw [← tm_split T U hu (fun j => a j + b j) b, Finset.prod_add, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have htU := Finset.mem_powerset.mp ht
  rw [tm_split U t htU, tm_split T U hu]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j ∈ U
  · simp [hj]
  · simp [hj, show j ∉ t from fun h => hj (htU h)]

def tmFactor (S : Finset I) (k : I → K) (U : Finset K) (on off : I → A) (j : K) : A :=
  if j ∈ U then (∏ i ∈ S with k i = j, on i) + ∏ i ∈ S with k i = j, off i
  else ∏ i ∈ S with k i = j, off i

theorem tm_partition (S : Finset I) (k : I → K) (U : Finset K)
    (hu : U ⊆ S.image k) (G : Finset (Finset I))
    (plan : ∀ s, s ∈ G ↔ ∃ t ⊆ U, s = S.filter fun i => k i ∈ t)
    (on off : I → A) :
    (∑ s ∈ G, ∏ i ∈ S, if i ∈ s then on i else off i) =
      ∏ j ∈ S.image k, tmFactor S k U on off j := by
  classical
  let build (t : Finset K) := S.filter fun i => k i ∈ t
  have recover (t : Finset K) (ht : t ⊆ U) : (build t).image k = t := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hu (ht hj))
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hj⟩, rfl⟩
  have inv (s : Finset I) (hs : s ∈ G) : s.image k ⊆ U ∧ build (s.image k) = s := by
    obtain ⟨t, ht, rfl⟩ := (plan s).mp hs
    change (build t).image k ⊆ U ∧ build ((build t).image k) = build t
    rw [recover t ht]
    exact ⟨ht, rfl⟩
  unfold tmFactor
  rw [tm_expand _ _ hu]
  apply Finset.sum_bij' (fun s _ => s.image k) (fun t _ => build t)
  · exact fun s hs => Finset.mem_powerset.mpr (inv s hs).1
  · exact fun t ht => (plan _).mpr ⟨t, Finset.mem_powerset.mp ht, rfl⟩
  · exact fun s hs => (inv s hs).2
  · exact fun t ht => recover t (Finset.mem_powerset.mp ht)
  · intro s hs
    let t := s.image k
    have mem (i : I) (hi : i ∈ S) : i ∈ s ↔ k i ∈ t := by
      calc
        i ∈ s ↔ i ∈ build t := by rw [(inv s hs).2]
        _ ↔ _ := by simp [build, hi]
    calc
      _ = ∏ i ∈ S, if k i ∈ t then on i else off i :=
        Finset.prod_congr rfl fun i hi => by simp only [mem i hi]
      _ = ∏ j ∈ S.image k, ∏ i ∈ S with k i = j, (if k i ∈ t then on i else off i) :=
        (Finset.prod_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem k hi) _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j ∈ t
        · rw [if_pos (show j ∈ s.image k from hj)]
          exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2, hj]
        · rw [if_neg (show j ∉ s.image k from hj)]
          exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2, hj]
end TwoExpansion

section TwoCosts
variable {R V : Type} [CommSemiring R]

def tmGate (l : ℕ → MvPolynomial V R) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)

theorem tm_lift {l l' : ℕ → MvPolynomial V R} {k : ℕ}
    (e : ℕ → ℕ) (he : StrictMono e) (hv : ∀ i ≤ k, l' (e i) = l i)
    (h : tmGate l k) : tmGate l' (e k) := by
  unfold tmGate
  rw [hv k le_rfl]
  rcases h with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl
      ⟨e i, he hi, e j, he hj, by rw [hv i hi.le, hv j hj.le]; exact h⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨e i, he hi, e j, he hj, by rw [hv i hi.le, hv j hj.le]; exact h⟩))

theorem tm_leaf {p : MvPolynomial V R}
    (h : (∃ i : V, p = X i) ∨ ∃ a : R, p = C a) : Computes p 1 :=
  ⟨fun _ => p, fun _ _ => h.imp_right Or.inl, 0, Nat.zero_lt_one, rfl⟩

theorem tm_pad {p : MvPolynomial V R} {s t : ℕ} (h : Computes p s)
    (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  let L (i : ℕ) := if i < s then l i else C (0 : R)
  have old (i : ℕ) (hi : i < s) : L i = l i := by simp [L, hi]
  refine ⟨L, ?_, o, lt_of_lt_of_le ho hst, (old o ho).trans hout⟩
  intro k _
  by_cases hk : k < s
  · exact tm_lift id strictMono_id (fun i hi => old i (lt_of_le_of_lt hi hk)) (hl k hk)
  · exact Or.inr (Or.inl ⟨0, by simp [L, hk]⟩)

theorem tm_join {p q z : MvPolynomial V R} {s t : ℕ}
    (hp : Computes p s) (hq : Computes q t) (hz : z = p + q ∨ z = p * q) :
    Computes z (s + t + 1) := by
  obtain ⟨l, hl, u, hu, hout⟩ := hp
  obtain ⟨m, hm, v, hv, mout⟩ := hq
  let L (i : ℕ) := if i < s then l i else if i < s+t then m (i-s) else z
  have left (i : ℕ) (hi : i < s) : L i = l i := by simp [L, hi]
  have right (i : ℕ) (hi : i < t) : L (s+i) = m i := by
    simp [L, show ¬ s+i < s by omega, show s+i < s+t by omega]
  have last : L (s+t) = z := by simp [L, show ¬ s+t < s by omega]
  refine ⟨L, ?_, s+t, by omega, last⟩
  intro k hk
  by_cases h₁ : k < s
  · exact tm_lift id strictMono_id (fun i hi => left i (lt_of_le_of_lt hi h₁)) (hl k h₁)
  by_cases h₂ : k < s+t
  · obtain ⟨i, rfl⟩ : ∃ i, k = s+i := ⟨k-s, by omega⟩
    have hi : i < t := by omega
    exact tm_lift (fun j => s+j) (fun _ _ h => Nat.add_lt_add_left h s)
      (fun j hj => right j (lt_of_le_of_lt hj hi)) (hm i hi)
  have he : k = s+t := by omega
  subst k
  rcases hz with h | h
  · exact Or.inr (Or.inr (Or.inl
      ⟨u, by omega, s+v, by omega, by rw [last, left u hu, right v hv, hout, mout, h]⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨u, by omega, s+v, by omega, by rw [last, left u hu, right v hv, hout, mout, h]⟩))

theorem tm_prod_cost {I : Type} (w : I → MvPolynomial V R) (a : I → ℕ)
    (S : Finset I) :
    (∀ i ∈ S, Computes (w i) (a i)) → S.Nonempty →
    ∃ k, Computes (∏ i ∈ S, w i) k ∧ k+1 = ∑ i ∈ S, (a i+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro _ h; simp at h
  | @insert i S hi ih =>
    intro h _
    have hc := h i (Finset.mem_insert_self i S)
    by_cases hs : S.Nonempty
    · obtain ⟨k, hk, he⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) hs
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact ⟨a i+k+1, tm_join hc hk (Or.inr rfl), by omega⟩
    · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      exact ⟨a i, by simpa using hc, by simp⟩

variable {I K : Type} [DecidableEq K]

theorem tm_fiber_nonempty (S : Finset I) (k : I → K) {j : K} (hj : j ∈ S.image k) :
    (S.filter fun i => k i = j).Nonempty := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩

theorem tm_factor_cost (S : Finset I) (k : I → K) (U : Finset K)
    (on off : I → MvPolynomial V R)
    (hon : ∀ i ∈ S, Computes (on i) 1) (hoff : ∀ i ∈ S, Computes (off i) 1)
    (j : K) (hj : j ∈ S.image k) :
    Computes (tmFactor S k U on off j) (4*(S.filter fun i => k i = j).card-1) := by
  classical
  let D := S.filter fun i => k i = j
  have hd : D.Nonempty := tm_fiber_nonempty S k hj
  have block (w : I → MvPolynomial V R) (hw : ∀ i ∈ S, Computes (w i) 1) :
      ∃ a, Computes (∏ i ∈ D, w i) a ∧ a+1 = 2*D.card := by
    obtain ⟨a, ha, he⟩ := tm_prod_cost w (fun _ => 1) D
      (fun i hi => hw i (Finset.mem_filter.mp hi).1) hd
    exact ⟨a, ha, by simpa [mul_comm] using he⟩
  obtain ⟨b, hb, eb⟩ := block off hoff
  change Computes
    (if j ∈ U then (∏ i ∈ D, on i) + ∏ i ∈ D, off i else ∏ i ∈ D, off i) (4*D.card-1)
  split_ifs
  · obtain ⟨a, ha, ea⟩ := block on hon
    exact tm_pad (tm_join ha hb (Or.inl rfl)) (by omega)
  · exact tm_pad hb (by omega)

theorem tm_factored_cost (S : Finset I) (k : I → K) (U : Finset K)
    (on off : I → MvPolynomial V R)
    (hon : ∀ i ∈ S, Computes (on i) 1) (hoff : ∀ i ∈ S, Computes (off i) 1) :
    Computes (∏ j ∈ S.image k, tmFactor S k U on off j) (max 1 (4*S.card-1)) := by
  classical
  by_cases hn : S.Nonempty
  · let cost (j : K) := 4*(S.filter fun i => k i = j).card-1
    have hn' : (S.image k).Nonempty := by
      obtain ⟨i, hi⟩ := hn
      exact ⟨k i, Finset.mem_image_of_mem k hi⟩
    obtain ⟨g, hg, he⟩ := tm_prod_cost (tmFactor S k U on off) cost (S.image k)
      (tm_factor_cost S k U on off hon hoff) hn'
    have hc (j : K) (hj : j ∈ S.image k) :
        cost j + 1 = 4*(S.filter fun i => k i = j).card := by
      have := Finset.card_pos.mpr (tm_fiber_nonempty S k hj)
      dsimp [cost]
      omega
    have hsum : g+1 = 4*S.card := by
      rw [he, Finset.sum_congr rfl hc, ← Finset.mul_sum]
      rw [← Finset.card_eq_sum_card_fiberwise (s := S) (t := S.image k) (f := k)
        (fun i hi => Finset.mem_image_of_mem k hi)]
    exact tm_pad hg (by omega)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
    subst S
    simpa using (tm_leaf (p := (1 : MvPolynomial V R)) (Or.inr ⟨1, by simp⟩))

variable [Fintype I] [DecidableEq I]

theorem two_matching_linear (a b c d : I → I) (on off : I → MvPolynomial V R)
    (hon : ∀ i, Computes (on i) 1) (hoff : ∀ i, Computes (off i) 1) :
    Computes (tmSum a b c d on off) (max 1 (4*Fintype.card I-1)) := by
  classical
  by_cases h : ∃ z, tmOK a b c d z
  · obtain ⟨z, hz⟩ := h
    obtain ⟨r, q, eqn⟩ := tm_rebase a b c d on off z hz
    obtain ⟨U, hu, hplan⟩ := tm_plan r q
    let G := Finset.univ.filter (tmGood r q)
    have plan (s : Finset I) : s ∈ G ↔
        ∃ t ⊆ U, s = Finset.univ.filter fun i => tmKey r q i ∈ t := by
      simpa [G] using hplan s
    have one (w v : I → MvPolynomial V R) (hw : ∀ i, Computes (w i) 1)
        (hv : ∀ i, Computes (v i) 1) (i : I) : Computes (tmPick z w v i) 1 := by
      by_cases hi : i ∈ z <;> simp [tmPick, hi, hw i, hv i]
    rw [eqn]
    change Computes (∑ s ∈ G, ∏ i ∈ (Finset.univ : Finset I),
      if i ∈ s then tmPick z off on i else tmPick z on off i) _
    rw [tm_partition _ _ U hu G plan]
    exact tm_factored_cost _ _ _ _ _ (fun i _ => one _ _ hoff hon i)
      (fun i _ => one _ _ hon hoff i)
  · have hz : tmSum a b c d on off = 0 := by
      unfold tmSum
      exact Finset.sum_eq_zero fun s hs => (h ⟨s, (Finset.mem_filter.mp hs).2⟩).elim
    rw [hz]
    exact tm_pad (tm_leaf (Or.inr ⟨0, by simp⟩)) (le_max_left _ _)
end TwoCosts



end Problem
