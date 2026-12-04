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

noncomputable def aiMinor {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) : R := by
  classical
  exact ∑ f : I ↪ J, ∏ i, A i (f i)

def aiInsert {I J R : Type} (A : I → J → R) (b : J → R) : Option I → J → R
  | none => b
  | some i => A i

noncomputable def aiMerge {I J R : Type} [Mul R]
    (A : I → J → R) (b : J → R) (i : I) : I → J → R := by
  classical
  exact fun k j => if k = i then A k j * b j else A k j

private def aiRestrict {I J : Type} (g : Option I ↪ J) : I ↪ J :=
  ⟨fun i => g (some i), fun _ _ h => Option.some.inj (g.injective h)⟩

private def aiExtend {I J : Type} (f : I ↪ J) (j : {j : J // j ∉ Set.range f}) :
    Option I ↪ J where
  toFun
    | none => j.val
    | some i => f i
  inj' := by
    rintro (_ | i) (_ | k) h
    · rfl
    · exact (j.property ⟨k, h.symm⟩).elim
    · exact (j.property ⟨i, h⟩).elim
    · exact congrArg some (f.injective h)

private def aiExtendEquiv (I J : Type) :
    (Σ f : I ↪ J, {j : J // j ∉ Set.range f}) ≃ (Option I ↪ J) where
  toFun t := aiExtend t.1 t.2
  invFun g := ⟨aiRestrict g, ⟨g none, by
    rintro ⟨i, hi⟩
    have hbad : some i = (none : Option I) :=
      g.injective (show g (some i) = g none from hi)
    cases hbad⟩⟩
  left_inv := by
    rintro ⟨⟨f, hf⟩, ⟨j, hj⟩⟩
    rfl
  right_inv := by
    intro g
    ext o
    cases o <;> rfl

private theorem aiSplitSum {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (f : I ↪ J) [Fintype {j : J // j ∉ Set.range f}] (b : J → R) :
    (∑ j, b j) =
      (∑ j : {j : J // j ∉ Set.range f}, b j.val) + ∑ i, b (f i) := by
  classical
  let h : {j : J // j ∉ Set.range f} ⊕ I → J := Sum.elim Subtype.val f
  have hb : Function.Bijective h := by
    constructor
    · rintro (a | a) (k | k) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · exact (a.property ⟨k, he.symm⟩).elim
      · exact (k.property ⟨a, he⟩).elim
      · exact congrArg Sum.inr (f.injective he)
    · intro j
      by_cases hj : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hj
        exact ⟨.inr i, rfl⟩
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
  have he := (Equiv.ofBijective h hb).sum_comp b
  change (∑ t, b (h t)) = ∑ j, b j at he
  simpa [Fintype.sum_sum_type, h] using he.symm

theorem aiMinor_step {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) (b : J → R) :
    aiMinor A * (∑ j, b j) =
      aiMinor (aiInsert A b) + ∑ i, aiMinor (aiMerge A b i) := by
  classical
  have hfresh : aiMinor (aiInsert A b) =
      ∑ f : I ↪ J, ∑ j : {j : J // j ∉ Set.range f}, (∏ i, A i (f i)) * b j.val := by
    let g (u : Option I ↪ J) := ∏ o, aiInsert A b o (u o)
    calc
      aiMinor (aiInsert A b) = ∑ t, g (aiExtendEquiv I J t) :=
        ((aiExtendEquiv I J).sum_comp g).symm
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro f _
        apply Finset.sum_congr rfl
        intro j _
        change (∏ o : Option I, aiInsert A b o (aiExtend f j o)) = _
        rw [Fintype.prod_option]
        exact mul_comm (b j.val) (∏ i, A i (f i))
  have hused (i : I) : aiMinor (aiMerge A b i) =
      ∑ f : I ↪ J, (∏ k, A k (f k)) * b (f i) := by
    apply Finset.sum_congr rfl
    intro f _
    calc
      _ = ∏ k, A k (f k) * (if k = i then b (f i) else 1) := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = i
        · subst k
          simp [aiMerge]
        · simp [aiMerge, hk]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  calc
    _ = ∑ f : I ↪ J, (∏ i, A i (f i)) * (∑ j, b j) := by
      rw [aiMinor, Finset.sum_mul]
    _ = (∑ f : I ↪ J, ∑ j : {j : J // j ∉ Set.range f}, (∏ i, A i (f i)) * b j.val) +
        ∑ f : I ↪ J, ∑ i, (∏ k, A k (f k)) * b (f i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      rw [aiSplitSum f b, mul_add, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
      rw [hfresh]
      simp_rw [hused]
      exact congrArg (_ + ·) Finset.sum_comm

def aiMask {I J R : Type} [Zero R] (e : J → Bool) (A : I → J → R) : I → J → R :=
  fun i j => if e j then A i j else 0

noncomputable def aiState {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) (t : List (R × (J → R))) : R := by
  classical
  exact ∑ e : J → Bool, aiMinor (aiMask e A) *
    (t.map (fun v => v.1 + ∑ j, if e j then v.2 j else 0)).prod

theorem aiState_cons {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) (c : R) (b : J → R) (t : List (R × (J → R))) :
    aiState A ((c,b) :: t) = c * aiState A t + aiState (aiInsert A b) t +
      ∑ i, aiState (aiMerge A b i) t := by
  classical
  let W (e : J → Bool) := (t.map (fun v => v.1 + ∑ j, if e j then v.2 j else 0)).prod
  have step (e : J → Bool) :
      aiMinor (aiMask e A) * (c + ∑ j, if e j then b j else 0) =
        c * aiMinor (aiMask e A) + aiMinor (aiMask e (aiInsert A b)) +
          ∑ i, aiMinor (aiMask e (aiMerge A b i)) := by
    let d (j : J) := if e j then b j else 0
    have hi : aiInsert (aiMask e A) d = aiMask e (aiInsert A b) := by
      funext o j
      cases o <;> rfl
    have hm (i : I) : aiMerge (aiMask e A) d i = aiMask e (aiMerge A b i) := by
      funext k j
      by_cases hk : k = i <;> cases hj : e j <;> simp [aiMerge, aiMask, d, hk, hj]
    change aiMinor (aiMask e A) * (c + ∑ j, d j) = _
    rw [mul_add, aiMinor_step, hi]
    simp_rw [hm]
    ring
  change (∑ e, aiMinor (aiMask e A) * ((c + ∑ j, if e j then b j else 0) * W e)) =
    c * (∑ e, aiMinor (aiMask e A) * W e) + (∑ e, aiMinor (aiMask e (aiInsert A b)) * W e) +
      ∑ i, ∑ e, aiMinor (aiMask e (aiMerge A b i)) * W e
  calc
    _ = ∑ e, (c * (aiMinor (aiMask e A) * W e) + aiMinor (aiMask e (aiInsert A b)) * W e +
            ∑ i, aiMinor (aiMask e (aiMerge A b i)) * W e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← mul_assoc, step, add_mul, add_mul, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact congrArg (_ + ·) Finset.sum_comm

theorem aiState_nil {I J R : Type} [Fintype I] [Fintype J] [CommRing R] [CharP R 2]
    (A : I → J → R) :
    aiState A [] = if Fintype.card I = Fintype.card J then aiMinor A else 0 := by
  classical
  unfold aiState
  simp only [List.map_nil, List.prod_nil, mul_one]
  unfold aiMinor
  rw [Finset.sum_comm]
  by_cases h : Fintype.card I = Fintype.card J
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro f _
    let k : J ≃ I := Fintype.equivOfCardEq h.symm
    have hs := Finite.surjective_of_injective (k.injective.comp f.injective)
    calc
      _ = ∏ i, aiMask (fun _ : J => true) A i (f i) := by
        apply Finset.sum_eq_single (fun _ => true)
        · intro e _ he
          obtain ⟨j, hj⟩ : ∃ j, e j = false := by
            by_contra! hh
            apply he
            funext j
            cases heq : e j <;> simp_all
          obtain ⟨i, hi⟩ := hs (k j)
          have hij : f i = j := k.injective hi
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [aiMask, hij, hj]
        · simp
      _ = _ := by simp [aiMask]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro f _
    have hm : ∃ j, ∀ i, f i ≠ j := by
      by_contra! hs
      exact h (Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, hs⟩))
    obtain ⟨j, hj⟩ := hm
    let flip (e : J → Bool) := Function.update e j (!e j)
    apply Finset.sum_ninvolution flip
    · intro e
      have hh : (∏ i, aiMask (flip e) A i (f i)) = ∏ i, aiMask e A i (f i) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [aiMask, flip, Function.update_of_ne (hj i)]
      rw [hh, CharTwo.add_self_eq_zero]
    · intro e _ he
      have hh := congrFun he j
      cases hb : e j <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext k
      by_cases hk : k = j
      · subst k
        simp [flip]
      · simp [flip, Function.update_of_ne hk]

theorem aiState_prune {I J R : Type} [Fintype I] [Fintype J] [CommRing R] [CharP R 2]
    (A : I → J → R) (t : List (R × (J → R)))
    (h : Fintype.card I + t.length < Fintype.card J) : aiState A t = 0 := by
  classical
  induction t generalizing I with
  | nil =>
    rw [aiState_nil, if_neg (by simp at h; omega)]
  | cons v t ih =>
    obtain ⟨c,b⟩ := v
    simp only [List.length_cons] at h
    have h₀ : Fintype.card I + t.length < Fintype.card J := by omega
    have h₁ : Fintype.card (Option I) + t.length < Fintype.card J := by
      simp only [Fintype.card_option]
      omega
    rw [aiState_cons, ih A h₀, ih (aiInsert A b) h₁]
    simp [fun i => ih (aiMerge A b i) h₀]

private theorem aiState_over {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) (t : List (R × (J → R)))
    (h : Fintype.card J < Fintype.card I) : aiState A t = 0 := by
  classical
  have hm (B : I → J → R) : aiMinor B = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    exact (h.not_ge (Fintype.card_le_of_injective _ f.injective)).elim
  simp [aiState, hm]

noncomputable def aiSquare {I J R : Type} [Fintype I] [Fintype J]
    (A : I → J → R) (h : Fintype.card I = Fintype.card J) : Matrix J J R :=
  fun j i => A ((Fintype.equivOfCardEq h.symm) i) j

theorem aiMinor_det {I J R : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2] (A : I → J → R) (h : Fintype.card I = Fintype.card J) :
    aiMinor A = (aiSquare A h).det := by
  classical
  let e : J ≃ I := Fintype.equivOfCardEq h.symm
  let u (π : Equiv.Perm J) : I ↪ J := e.symm.toEmbedding.trans π.toEmbedding
  have hb : Function.Bijective u := by
    constructor
    · intro π τ he
      apply Equiv.ext
      intro j
      have hh := congrArg (fun f : I ↪ J => f (e j)) he
      change π (e.symm (e j)) = τ (e.symm (e j)) at hh
      simpa using hh
    · intro f
      let g : J → J := fun j => f (e j)
      have hg : Function.Injective g := f.injective.comp e.injective
      let π : Equiv.Perm J :=
        Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
      refine ⟨π, ?_⟩
      ext i
      change f (e (e.symm i)) = f i
      simp
  calc
    aiMinor A = ∑ π : Equiv.Perm J, ∏ i, A i (u π i) :=
      ((Equiv.ofBijective u hb).sum_comp (fun f : I ↪ J => ∏ i, A i (f i))).symm
    _ = ∑ π : Equiv.Perm J, ∏ j, A (e j) (π j) := by
      apply Finset.sum_congr rfl
      intro π _
      calc
        _ = ∏ j, A (e j) (u π (e j)) :=
          (e.prod_comp (fun i => A i (u π i))).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro j _
          change A (e j) (π (e.symm (e j))) = A (e j) (π j)
          rw [e.symm_apply_apply]
    _ = _ := by
      rw [Matrix.det_apply]
      apply Finset.sum_congr rfl
      intro π _
      let x : R := ∏ j, A (e j) (π j)
      change x = Equiv.Perm.sign π • x
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
      · simp [hs]
      · have hn : -x = x := by
          calc
            -x = -x + (x + x) := by rw [CharTwo.add_self_eq_zero, add_zero]
            _ = x := by simp [← add_assoc]
        symm
        simpa [hs, Units.smul_def] using hn

-- With `leaf := det` this evaluates the sum. With unit weights and unit
-- leaves in ℕ it counts the determinant calls in the very same recursion.
noncomputable def aiRun {J R S : Type} [Fintype J] [CommSemiring R] [CommSemiring S]
    (weight : R → S) (leaf : Matrix J J R → S) :
    List (R × (J → R)) → {I : Type} → [Fintype I] → (I → J → R) → S
  | [], I, _, A =>
    if h : Fintype.card I = Fintype.card J then leaf (aiSquare A h) else 0
  | v :: t, I, _, A =>
    if Fintype.card J < Fintype.card I ∨ Fintype.card I + (t.length + 1) < Fintype.card J
    then 0
    else weight v.1 * aiRun weight leaf t A + aiRun weight leaf t (aiInsert A v.2) +
      ∑ i, aiRun weight leaf t (aiMerge A v.2 i)

theorem aiRun_det {I J R : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2] (A : I → J → R) (t : List (R × (J → R))) :
    aiRun id (fun M => M.det) t A = aiState A t := by
  classical
  induction t generalizing I with
  | nil =>
    rw [aiRun, aiState_nil]
    by_cases h : Fintype.card I = Fintype.card J
    · simpa only [dif_pos h, if_pos h] using (aiMinor_det A h).symm
    · rw [dif_neg h, if_neg h]
  | cons v t ih =>
    obtain ⟨c,b⟩ := v
    rw [aiRun]
    split_ifs with h
    · rcases h with h | h
      · exact (aiState_over A _ h).symm
      · exact (aiState_prune A _ h).symm
    · rw [aiState_cons]
      simp only [id_eq, ih]

private theorem aiRun_deficit {I J R S : Type} [Fintype I] [Fintype J]
    [CommSemiring R] [CommSemiring S] (weight : R → S) (leaf : Matrix J J R → S)
    (t : List (R × (J → R))) (A : I → J → R)
    (h : Fintype.card I + t.length < Fintype.card J) :
    aiRun weight leaf t A = 0 := by
  cases t with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at h
    simp [aiRun, h.ne]
  | cons v t =>
    rw [aiRun, if_pos (Or.inr h)]

theorem aiRun_count_le {J R : Type} [Fintype J] [CommSemiring R]
    (t : List (R × (J → R))) {I : Type} [Fintype I] (A : I → J → R)
    (k : ℕ) (hk : Fintype.card I + t.length = Fintype.card J + k) :
    aiRun (fun _ : R => (1 : ℕ)) (fun _ => 1) t A ≤
      t.length.choose k * (Fintype.card J + 1)^k := by
  classical
  induction t generalizing I k with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hk
    by_cases h : Fintype.card I = Fintype.card J
    · have hk0 : k = 0 := by omega
      subst k
      simp [aiRun, h]
    · simp [aiRun, h]
  | cons v t ih =>
    simp only [List.length_cons] at hk ⊢
    rw [aiRun]
    split_ifs with hx
    · exact Nat.zero_le _
    · have hi : Fintype.card I ≤ Fintype.card J := by omega
      have hnew : Fintype.card (Option I) + t.length = Fintype.card J + k := by
        rw [Fintype.card_option]
        omega
      have hins := ih (aiInsert A v.2) k hnew
      cases k with
      | zero =>
        have hd : Fintype.card I + t.length < Fintype.card J := by omega
        have hzero (B : I → J → R) :
            aiRun (fun _ : R => (1 : ℕ)) (fun _ => 1) t B = 0 :=
          aiRun_deficit _ _ t B hd
        simpa [hzero] using hins
      | succ k =>
        have hsame : Fintype.card I + t.length = Fintype.card J + k := by omega
        let B := t.length.choose k * (Fintype.card J + 1)^k
        let D := t.length.choose (k+1) * (Fintype.card J + 1)^(k+1)
        have h₀ : aiRun (fun _ : R => (1 : ℕ)) (fun _ => 1) t A ≤ B := ih A k hsame
        have hsum :
            (∑ i, aiRun (fun _ : R => (1 : ℕ)) (fun _ => 1) t (aiMerge A v.2 i)) ≤
              Fintype.card I * B := by
          calc
            _ ≤ ∑ _i : I, B :=
              Finset.sum_le_sum fun i _ => ih (aiMerge A v.2 i) k hsame
            _ = _ := by simp
        calc
          _ ≤ B + D + Fintype.card I * B := by
            simpa only [one_mul] using Nat.add_le_add (Nat.add_le_add h₀ hins) hsum
          _ ≤ B + D + Fintype.card J * B :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
          _ = _ := by
            simp only [B, D, Nat.choose_succ_succ, pow_succ]
            ring

private theorem aiMinor_empty {J R : Type} [Fintype J] [CommSemiring R]
    (A : Fin 0 → J → R) : aiMinor A = 1 := by
  classical
  let z : Fin 0 ↪ J := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  calc
    aiMinor A = ∏ i, A i (z i) := by
      apply Finset.sum_eq_single z
      · intro f _ hf
        exact (hf (by ext i <;> exact Fin.elim0 i)).elim
      · simp
    _ = _ := by simp

theorem aiBoolean_sum_via_det {J R : Type} [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2] (t : List (R × (J → R))) :
    (∑ e : J → Bool, (t.map (fun v => v.1 + ∑ j, if e j then v.2 j else 0)).prod) =
      aiRun id (fun M => M.det) t (fun (i : Fin 0) (_ : J) => (Fin.elim0 i : R)) := by
  classical
  rw [aiRun_det]
  simp [aiState, aiMinor_empty]



end Problem
