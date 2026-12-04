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

theorem block_sum_partition_determinants
    {I J R : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2]
    (B : J → Type) [∀ j, Fintype (B j)]
    (hcard : ∀ j, (Fintype.card (B j) : R) = 0)
    (w : ∀ (_ : I) (j : J), B j → R) :
    ∃ (K : Finset (Setoid I)) (rep : K → I → J),
      (∀ k, Function.Surjective (rep k) ∧ Setoid.ker (rep k) = k.val) ∧
      (∀ g : I → J, Function.Surjective g → Setoid.ker g ∈ K) ∧
      (∑ e : (j : J) → B j, ∏ i : I, ∑ j : J, w i j (e j)) =
        ∑ k : K, (Matrix.of fun a b : J =>
          ∑ z : B b, ∏ i ∈ Finset.univ.filter (fun i => rep k i = a), w i b z).det := by
  classical
  let U := (Finset.univ : Finset (I → J)).filter Function.Surjective
  let K := U.image (fun g => Setoid.ker g)
  have pick (k : K) : ∃ g ∈ U, Setoid.ker g = k.val :=
    Finset.mem_image.mp k.property
  let rep (k : K) : I → J := (pick k).choose
  have hr (k : K) : Function.Surjective (rep k) ∧ Setoid.ker (rep k) = k.val :=
    ⟨(Finset.mem_filter.mp (pick k).choose_spec.1).2, (pick k).choose_spec.2⟩
  have covers (g : I → J) (hg : Function.Surjective g) : Setoid.ker g ∈ K :=
    Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
  refine ⟨K, rep, hr, covers, ?_⟩

  let mass (g : I → J) : R :=
    ∑ e : (j : J) → B j, ∏ i : I, w i (g i) (e (g i))
  let M (g : I → J) : Matrix J J R := Matrix.of fun a b =>
    ∑ z : B b, ∏ i ∈ Finset.univ.filter (fun i => g i = a), w i b z
  have regroup (g : I → J) (v : I → R) :
      (∏ j : J, ∏ i ∈ Finset.univ.filter (fun i => g i = j), v i) = ∏ i, v i := by
    simp_rw [Finset.prod_filter]
    rw [Finset.prod_comm]
    simp
  have diagMass (g : I → J) : mass g = ∏ j : J, M g j j := by
    let H (j : J) (z : B j) : R :=
      ∏ i ∈ Finset.univ.filter (fun i => g i = j), w i j z
    change mass g = ∏ j : J, ∑ z : B j, H j z
    calc
      _ = ∑ e : (j : J) → B j, ∏ j : J, H j (e j) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← regroup g (fun i => w i (g i) (e (g i)))]
        apply Finset.prod_congr rfl
        intro j _
        apply Finset.prod_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by
        symm
        first | apply Fintype.prod_sum | apply Finset.prod_univ_sum | exact?
  have zeroMass (g : I → J) (hg : ¬ Function.Surjective g) : mass g = 0 := by
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hg
    rw [diagMass]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have emptyFiber : Finset.univ.filter (fun i : I => g i = j) = ∅ := by
      ext i
      simp [show g i ≠ j from fun h => hj ⟨i, h⟩]
    simp [M, emptyFiber, hcard j]

  have permMass (g : I → J) (σ : Equiv.Perm J) :
      mass (σ ∘ g) = ∏ a : J, M g a (σ a) := by
    calc
      _ = ∏ b : J, M (σ ∘ g) b b := diagMass _
      _ = ∏ a : J, M (σ ∘ g) (σ a) (σ a) := (σ.prod_comp _).symm
      _ = _ := by simp [M, Function.comp_def]
  have signTrivial (s : ℤˣ) (x : R) : s • x = x := by
    rcases Int.units_eq_one_or s with h | h
    · simp [h]
    · rw [h]
      change (-1 : ℤ) • x = x
      have hx : -x = x := by
        calc
          -x = -x + (x + x) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = x := by abel
      simpa using hx
  have orbitDet (g : I → J) :
      (∑ σ : Equiv.Perm J, mass (σ ∘ g)) = (M g).det := by
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    simpa only [signTrivial] using permMass g σ

  have kerPerm (g : I → J) (σ : Equiv.Perm J) :
      Setoid.ker (σ ∘ g) = Setoid.ker g := by
    apply Setoid.ext
    intro a b
    exact σ.injective.eq_iff
  have relabel {f g : I → J} (hf : Function.Surjective f) (hg : Function.Surjective g)
      (hk : Setoid.ker f = Setoid.ker g) : ∃ σ : Equiv.Perm J, σ ∘ f = g := by
    let s (j : J) : I := (hf j).choose
    have hs (j : J) : f (s j) = j := (hf j).choose_spec
    have same (a b : I) : f a = f b ↔ g a = g b := by
      change (Setoid.ker f).r a b ↔ (Setoid.ker g).r a b
      rw [hk]
    let u (j : J) := g (s j)
    have hu (i : I) : u (f i) = g i := (same _ _).mp (hs _)
    have hinj : Function.Injective u := by
      intro a b hab
      simpa only [hs] using (same (s a) (s b)).mpr hab
    have hsurj : Function.Surjective u := by
      intro j
      obtain ⟨i, rfl⟩ := hg j
      exact ⟨f i, hu i⟩
    exact ⟨Equiv.ofBijective u ⟨hinj, hsurj⟩, funext hu⟩

  have indexSum :
      (∑ p : K × Equiv.Perm J, mass (p.2 ∘ rep p.1)) = ∑ g ∈ U, mass g := by
    apply Finset.sum_bij (fun (p : K × Equiv.Perm J) _ => p.2 ∘ rep p.1)
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.surjective.comp (hr p.1).1⟩
    · rintro ⟨k, σ⟩ _ ⟨l, τ⟩ _ h
      change σ ∘ rep k = τ ∘ rep l at h
      have H := congrArg (fun g : I → J => Setoid.ker g) h
      change Setoid.ker (σ ∘ rep k) = Setoid.ker (τ ∘ rep l) at H
      have hkl : k = l := Subtype.ext (by simpa only [kerPerm, (hr k).2, (hr l).2] using H)
      subst l
      have hστ : σ = τ := by
        apply Equiv.ext
        intro j
        obtain ⟨i, rfl⟩ := (hr k).1 j
        exact congrFun h i
      rw [hστ]
    · intro g hg
      have hsurj := (Finset.mem_filter.mp hg).2
      let k : K := ⟨Setoid.ker g, covers g hsurj⟩
      obtain ⟨σ, hσ⟩ := relabel (hr k).1 hsurj (hr k).2
      exact ⟨(k, σ), Finset.mem_univ _, hσ⟩
    · intro p _
      rfl

  change _ = ∑ k : K, (M (rep k)).det
  calc
    _ = ∑ e : (j : J) → B j, ∑ g : I → J, ∏ i : I, w i (g i) (e (g i)) := by
      apply Finset.sum_congr rfl
      intro e _
      first | apply Fintype.prod_sum | apply Finset.prod_univ_sum | exact?
    _ = ∑ g : I → J, mass g := Finset.sum_comm
    _ = ∑ g ∈ U, mass g := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro g _ hg
      exact zeroMass g (fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    _ = ∑ p : K × Equiv.Perm J, mass (p.2 ∘ rep p.1) := indexSum.symm
    _ = ∑ k : K, ∑ σ : Equiv.Perm J, mass (σ ∘ rep k) := by rw [Fintype.sum_prod_type]
    _ = _ := Finset.sum_congr rfl fun k _ => orbitDet (rep k)



end Problem
