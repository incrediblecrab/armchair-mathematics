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

/-- Over characteristic two, a Boolean sum with as many factors as witness
blocks is a determinant if each factor is additive across the blocks. Within
a block the functions `a j i` may be arbitrary. Taking `D i = Bool` gives
one bit per block; `R` may itself be a polynomial ring. -/
theorem sum_block_additive_product_eq_det
    {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [CharP R 2]
    (D : I → Type*) [∀ i, Fintype (D i)]
    (hD : ∀ i, (Fintype.card (D i) : R) = 0)
    (b : I → R) (a : I → (i : I) → D i → R) :
    (∑ e : (i : I) → D i, ∏ j, (b j + ∑ i, a j i (e i))) =
      (Matrix.of fun j i => ∑ x : D i, a j i x).det := by
  classical
  let w (e : (i : I) → D i) (j : I) (u : Option I) : R :=
    match u with
    | none => b j
    | some i => a j i (e i)
  let c (φ : I → Option I) : R :=
    ∏ j, if φ j = none then b j else 1
  let t (φ : I → Option I) (i : I) (x : D i) : R :=
    ∏ j, if φ j = some i then a j i x else 1
  let v (φ : I → Option I) : R :=
    c φ * ∏ i, ∑ x : D i, t φ i x
  have hgroup (e : (i : I) → D i) (φ : I → Option I) :
      (∏ j, w e j (φ j)) = c φ * ∏ i, t φ i (e i) := by
    have hswap :
        (∏ i, ∏ j, if φ j = some i then a j i (e i) else 1) =
          ∏ j, ∏ i, if φ j = some i then a j i (e i) else 1 :=
      Finset.prod_comm
    dsimp only [c, t]
    rw [hswap, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    cases hj : φ j <;> simp [w, hj]
  have hval (φ : I → Option I) :
      (∑ e : (i : I) → D i, ∏ j, w e j (φ j)) = v φ := by
    simp only [hgroup, v, Fintype.prod_sum, Finset.mul_sum]
  let enc (σ : Equiv.Perm I) : I → Option I := fun j => some (σ.symm j)
  have henc : Function.Injective enc := by
    intro σ τ h
    have hh : σ.symm = τ.symm := by
      ext j
      exact Option.some.inj (congrFun h j)
    simpa using congrArg (fun u : Equiv.Perm I => u.symm) hh
  have hzero (φ : I → Option I) (hφ : φ ∉ Finset.univ.image enc) :
      v φ = 0 := by
    have hmiss : ∃ i, ∀ j, φ j ≠ some i := by
      by_contra! hall
      choose g hg using hall
      have hinj : Function.Injective g := by
        intro i j hij
        exact Option.some.inj ((hg i).symm.trans ((congrArg φ hij).trans (hg j)))
      have hsurj : Function.Surjective g := by
        first
        | exact Finite.surjective_of_injective hinj
        | exact Finite.injective_iff_surjective.mp hinj
      let u : Equiv.Perm I := Equiv.ofBijective g ⟨hinj, hsurj⟩
      apply hφ
      refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
      funext j
      have hx : g (u.symm j) = j := u.apply_symm_apply j
      exact (hg (u.symm j)).symm.trans (congrArg φ hx)
    obtain ⟨i, hi⟩ := hmiss
    change c φ * (∏ k, ∑ x : D k, t φ k x) = 0
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [t, hi, hD]
  have hperm (σ : Equiv.Perm I) :
      v (enc σ) = ∏ i, ∑ x : D i, a (σ i) i x := by
    have heq (j i : I) : σ.symm j = i ↔ j = σ i := by
      constructor
      · intro h
        rw [← h, σ.apply_symm_apply]
      · rintro rfl
        exact σ.symm_apply_apply _
    simp [v, c, t, enc, heq]
  have hsign (u : ℤˣ) (z : R) : u • z = z := by
    have hu : u = 1 ∨ u = -1 := by
      first | exact Int.units_eq_one_or u | exact?
    rcases hu with h | h
    · simp [h]
    · rw [h]
      change (-1 : ℤ) • z = z
      have hn : -z = z := by
        calc
          -z = -z + (z + z) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = z := by abel
      simpa using hn
  calc
    _ = ∑ e : (i : I) → D i, ∏ j, ∑ u : Option I, w e j u := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.prod_congr rfl
      intro j _
      simp [Fintype.sum_option, w, add_comm]
    _ = ∑ e : (i : I) → D i, ∑ φ : I → Option I, ∏ j, w e j (φ j) := by
      simp only [Fintype.prod_sum]
    _ = ∑ φ : I → Option I, ∑ e : (i : I) → D i, ∏ j, w e j (φ j) :=
      Finset.sum_comm
    _ = ∑ φ : I → Option I, v φ := by simp only [hval]
    _ = ∑ φ ∈ Finset.univ.image enc, v φ := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun φ _ hφ => hzero φ hφ
    _ = ∑ σ : Equiv.Perm I, ∏ i, ∑ x : D i, a (σ i) i x := by
      rw [Finset.sum_image (fun x _ y _ h => henc h)]
      exact Finset.sum_congr rfl fun σ _ => hperm σ
    _ = _ := by
      first
      | simpa only [Matrix.det_apply, Matrix.of_apply, hsign]
      | simpa only [Matrix.det_apply', Matrix.of_apply, hsign]



end Problem
