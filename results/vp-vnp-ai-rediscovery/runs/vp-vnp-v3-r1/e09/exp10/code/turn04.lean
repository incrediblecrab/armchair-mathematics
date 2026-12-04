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

private theorem e3sq_one (z : ZMod 3) : z ≠ 0 → z * z = 1 := by
  intro hz
  fin_cases z
  · exact (hz rfl).elim
  · decide
  · decide

open scoped Classical

noncomputable def e3Euler {E R : Type} [CommRing R] (i : E) :
    MvPolynomial E R →+ MvPolynomial E R where
  toFun p := X i * pderiv i p
  map_zero' := by simp
  map_add' p q := by simp [mul_add]

theorem e3Euler_monomial {E R : Type} [CommRing R] (i : E)
    (d : E →₀ ℕ) (c : R) :
    e3Euler i (monomial d c) = monomial d (c * (d i : R)) := by
  change X i * pderiv i (monomial d c) = _
  rw [pderiv_monomial]
  by_cases h : d i = 0
  · simp [h]
  · rw [mul_comm, show (X i : MvPolynomial E R) = monomial (Finsupp.single i 1) 1 from rfl,
        monomial_mul_monomial, Finsupp.sub_add_single_one_cancel h, mul_one]

noncomputable def e3Keep {E R : Type} [CommRing R] (i : E) :
    MvPolynomial E R →+ MvPolynomial E R :=
  AddMonoidHom.id _ - (e3Euler i).comp (e3Euler i)

theorem e3Keep_monomial {E R : Type} [CommRing R] [Algebra (ZMod 3) R]
    (i : E) (d : E →₀ ℕ) (c : R) :
    e3Keep i (monomial d c) = if 3 ∣ d i then monomial d c else 0 := by
  change monomial d c - e3Euler i (e3Euler i (monomial d c)) = _
  rw [e3Euler_monomial, e3Euler_monomial]
  by_cases h : 3 ∣ d i
  · have hz := (ZMod.natCast_eq_zero_iff (d i) 3).2 h
    have hr : (d i : R) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg (algebraMap (ZMod 3) R) hz
    simp [h, hr]
  · have hz : (d i : ZMod 3) ≠ 0 := fun he => h ((ZMod.natCast_eq_zero_iff _ _).1 he)
    have hr : (d i : R) * (d i : R) = 1 := by
      simpa only [map_mul, map_one, map_natCast] using
        congrArg (algebraMap (ZMod 3) R) (e3sq_one _ hz)
    simp [h, mul_assoc, hr]

noncomputable def e3Many {E R : Type} [CommRing R] :
    List E → (MvPolynomial E R →+ MvPolynomial E R)
  | [] => AddMonoidHom.id _
  | i :: L => (e3Keep i).comp (e3Many L)

theorem e3Many_monomial {E R : Type} [CommRing R] [Algebra (ZMod 3) R]
    (L : List E) (d : E →₀ ℕ) (c : R) :
    e3Many L (monomial d c) =
      if ∀ i ∈ L, 3 ∣ d i then monomial d c else 0 := by
  induction L with
  | nil => simp [e3Many]
  | cons i L ih =>
    change e3Keep i (e3Many L (monomial d c)) = _
    rw [ih]
    have hc : (∀ j ∈ i :: L, 3 ∣ d j) ↔ (3 ∣ d i) ∧ ∀ j ∈ L, 3 ∣ d j := by simp
    by_cases ht : ∀ j ∈ L, 3 ∣ d j
    · rw [if_pos ht, e3Keep_monomial]
      by_cases hi : 3 ∣ d i
      · rw [if_pos hi, if_pos (hc.mpr ⟨hi, ht⟩)]
      · rw [if_neg hi, if_neg (fun h => hi (hc.mp h).1)]
    · rw [if_neg ht, map_zero, if_neg (fun h => ht (hc.mp h).2)]

theorem e3Product_monomial {I E R : Type} [CommRing R] (s : Finset I)
    (d : I → E →₀ ℕ) (c : I → R) :
    (∏ i ∈ s, monomial (d i) (c i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

theorem e3Weighted {I E R : Type} [Fintype I] [CommRing R] [Algebra (ZMod 3) R]
    {J : I → Type} [∀ i, Fintype (J i)] (L : List E)
    (tag : ∀ i, J i → E) (wt : ∀ i, J i → R) :
    (eval (fun _ : E => (1 : R)))
      (e3Many L (∏ i, ∑ j, monomial (Finsupp.single (tag i j) 1) (wt i j))) =
    ∑ p : (i : I) → J i,
      if ∀ k ∈ L, 3 ∣ (∑ i, Finsupp.single (tag i (p i)) (1 : ℕ)) k
      then ∏ i, wt i (p i) else 0 := by
  classical
  rw [Fintype.prod_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [e3Product_monomial, e3Many_monomial]
  split <;> simp [eval_monomial, Finsupp.prod]

section Incidence
variable {I E : Type} {nodes : E → Finset I}

abbrev e3Sel (nodes : E → Finset I) := (v : I) → {e : E // v ∈ nodes e}

def e3Closed (p : e3Sel nodes) : Prop :=
  ∀ v w, w ∈ nodes (p v).val → (p w).val = (p v).val

def e3Perfect (nodes : E → Finset I) (S : Finset E) : Prop :=
  ∀ v, ∃! e, e ∈ S ∧ v ∈ nodes e

variable [Fintype I]

noncomputable def e3Fiber (p : e3Sel nodes) (e : E) : Finset I :=
  Finset.univ.filter (fun v => (p v).val = e)

theorem e3MemFiber (p : e3Sel nodes) (e : E) (v : I) :
    v ∈ e3Fiber p e ↔ (p v).val = e := by simp [e3Fiber]

theorem e3Fiber_sub (p : e3Sel nodes) (e : E) : e3Fiber p e ⊆ nodes e := by
  intro v hv
  rw [← (e3MemFiber p e v).mp hv]
  exact (p v).property

theorem e3Count (p : e3Sel nodes) (e : E) :
    (∑ v, Finsupp.single (p v).val (1 : ℕ)) e = (e3Fiber p e).card := by
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, e3Fiber, Finset.card_filter]

theorem e3Criterion (hn : ∀ e, (nodes e).card = 3) (p : e3Sel nodes) :
    (∀ e, 3 ∣ (∑ v, Finsupp.single (p v).val (1 : ℕ)) e) ↔ e3Closed p := by
  simp only [e3Count]
  constructor
  · intro h v w hw
    let e := (p v).val
    have hpos : 0 < (e3Fiber p e).card :=
      Finset.card_pos.mpr ⟨v, (e3MemFiber p e v).mpr rfl⟩
    have hsub := e3Fiber_sub p e
    have hle := Finset.card_le_card hsub
    have hd := h e
    have he := hn e
    have hfull : e3Fiber p e = nodes e :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    exact (e3MemFiber p e w).mp (hfull.symm ▸ hw)
  · intro h e
    by_cases hne : (e3Fiber p e).Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hv' := (e3MemFiber p e v).mp hv
      have hfull : e3Fiber p e = nodes e := by
        apply Finset.Subset.antisymm (e3Fiber_sub p e)
        intro w hw
        apply (e3MemFiber p e w).mpr
        rw [← hv'] at hw ⊢
        exact h v w hw
      rw [hfull, hn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

noncomputable def e3Used (p : e3Sel nodes) : Finset E :=
  Finset.univ.image (fun v => (p v).val)

theorem e3MemUsed (p : e3Sel nodes) (e : E) :
    e ∈ e3Used p ↔ ∃ v, (p v).val = e := by simp [e3Used]

theorem e3Used_perfect (p : e3Sel nodes) (h : e3Closed p) :
    e3Perfect nodes (e3Used p) := by
  intro v
  refine ⟨(p v).val, ⟨(e3MemUsed p _).mpr ⟨v, rfl⟩, (p v).property⟩, ?_⟩
  rintro e ⟨he, hv⟩
  obtain ⟨w, rfl⟩ := (e3MemUsed p e).mp he
  exact (h w v hv).symm

noncomputable def e3Select (S : Finset E) (hS : e3Perfect nodes S) : e3Sel nodes :=
  fun v => ⟨(hS v).choose, (hS v).choose_spec.1.2⟩

theorem e3Select_mem (S : Finset E) (hS : e3Perfect nodes S) (v : I) :
    (e3Select S hS v).val ∈ S := (hS v).choose_spec.1.1

theorem e3Select_eq (S : Finset E) (hS : e3Perfect nodes S)
    {e : E} (he : e ∈ S) {v : I} (hv : v ∈ nodes e) :
    (e3Select S hS v).val = e := ((hS v).choose_spec.2 e ⟨he, hv⟩).symm

noncomputable def e3Equiv (hne : ∀ e, (nodes e).Nonempty) :
    {p : e3Sel nodes // e3Closed p} ≃ {S : Finset E // e3Perfect nodes S} where
  toFun p := ⟨e3Used p.val, e3Used_perfect p.val p.property⟩
  invFun S := ⟨e3Select S.val S.property, fun v _ hw =>
    e3Select_eq S.val S.property (e3Select_mem _ _ v) hw⟩
  left_inv p := by
    apply Subtype.ext
    funext v
    exact Subtype.ext (e3Select_eq _ _ ((e3MemUsed p.val _).mpr ⟨v, rfl⟩) (p.val v).property)
  right_inv S := by
    apply Subtype.ext
    ext e
    change e ∈ e3Used (e3Select S.val S.property) ↔ _
    rw [e3MemUsed]
    constructor
    · rintro ⟨v, rfl⟩
      exact e3Select_mem _ _ _
    · intro he
      obtain ⟨v, hv⟩ := hne e
      exact ⟨v, e3Select_eq _ _ he hv⟩

theorem e3Weight {R : Type} [CommMonoid R] (root : E → I)
    (hr : ∀ e, root e ∈ nodes e) (wt : E → R) (p : e3Sel nodes) (h : e3Closed p) :
    (∏ v, if v = root (p v).val then wt (p v).val else 1) = ∏ e ∈ e3Used p, wt e := by
  rw [← Finset.prod_filter]
  apply Finset.prod_bij (fun v _ => (p v).val)
  · intro v _
    exact (e3MemUsed p _).mpr ⟨v, rfl⟩
  · intro v hv w hw he
    have hv' := (Finset.mem_filter.mp hv).2
    have hw' := (Finset.mem_filter.mp hw).2
    exact hv'.trans ((congrArg root he).trans hw'.symm)
  · intro e he
    obtain ⟨v, rfl⟩ := (e3MemUsed p e).mp he
    have hh := h v (root (p v).val) (hr _)
    refine ⟨root (p v).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hh⟩
    exact (congrArg root hh).symm
  · intros
    rfl

private theorem e3SumIf {A R : Type} [Fintype A] [AddCommMonoid R]
    (Q : A → Prop) (f : A → R) :
    (∑ a, if Q a then f a else 0) = ∑ a : {x // Q x}, f a.val := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subtype
  simp

theorem e3Matching [Fintype E] {R : Type} [CommRing R] [Algebra (ZMod 3) R]
    (hn : ∀ e, (nodes e).card = 3) (root : E → I) (hr : ∀ e, root e ∈ nodes e)
    (wt : E → R) :
    eval (fun _ : E => (1 : R))
      (e3Many (Finset.univ : Finset E).toList
        (∏ v, ∑ e : {e : E // v ∈ nodes e},
          monomial (Finsupp.single e.val 1) (if v = root e.val then wt e.val else 1))) =
      ∑ S : {S : Finset E // e3Perfect nodes S}, ∏ e ∈ S.val, wt e := by
  rw [e3Weighted (J := fun v : I => {e : E // v ∈ nodes e}) (Finset.univ : Finset E).toList
    (fun _ e => e.val) (fun v e => if v = root e.val then wt e.val else 1)]
  have htest (p : e3Sel nodes) :
      (∀ k ∈ (Finset.univ : Finset E).toList,
        3 ∣ (∑ v, Finsupp.single (p v).val (1 : ℕ)) k) ↔ e3Closed p := by
    simpa using e3Criterion hn p
  simp only [htest]
  rw [e3SumIf]
  exact Fintype.sum_equiv (e3Equiv (fun e => ⟨root e, hr e⟩)) _ _
    (fun p => e3Weight root hr wt p.val p.property)

end Incidence



end Problem
