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

namespace CountableScalarReflection

open MvPolynomial

variable {F : Type} [Field F]

private abbrev Word (m : ℕ) (A : Type) :=
  Σ t : Finset (Fin m →₀ ℕ), (t → A)

private noncomputable def wordVal {m : ℕ} {A : Type} (v : A → F) (w : Word m A) :
    MvPolynomial (Fin m) F := by
  classical
  exact ∑ j ∈ w.1, if hj : j ∈ w.1 then monomial j (v (w.2 ⟨j, hj⟩)) else 0

private noncomputable def chosenLines {V : Type} (p : MvPolynomial V F) (s : ℕ) :
    ℕ → MvPolynomial V F := by
  classical
  exact if h : Computes p s then Classical.choose h else fun _ => 0

private abbrev Query (A : Type) := Σ m : ℕ, Word m A × ℕ × ℕ

private abbrev Instruction (A : Type) :=
  A ⊕ ((A × A) ⊕ ((A × A) ⊕ (A ⊕ (A ⊕ Query A))))

private noncomputable def nextValue (S : Set F) : Instruction S → F
  | .inl x => x.val
  | .inr (.inl xy) => xy.1.val + xy.2.val
  | .inr (.inr (.inl xy)) => xy.1.val * xy.2.val
  | .inr (.inr (.inr (.inl x))) => -x.val
  | .inr (.inr (.inr (.inr (.inl x)))) => x.val⁻¹
  | .inr (.inr (.inr (.inr (.inr r)))) =>
    (chosenLines (wordVal (fun x : S => x.val) r.2.1) r.2.2.1 r.2.2.2).coeff 0

private noncomputable def stage (F : Type) [Field F] : ℕ → Set F
  | 0 => {0, 1}
  | n + 1 => Set.range (nextValue (stage F n))

private theorem stageMono (F : Type) [Field F] : Monotone (stage F) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact ⟨.inl ⟨x, hx⟩, rfl⟩

private theorem stageCountable (F : Type) [Field F] (n : ℕ) : (stage F n).Countable := by
  classical
  induction n with
  | zero => exact ((Set.finite_singleton (1 : F)).insert 0).countable
  | succ n ih =>
    haveI : Countable (stage F n) := by
      first | exact ih | exact ih.to_subtype | letI := ih.toEncodable; infer_instance
    exact Set.countable_range (nextValue (stage F n))

private noncomputable def hull (F : Type) [Field F] : Subfield F where
  carrier := ⋃ n, stage F n
  zero_mem' := Set.mem_iUnion.mpr ⟨0, by simp [stage]⟩
  one_mem' := Set.mem_iUnion.mpr ⟨0, by simp [stage]⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    have hx' := stageMono F (Nat.le_max_left m n) hm
    have hy' := stageMono F (Nat.le_max_right m n) hn
    exact Set.mem_iUnion.mpr ⟨max m n + 1, ⟨.inr (.inl (⟨x, hx'⟩, ⟨y, hy'⟩)), rfl⟩⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    have hx' := stageMono F (Nat.le_max_left m n) hm
    have hy' := stageMono F (Nat.le_max_right m n) hn
    exact Set.mem_iUnion.mpr
      ⟨max m n + 1, ⟨.inr (.inr (.inl (⟨x, hx'⟩, ⟨y, hy'⟩))), rfl⟩⟩
  neg_mem' := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, ⟨.inr (.inr (.inr (.inl ⟨x, hn⟩))), rfl⟩⟩
  inv_mem' := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, ⟨.inr (.inr (.inr (.inr (.inl ⟨x, hn⟩)))), rfl⟩⟩

private theorem hullCountable (F : Type) [Field F] : Countable (hull F) := by
  have h : (⋃ n, stage F n).Countable := Set.countable_iUnion (stageCountable F)
  change Countable ↥(⋃ n, stage F n)
  first | exact h | exact h.to_subtype | letI := h.toEncodable; infer_instance

private theorem presentation (F : Type) [Field F] {m : ℕ}
    (p : MvPolynomial (Fin m) (hull F)) :
    ∃ n (w : Word m (stage F n)),
      wordVal (fun x : stage F n => x.val) w = MvPolynomial.map (hull F).subtype p := by
  classical
  have common (t : Finset (Fin m →₀ ℕ)) :
      ∃ n, ∀ j ∈ t, (p.coeff j).val ∈ stage F n := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert j t _ ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp
        (show (p.coeff j).val ∈ ⋃ i, stage F i from (p.coeff j).property)
      refine ⟨max k n, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact stageMono F (Nat.le_max_left _ _) hk
      · exact stageMono F (Nat.le_max_right _ _) (hn l hl)
  obtain ⟨n, hn⟩ := common p.support
  let w : Word m (stage F n) :=
    ⟨p.support, fun j => ⟨(p.coeff j.val).val, hn j.val j.property⟩⟩
  refine ⟨n, w, ?_⟩
  calc
    _ = MvPolynomial.map (hull F).subtype
        (∑ j ∈ p.support, monomial j (p.coeff j)) := by
          unfold wordVal
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j hj
          simp [w, hj, MvPolynomial.map_monomial]
    _ = _ := congrArg (MvPolynomial.map (hull F).subtype) p.as_sum.symm

private theorem reflectFin (F : Type) [Field F] {m s : ℕ}
    (p : MvPolynomial (Fin m) (hull F))
    (hc : Computes (MvPolynomial.map (hull F).subtype p) s) : Computes p s := by
  classical
  let φ := MvPolynomial.map (σ := Fin m) (hull F).subtype
  let t := Classical.choose hc
  obtain ⟨hl, out, ho, he⟩ :
      (∀ k < s, (∃ v, t k = X v) ∨ (∃ a, t k = C a) ∨
        (∃ i < k, ∃ j < k, t k = t i + t j) ∨
        (∃ i < k, ∃ j < k, t k = t i * t j)) ∧ ∃ k < s, t k = φ p :=
    Classical.choose_spec hc
  obtain ⟨n, w, hw⟩ := presentation F p
  have constants (k : ℕ) : (t k).coeff 0 ∈ hull F := by
    have hm : (chosenLines (wordVal (fun x : stage F n => x.val) w) s k).coeff 0 ∈
        stage F (n + 1) :=
      ⟨.inr (.inr (.inr (.inr (.inr ⟨m, w, s, k⟩)))), rfl⟩
    exact Set.mem_iUnion.mpr ⟨n + 1, by
      simpa only [hw, chosenLines, dif_pos hc, t] using hm⟩
  have inj : Function.Injective φ := by
    intro x y h
    apply MvPolynomial.ext
    intro j
    apply Subtype.ext
    simpa only [φ, MvPolynomial.coeff_map] using
      congrArg (fun q : MvPolynomial (Fin m) F => q.coeff j) h
  have inImage (k : ℕ) (hk : k < s) : ∃ q, φ q = t k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases hl k hk with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨X v, by simp [φ, h]⟩
      · have ha : a ∈ hull F := by simpa [h] using constants k
        exact ⟨C (⟨a, ha⟩ : hull F), by simp [φ, h]⟩
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans hk)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans hk)
        exact ⟨x + y, by rw [map_add, hx, hy, h]⟩
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans hk)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans hk)
        exact ⟨x * y, by rw [map_mul, hx, hy, h]⟩
  let u (k : ℕ) := if hk : k < s then Classical.choose (inImage k hk) else 0
  have hu (k : ℕ) (hk : k < s) : φ (u k) = t k := by
    simpa only [u, dif_pos hk] using Classical.choose_spec (inImage k hk)
  refine ⟨u, ?_, out, ho, inj ((hu out ho).trans he)⟩
  intro k hk
  rcases hl k hk with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, inj ((hu k hk).trans (h.trans (by simp [φ])))⟩
  · have ha : a ∈ hull F := by simpa [h] using constants k
    exact Or.inr (Or.inl ⟨⟨a, ha⟩, inj ((hu k hk).trans (h.trans (by simp [φ])))⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, inj ?_⟩))
    simpa only [map_add, hu k hk, hu i (hi.trans hk), hu j (hj.trans hk)] using h
  · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, inj ?_⟩))
    simpa only [map_mul, hu k hk, hu i (hi.trans hk), hu j (hj.trans hk)] using h

private theorem reflectCircuit (F : Type) [Field F] {V : Type} [Fintype V]
    (p : MvPolynomial V (hull F)) {s : ℕ}
    (hc : Computes (MvPolynomial.map (hull F).subtype p) s) : Computes p s := by
  classical
  let e := Fintype.equivFin V
  have comm (q : MvPolynomial V (hull F)) :
      rename e (MvPolynomial.map (hull F).subtype q) =
        MvPolynomial.map (hull F).subtype (rename e q) := by
    induction q using MvPolynomial.induction_on <;> simp_all
  have back (q : MvPolynomial V (hull F)) : rename e.symm (rename e q) = q := by
    induction q using MvPolynomial.induction_on <;> simp_all
  have h₁ := computes_rename e hc
  rw [comm] at h₁
  have h₂ := computes_rename e.symm (reflectFin F _ h₁)
  rwa [back] at h₂

variable {K L : Type} [Field K] [Field L]

private theorem degreeMap {V : Type} (φ : K →+* L) (p : MvPolynomial V K) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  have hs : (MvPolynomial.map φ p).support = p.support := by
    ext m
    change m ∈ (MvPolynomial.map φ p).coeff.support ↔ m ∈ p.coeff.support
    simp only [Finsupp.mem_support_iff, MvPolynomial.coeff_map]
    constructor
    · intro h he
      exact h (by rw [he, map_zero])
    · intro h he
      exact h (φ.injective (he.trans (map_zero φ).symm))
  unfold MvPolynomial.totalDegree
  rw [hs]

private theorem mapCircuit {V : Type} (φ : K →+* L) {p : MvPolynomial V K} {s : ℕ}
    (h : Computes p s) : Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let ψ := MvPolynomial.map (σ := V) φ
  refine ⟨fun i => ψ (l i), ?_, k, hk, congrArg ψ hout⟩
  intro t ht
  rcases hl t ht with ⟨v, e⟩ | ⟨a, e⟩ | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
  · exact Or.inl ⟨v, by simp [ψ, e]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [ψ, e]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [e]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [e]⟩))

private noncomputable def liftFamily (φ : K →+* L) (f : Family K) : Family L where
  vars := f.vars
  fin := f.fin
  poly n := MvPolynomial.map φ (f.poly n)

private theorem liftVP (φ : K →+* L) (f : Family K) (h : f ∈ VP K) :
    liftFamily φ f ∈ VP L := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  exact ⟨hv, (degreeMap φ _).le.trans hd, mapCircuit φ hc⟩

private theorem mapBits {V : Type} {r : ℕ} (φ : K →+* L) (e : Fin r → Bool)
    (g : MvPolynomial (V ⊕ Fin r) K) :
    MvPolynomial.map φ
        (aeval (Sum.elim (X : V → MvPolynomial V K) fun i => if e i then 1 else 0) g) =
      aeval (Sum.elim (X : V → MvPolynomial V L) fun i => if e i then 1 else 0)
        (MvPolynomial.map φ g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    cases v with
    | inl v => simp
    | inr i => cases he : e i <;> simp [he]

private theorem hullCollapse (F : Type) [Field F] (h : VP F = VNP F) :
    VP (hull F) = VNP (hull F) := by
  classical
  apply Set.Subset.antisymm (vp_subset_vnp _)
  intro f hf
  let φ := (hull F).subtype
  obtain ⟨r, g, hg, he⟩ := hf
  have hfl : liftFamily φ f ∈ VNP F := by
    refine ⟨r, fun n => MvPolynomial.map φ (g n), ?_, ?_⟩
    · exact liftVP φ ({vars := fun n => f.vars n ⊕ Fin (r n), poly := g} : Family (hull F)) hg
    · intro n
      change MvPolynomial.map φ (f.poly n) = _
      rw [he n, map_sum]
      exact Finset.sum_congr rfl fun e _ => mapBits φ e (g n)
  rw [← h] at hfl
  obtain ⟨a, ha⟩ := hfl
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  exact ⟨hv, (degreeMap φ (f.poly n)).symm.le.trans hd, reflectCircuit F _ hc⟩

/-- If there is a counterexample field, there is a countable one. -/
theorem notP_iff_countable_collapse :
    ¬ P ↔ ∃ (K : Type) (_ : Field K), Countable K ∧ VP K = VNP K := by
  constructor
  · intro hn
    obtain ⟨F, inst, hF⟩ := notP_iff_field_eq.mp hn
    letI : Field F := inst
    exact ⟨hull F, inferInstance, hullCountable F, hullCollapse F hF⟩
  · rintro ⟨F, inst, _, hF⟩
    exact notP_iff_field_eq.mpr ⟨F, inst, hF⟩

end CountableScalarReflection



end Problem
