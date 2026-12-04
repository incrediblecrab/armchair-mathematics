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

namespace CountableReduction

set_option maxHeartbeats 2000000

private theorem countableHull {I B : Type} [Countable I]
    (A : I → Type) [∀ i, Fintype (A i)] (b : B)
    (act : ∀ i, (A i → B) → B) :
    ∃ S : Set B, S.Countable ∧ b ∈ S ∧
      ∀ i (a : A i → B), (∀ j, a j ∈ S) → act i a ∈ S := by
  classical
  let grow (S : Set B) : Set B :=
    S ∪ Set.range (fun z : (Σ i : I, A i → ↥S) =>
      act z.1 (fun j => (z.2 j).val))
  let T : ℕ → Set B := Nat.rec (motive := fun _ => Set B) {b} (fun _ S => grow S)
  have hm : Monotone T := monotone_nat_of_le_succ fun n => by
    change T n ⊆ grow (T n)
    exact fun _ hx => Or.inl hx
  have hc (n : ℕ) : (T n).Countable := by
    induction n with
    | zero => exact Set.countable_singleton b
    | succ n ih =>
      letI : Countable ↥(T n) := ih.to_subtype
      change (grow (T n)).Countable
      apply ih.union
      let g (i : I) (a : A i → ↥(T n)) : B := act i (fun j => (a j).val)
      have hu : (⋃ i : I, Set.range (g i)).Countable := by
        apply Set.countable_iUnion
        intro i
        exact Set.countable_range (g i)
      apply hu.mono
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i, a, rfl⟩
  refine ⟨⋃ n, T n, Set.countable_iUnion hc, Set.mem_iUnion.mpr ⟨0, rfl⟩, ?_⟩
  intro i a ha
  have h (j : A i) : ∃ n, a j ∈ T n := Set.mem_iUnion.mp (ha j)
  choose N hN using h
  let n := Finset.univ.sup N
  have hn (j : A i) : a j ∈ T n :=
    hm (Finset.le_sup (s := Finset.univ) (f := N) (Finset.mem_univ j)) (hN j)
  apply Set.mem_iUnion.mpr
  refine ⟨n + 1, ?_⟩
  change act i a ∈ grow (T n)
  exact Or.inr ⟨⟨i, fun j => ⟨a j, hn j⟩⟩, rfl⟩

private noncomputable def chosenTrace {F : Type} [Field F] {m : ℕ}
    (p : MvPolynomial (Fin m) F) (s : ℕ) : ℕ → MvPolynomial (Fin m) F := by
  classical
  exact if h : Computes p s then Classical.choose h else fun _ => 0

private noncomputable def pack {F : Type} [Field F] {m : ℕ}
    (t : Finset (Fin m →₀ ℕ)) (a : ↥t → F) : MvPolynomial (Fin m) F := by
  classical
  exact ∑ d ∈ t, monomial d (if h : d ∈ t then a ⟨d, h⟩ else 0)

private abbrev Op :=
  ℕ ⊕ (Σ m : ℕ, Finset (Fin m →₀ ℕ) × ℕ × ℕ × (Fin m →₀ ℕ))

private def Args : Op → Type
  | .inl _ => Bool
  | .inr ⟨_, t, _, _, _⟩ => ↥t

private instance (i : Op) : Fintype (Args i) := by
  rcases i with k | ⟨m, t, s, j, d⟩
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype ↥t)

private noncomputable def runOp {F : Type} [Field F] :
    (i : Op) → (Args i → F) → F
  | .inl 0, _ => 0
  | .inl 1, _ => 1
  | .inl 2, a => a false + a true
  | .inl 3, a => a false * a true
  | .inl 4, a => -a false
  | .inl _, a => (a false)⁻¹
  | .inr ⟨_, t, s, j, d⟩, a => (chosenTrace (pack t a) s j).coeff d

private theorem mapRename {F E V W : Type} [Field F] [Field E]
    (φ : F →+* E) (u : V → W) (p : MvPolynomial V F) :
    MvPolynomial.map φ (rename u p) = rename u (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on <;> simp_all

private theorem undoRename {F V W : Type} [Field F]
    (e : V ≃ W) (p : MvPolynomial V F) :
    rename e.symm (rename e p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

private theorem mappedCoeff {F E V : Type} [Field F] [Field E]
    (φ : F →+* E) (p : MvPolynomial V F) (d : V →₀ ℕ) :
    (MvPolynomial.map φ p).coeff d = φ (p.coeff d) := by
  first
  | apply MvPolynomial.coeff_map
  | symm; apply MvPolynomial.map_coeff
  | exact?

private theorem reflectingSubfield (F : Type) [Field F] :
    ∃ K : Subfield F, Countable K ∧
      ∀ (V : Type) [Fintype V] (p : MvPolynomial V K) (s : ℕ),
        Computes (MvPolynomial.map K.subtype p) s → Computes p s := by
  classical
  obtain ⟨S, hcount, hzero, hclosed⟩ :=
    countableHull Args (0 : F) (runOp (F := F))
  let K : Subfield F := {
    carrier := S
    zero_mem' := hzero
    one_mem' := hclosed (.inl 1) (fun _ => 0) (fun _ => hzero)
    add_mem' := by
      intro x y hx hy
      exact hclosed (.inl 2) (fun b : Bool => if b then y else x)
        (by intro b; cases b <;> assumption)
    mul_mem' := by
      intro x y hx hy
      exact hclosed (.inl 3) (fun b : Bool => if b then y else x)
        (by intro b; cases b <;> assumption)
    neg_mem' := by
      intro x hx
      exact hclosed (.inl 4) (fun _ => x) (fun _ => hx)
    inv_mem' := by
      intro x hx
      exact hclosed (.inl 5) (fun _ => x) (fun _ => hx) }
  have hcoeff (m : ℕ) (p : MvPolynomial (Fin m) K) (s j : ℕ) (d : Fin m →₀ ℕ) :
      (chosenTrace (MvPolynomial.map K.subtype p) s j).coeff d ∈ K := by
    let a (b : ↥p.support) : F := (p.coeff b.val : F)
    have h := hclosed (.inr ⟨m, p.support, s, j, d⟩) a
      (fun b => (p.coeff b.val).property)
    change (chosenTrace (pack p.support a) s j).coeff d ∈ K at h
    have hpack : pack p.support a = MvPolynomial.map K.subtype p := by
      calc
        _ = ∑ b ∈ p.support, monomial b (K.subtype (p.coeff b)) := by
          unfold pack
          exact Finset.sum_congr rfl fun b hb => by simp [hb, a]
        _ = MvPolynomial.map K.subtype (∑ b ∈ p.support, monomial b (p.coeff b)) := by
          simp only [map_sum, MvPolynomial.map_monomial]
        _ = _ := congrArg (MvPolynomial.map K.subtype) p.as_sum.symm
    simpa only [hpack] using h
  have reflectFin (m : ℕ) (p : MvPolynomial (Fin m) K) (s : ℕ)
      (hp : Computes (MvPolynomial.map K.subtype p) s) : Computes p s := by
    let l := chosenTrace (MvPolynomial.map K.subtype p) s
    have heq : l = Classical.choose hp := by simp only [l, chosenTrace, dif_pos hp]
    obtain ⟨hstep, k, hk, hout⟩ := Classical.choose_spec hp
    rw [← heq] at hstep hout
    let w : ℕ → MvPolynomial (Fin m) K := fun j =>
      ∑ d ∈ (l j).support, monomial d (⟨(l j).coeff d, hcoeff m p s j d⟩ : K)
    have hw (j : ℕ) : MvPolynomial.map K.subtype (w j) = l j := by
      calc
        _ = ∑ d ∈ (l j).support, monomial d ((l j).coeff d) := by
          simp [w, MvPolynomial.map_monomial]
        _ = _ := (l j).as_sum.symm
    have inj : Function.Injective
        (fun q : MvPolynomial (Fin m) K => MvPolynomial.map K.subtype q) := by
      intro x y hxy
      apply MvPolynomial.ext
      intro d
      apply K.subtype.injective
      simpa only [mappedCoeff] using congrArg (fun z : MvPolynomial (Fin m) F => z.coeff d) hxy
    refine ⟨w, ?_, k, hk, inj ((hw k).trans hout)⟩
    intro t ht
    rcases hstep t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
    · exact Or.inl ⟨v, inj (by simpa [hw] using hv)⟩
    · have hmem : (l t).coeff 0 ∈ K := hcoeff m p s t 0
      have hck : c ∈ K := by simpa [hc] using hmem
      refine Or.inr (Or.inl ⟨⟨c, hck⟩, inj ?_⟩)
      simpa [hw] using hc
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, inj (by simpa [hw] using ha)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, inj (by simpa [hw] using hm)⟩))
  refine ⟨K, hcount.to_subtype, ?_⟩
  intro V inst p s hp
  let e := Fintype.equivFin V
  have hf : Computes (MvPolynomial.map K.subtype (rename e p)) s := by
    rw [mapRename]
    exact computes_rename e hp
  have hb := computes_rename e.symm (reflectFin _ _ s hf)
  simpa only [undoRename] using hb

private theorem extendComputes {F E V : Type} [Field F] [Field E]
    (φ : F →+* E) {p : MvPolynomial V F} {s : ℕ}
    (h : Computes p s) : Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, k, hk, ho⟩ := h
  refine ⟨fun i => MvPolynomial.map φ (l i), ?_, k, hk, congrArg (MvPolynomial.map φ) ho⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl ⟨v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨φ c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hm]⟩))

private theorem extendDegree {F V : Type} [Field F] (K : Subfield F)
    (p : MvPolynomial V K) :
    (MvPolynomial.map K.subtype p).totalDegree = p.totalDegree := by
  classical
  have hs : (MvPolynomial.map K.subtype p).support = p.support := by
    ext d
    simp only [MvPolynomial.mem_support_iff, mappedCoeff]
    change (K.subtype (p.coeff d) ≠ K.subtype 0) ↔ p.coeff d ≠ 0
    exact not_congr K.subtype.injective.eq_iff
  unfold MvPolynomial.totalDegree
  rw [hs]

private noncomputable def extendFamily {F : Type} [Field F] (K : Subfield F)
    (f : Family K) : Family F where
  vars := f.vars
  fin := f.fin
  poly n := MvPolynomial.map K.subtype (f.poly n)

private theorem extendVP {F : Type} [Field F] (K : Subfield F) (f : Family K)
    (h : f ∈ VP K) : extendFamily K f ∈ VP F := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hs⟩ := ha n
  exact ⟨hv, (extendDegree K (f.poly n)).le.trans hd, extendComputes K.subtype hs⟩

private theorem extendBits {F V : Type} [Field F] (K : Subfield F) {r : ℕ}
    (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) K) :
    MvPolynomial.map K.subtype
      (aeval (Sum.elim (X : V → MvPolynomial V K) fun i => if e i then 1 else 0) p) =
    aeval (Sum.elim (X : V → MvPolynomial V F) fun i => if e i then 1 else 0)
      (MvPolynomial.map K.subtype p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    apply congrArg (_ * ·)
    rcases i with v | j
    · simp
    · cases h : e j <;> simp [h]

private theorem extendVNP {F : Type} [Field F] (K : Subfield F) (f : Family K)
    (h : f ∈ VNP K) : extendFamily K f ∈ VNP F := by
  obtain ⟨r, g, hg, he⟩ := h
  let G : Family K := { vars := fun n => f.vars n ⊕ Fin (r n), poly := g }
  refine ⟨r, fun n => MvPolynomial.map K.subtype (g n), extendVP K G hg, fun n => ?_⟩
  change MvPolynomial.map K.subtype (f.poly n) = _
  rw [he n, map_sum]
  exact Finset.sum_congr rfl fun e _ => extendBits K e (g n)

theorem P_iff_countable_fields :
    P ↔ ∀ (F : Type) [Field F] [Countable F], VP F ⊂ VNP F := by
  constructor
  · intro h F _ _
    exact h F
  · intro h F _
    classical
    obtain ⟨K, hc, hr⟩ := reflectingSubfield F
    letI : Countable K := hc
    refine ⟨vp_subset_vnp F, ?_⟩
    intro hrev
    apply (h K).2
    intro f hf
    obtain ⟨a, ha⟩ := hrev (extendVNP K f hf)
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    exact ⟨hv, (extendDegree K (f.poly n)).symm.le.trans hd, hr _ _ _ hs⟩

end CountableReduction



end Problem
