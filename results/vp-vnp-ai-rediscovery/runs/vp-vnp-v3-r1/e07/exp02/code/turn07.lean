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

noncomputable section
open scoped Classical

abbrev TgLit (W : Type) := W × Bool
abbrev TgTriple (W : Type) := TgLit W × TgLit W × TgLit W

def tgHit {W : Type} (e : W → Bool) (c : TgTriple W) : Prop :=
  e c.1.1 = c.1.2 ∨ e c.2.1.1 = c.2.1.2 ∨ e c.2.2.1 = c.2.2.2

def tgTable (W F : Type) [Fintype W] [CommRing F] :
    MvPolynomial (W ⊕ TgTriple W) F :=
  ∑ e : W → Bool,
    (∏ i : W, if e i then X (.inl i) else 1) *
    ∏ c : TgTriple W, if tgHit e c then 1 else 1 - X (.inr c)

def tgWeight {W F V : Type} [CommRing F] (w : W → F ⊕ V) (i : W) :
    MvPolynomial V F := (w i).elim C X

def tgCoords {W F V : Type} [CommRing F] (S : Finset (TgTriple W)) (w : W → F ⊕ V) :
    W ⊕ TgTriple W → MvPolynomial V F :=
  Sum.elim (tgWeight w) (fun c => if c ∈ S then 1 else 0)

def tgFiltered {W F V : Type} [Fintype W] [CommRing F] (S : Finset (TgTriple W))
    (w : W → F ⊕ V) : MvPolynomial V F :=
  ∑ e : W → Bool, if ∀ c ∈ S, tgHit e c then
    ∏ i : W, if e i then tgWeight w i else 1 else 0

theorem tgMask_eq {A K : Type} [CommRing A] [Fintype K] [DecidableEq K]
    (S : Finset K) (ok : K → Prop) [DecidablePred ok] :
    (∏ c : K, if ok c then (1 : A) else 1 - (if c ∈ S then 1 else 0)) =
      if ∀ c ∈ S, ok c then 1 else 0 := by
  by_cases h : ∀ c ∈ S, ok c
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro c _
    by_cases hc : c ∈ S
    · simp [h c hc]
    · simp [hc]
  · rw [if_neg h]
    push Not at h
    obtain ⟨c, hc, hn⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc, hn])

theorem tgTable_projection {W F V : Type} [Fintype W] [CommRing F]
    (S : Finset (TgTriple W)) (w : W → F ⊕ V) :
    aeval (tgCoords S w) (tgTable W F) = tgFiltered S w := by
  rw [tgTable, map_sum, tgFiltered]
  apply Finset.sum_congr rfl
  intro e _
  have ht (i : W) :
      aeval (tgCoords S w)
        (if e i then (X (.inl i) : MvPolynomial (W ⊕ TgTriple W) F) else 1) =
        if e i then tgWeight w i else 1 := by
    cases he : e i <;> simp [tgCoords]
  have hc (c : TgTriple W) :
      aeval (tgCoords S w)
        (if tgHit e c then 1 else 1 - (X (.inr c) : MvPolynomial (W ⊕ TgTriple W) F)) =
        if tgHit e c then 1 else 1 - (if c ∈ S then 1 else 0) := by
    by_cases h : tgHit e c <;> simp [h, tgCoords]
  simp only [map_mul, map_prod, ht, hc]
  rw [tgMask_eq (A := MvPolynomial V F) S (tgHit e)]
  by_cases h : ∀ c ∈ S, tgHit e c
  · simp only [if_pos h, mul_one]
  · simp only [if_neg h, mul_zero]

theorem tgCoords_var_or_const {W F V : Type} [CommRing F] (S : Finset (TgTriple W))
    (w : W → F ⊕ V) (j : W ⊕ TgTriple W) :
    (∃ v : V, tgCoords S w j = X v) ∨ (∃ a : F, tgCoords S w j = C a) := by
  cases j with
  | inl i =>
    cases h : w i with
    | inl a => exact Or.inr ⟨a, by simp [tgCoords, tgWeight, h]⟩
    | inr v => exact Or.inl ⟨v, by simp [tgCoords, tgWeight, h]⟩
  | inr c =>
    by_cases h : c ∈ S
    · exact Or.inr ⟨1, by simp [tgCoords, h]⟩
    · exact Or.inr ⟨0, by simp [tgCoords, h]⟩

def tgLift {W U : Type} (f : W → U) (c : TgTriple W) : TgTriple U :=
  ((f c.1.1, c.1.2), (f c.2.1.1, c.2.1.2), (f c.2.2.1, c.2.2.2))

def tgCopyClause {W J : Type} (src : J → W) (p : J × Bool) : TgTriple (W ⊕ J) :=
  ((.inl (src p.1), !p.2), (.inr p.1, p.2), (.inr p.1, p.2))

def tgCopied {W J : Type} [Fintype J] (S : Finset (TgTriple W)) (src : J → W) :
    Finset (TgTriple (W ⊕ J)) :=
  S.image (tgLift (Sum.inl : W → W ⊕ J)) ∪ Finset.univ.image (tgCopyClause src)

theorem tgCopied_spec {W J : Type} [Fintype J] (S : Finset (TgTriple W)) (src : J → W)
    (s : W ⊕ J → Bool) :
    (∀ c ∈ tgCopied S src, tgHit s c) ↔
    (∀ c ∈ S, tgHit (fun i => s (.inl i)) c) ∧ ∀ j, s (.inr j) = s (.inl (src j)) := by
  constructor
  · intro h
    refine ⟨fun c hc => h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)), ?_⟩
    intro j
    have hh := h _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (tgCopyClause src) (Finset.mem_univ (j, s (.inl (src j))))))
    cases hb : s (.inl (src j)) <;> simpa [tgCopyClause, tgHit, hb] using hh
  · rintro ⟨h, hc⟩ c hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
      exact h d hd
    · obtain ⟨⟨j, b⟩, _, rfl⟩ := Finset.mem_image.mp hm
      cases b <;> cases hb : s (.inl (src j)) <;> simp [tgHit, tgCopyClause, hc, hb]

def tgCopyTags {W J F V : Type} [CommRing F] (w : J → F ⊕ V) : W ⊕ J → F ⊕ V :=
  Sum.elim (fun _ => .inl 1) w

theorem tgWeightedVerifier {I W J F V : Type} [Fintype I] [Fintype W] [Fintype J] [CommRing F]
    (S : Finset (TgTriple W)) (base : I → W) (run : (I → Bool) → W → Bool)
    (ok : (I → Bool) → Prop) (src : J → W) (w : J → F ⊕ V)
    (hf : ∀ a s, (∀ c ∈ S, tgHit s c) ∧ (fun i => s (base i)) = a ↔ s = run a ∧ ok a) :
    aeval (tgCoords (tgCopied S src) (tgCopyTags w)) (tgTable (W ⊕ J) F) =
      ∑ a : I → Bool, if ok a then
        ∏ j : J, if run a (src j) then tgWeight w j else 1 else 0 := by
  letI : DecidableEq (W ⊕ J) := fun x y => Classical.propDecidable (x = y)
  let read (s : W ⊕ J → Bool) : I → Bool := fun i => s (.inl (base i))
  let ext (a : I → Bool) : W ⊕ J → Bool := Sum.elim (run a) (fun j => run a (src j))
  let wt (s : W ⊕ J → Bool) : MvPolynomial V F :=
    ∏ i, if s i then tgWeight (tgCopyTags (W := W) w) i else 1
  have hs (a : I → Bool) (s : W ⊕ J → Bool) :
      (∀ c ∈ tgCopied S src, tgHit s c) ∧ read s = a ↔ s = ext a ∧ ok a := by
    rw [tgCopied_spec]
    constructor
    · rintro ⟨⟨hv, hc⟩, hb⟩
      obtain ⟨he, ha⟩ := (hf a (fun i => s (.inl i))).mp ⟨hv, hb⟩
      refine ⟨funext fun z => ?_, ha⟩
      cases z with
      | inl i => exact congrFun he i
      | inr j => exact (hc j).trans (congrFun he _)
    · rintro ⟨rfl, ha⟩
      obtain ⟨hv, hb⟩ := (hf a (run a)).mpr ⟨rfl, ha⟩
      exact ⟨⟨hv, fun _ => rfl⟩, hb⟩
  rw [tgTable_projection, tgFiltered]
  change (∑ s, if ∀ c ∈ tgCopied S src, tgHit s c then wt s else 0) = _
  calc
    _ = ∑ s : W ⊕ J → Bool, ∑ a : I → Bool,
        if (∀ c ∈ tgCopied S src, tgHit s c) ∧ read s = a then wt s else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : ∀ c ∈ tgCopied S src, tgHit s c <;>
        simp only [h, true_and, false_and, if_true, if_false] <;> simp
    _ = ∑ a : I → Bool, ∑ s : W ⊕ J → Bool,
        if (∀ c ∈ tgCopied S src, tgHit s c) ∧ read s = a then wt s else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : ok a
      · have row (s : W ⊕ J → Bool) :
            ((∀ c ∈ tgCopied S src, tgHit s c) ∧ read s = a) ↔ s = ext a :=
          ⟨fun h => ((hs a s).mp h).1, fun h => (hs a s).mpr ⟨h, ha⟩⟩
        simp only [row, if_pos ha]
        simp [wt, ext, Fintype.prod_sum_type, tgCopyTags, tgWeight]
      · have row (s : W ⊕ J → Bool) :
            ¬ ((∀ c ∈ tgCopied S src, tgHit s c) ∧ read s = a) :=
          fun h => ha ((hs a s).mp h).2
        simp only [row, if_false, if_neg ha, Finset.sum_const_zero]

theorem tgComputes_projection {W F V : Type} [CommRing F] (m : W → MvPolynomial V F)
    (hm : ∀ j, (∃ v, m j = X v) ∨ (∃ c, m j = C c))
    {p : MvPolynomial W F} {s : ℕ} (hp : Computes p s) : Computes (aeval m p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => aeval m (l i), ?_, k, hk, congrArg (aeval m) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hu⟩
  · rcases hm v with ⟨j, hj⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨j, by simp [hv, hj]⟩
    · exact Or.inr (Or.inl ⟨c, by simp [hv, hc]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hu]⟩))

theorem tgVerifier_computes {I W J F V : Type} [Fintype I] [Fintype W] [Fintype J] [CommRing F]
    (S : Finset (TgTriple W)) (base : I → W) (run : (I → Bool) → W → Bool)
    (ok : (I → Bool) → Prop) (src : J → W) (w : J → F ⊕ V)
    (hf : ∀ a s, (∀ c ∈ S, tgHit s c) ∧ (fun i => s (base i)) = a ↔ s = run a ∧ ok a)
    {k : ℕ} (hc : Computes (tgTable (W ⊕ J) F) k) :
    Computes (∑ a : I → Bool, if ok a then
      ∏ j : J, if run a (src j) then tgWeight w j else 1 else 0) k := by
  rw [← tgWeightedVerifier S base run ok src w hf]
  exact tgComputes_projection _ (tgCoords_var_or_const _ _) hc

theorem tgParseMulStep {R : Type} [Semiring R] (p q : Polynomial R) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 2), p.coeff i * q.coeff (k + 1 - i)) =
      (p * q).coeff (k + 1) := by
  rw [Polynomial.coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j) (k + 1)).symm

-- A stack entry is (gate index, positive homogeneous degree).
def tgMass : List (ℕ × ℕ) → ℕ
  | [] => 0
  | c :: cs => c.2 + tgMass cs

def tgFuel : List (ℕ × ℕ) → ℕ
  | [] => 0
  | c :: cs => (c.1 + 1) * c.2 + tgFuel cs

theorem tgFuel_append (cs rest : List (ℕ × ℕ)) :
    tgFuel (cs ++ rest) = tgFuel cs + tgFuel rest := by
  induction cs with
  | nil => simp [tgFuel]
  | cons c cs ih => simp [tgFuel, ih, Nat.add_assoc]

theorem tgMass_append (cs rest : List (ℕ × ℕ)) :
    tgMass (cs ++ rest) = tgMass cs + tgMass rest := by
  induction cs with
  | nil => simp [tgMass]
  | cons c cs ih => simp [tgMass, ih, Nat.add_assoc]

theorem tgStack_length (cs : List (ℕ × ℕ)) (hp : ∀ c ∈ cs, 0 < c.2) :
    cs.length ≤ tgMass cs := by
  induction cs with
  | nil => simp [tgMass]
  | cons c cs ih =>
    have hc := hp c (by simp)
    have ht := ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons, tgMass]
    omega

theorem tgPredecessor_fuel (g : ℕ) (cs : List (ℕ × ℕ)) (hg : ∀ c ∈ cs, c.1 < g) :
    tgFuel cs ≤ g * tgMass cs := by
  induction cs with
  | nil => simp [tgMass, tgFuel]
  | cons c cs ih =>
    have h1 : c.1 + 1 ≤ g := hg c (by simp)
    have h2 := ih (fun v hv => hg v (List.mem_cons_of_mem _ hv))
    simpa only [tgFuel, tgMass, Nat.mul_add] using
      Nat.add_le_add (Nat.mul_le_mul_right c.2 h1) h2

theorem tgConsume (g d : ℕ) (cs rest : List (ℕ × ℕ)) (hd : 0 < d)
    (hg : ∀ c ∈ cs, c.1 < g) (hm : tgMass cs ≤ d) :
    tgFuel (cs ++ rest) < tgFuel ((g,d) :: rest) ∧
    tgMass (cs ++ rest) ≤ tgMass ((g,d) :: rest) := by
  have hf := (tgPredecessor_fuel g cs hg).trans (Nat.mul_le_mul_left g hm)
  rw [tgFuel_append, tgMass_append]
  simp only [tgFuel, tgMass, Nat.add_mul, Nat.one_mul]
  omega

inductive TgTrace : List (ℕ × ℕ) → ℕ → Prop where
  | stop (q) : TgTrace q 0
  | step (g d : ℕ) (cs rest : List (ℕ × ℕ)) (t : ℕ)
      (hd : 0 < d) (hg : ∀ c ∈ cs, c.1 < g) (hm : tgMass cs ≤ d)
      (next : TgTrace (cs ++ rest) t) : TgTrace ((g,d) :: rest) (t + 1)

theorem tgTrace_bound {q : List (ℕ × ℕ)} {t : ℕ} (h : TgTrace q t) :
    t ≤ tgFuel q := by
  induction h with
  | stop => exact Nat.zero_le _
  | step g d cs rest t hd hg hm _ ih =>
    have hh := (tgConsume g d cs rest hd hg hm).1
    omega

theorem tgRoot_token_budget {g k t : ℕ} (h : TgTrace [(g,k)] t) :
    t ≤ (g + 1) * k := by
  simpa [tgFuel] using tgTrace_bound h

end



end Problem
