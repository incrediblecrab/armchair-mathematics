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

structure TClause (W : Type) where
  fst : W × Bool
  snd : W × Bool
  thd : W × Bool

def TClause.bin {W : Type} (x y : W × Bool) : TClause W := ⟨x, y, y⟩
def TClause.unit {W : Type} (x : W × Bool) : TClause W := ⟨x, x, x⟩

def TClause.liftWire {W U : Type} (h : W → U) (c : TClause W) : TClause U :=
  ⟨(h c.fst.1, c.fst.2), (h c.snd.1, c.snd.2), (h c.thd.1, c.thd.2)⟩

def TClause.Holds {W : Type} (s : W → Bool) (c : TClause W) : Prop :=
  s c.fst.1 = c.fst.2 ∨ s c.snd.1 = c.snd.2 ∨ s c.thd.1 = c.thd.2

def tSat {W : Type} (s : W → Bool) (cs : List (TClause W)) : Prop :=
  ∀ c ∈ cs, TClause.Holds s c

theorem tSat_append {W : Type} (s : W → Bool) (cs ds : List (TClause W)) :
    tSat s (cs ++ ds) ↔ tSat s cs ∧ tSat s ds := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨hc, hd⟩ c hm
    exact (List.mem_append.mp hm).elim (hc c) (hd c)

theorem tSat_map {W U : Type} (s : U → Bool) (h : W → U) (cs : List (TClause W)) :
    tSat s (cs.map (TClause.liftWire h)) ↔ tSat (fun i => s (h i)) cs := by
  constructor
  · intro hh c hc
    exact hh _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · intro hh c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hh d hd

inductive TGate (W : Type) where
  | both (i j : W)
  | inv (i : W)
  | copy (i : W)
  | fixed (b : Bool)

def tGateEval {W : Type} (g : TGate W) (s : W → Bool) : Bool :=
  match g with
  | .both i j => s i && s j
  | .inv i => !s i
  | .copy i => s i
  | .fixed b => b

def tGateClauses {W : Type} : TGate W → List (TClause (Option W))
  | .both i j =>
      [TClause.bin (none, false) (some i, true),
       TClause.bin (none, false) (some j, true),
       ⟨(some i, false), (some j, false), (none, true)⟩]
  | .inv i =>
      [TClause.bin (none, true) (some i, true),
       TClause.bin (none, false) (some i, false)]
  | .copy i =>
      [TClause.bin (none, false) (some i, true),
       TClause.bin (none, true) (some i, false)]
  | .fixed b => [TClause.unit (none, b)]

theorem tGateClauses_spec {W : Type} (g : TGate W) (s : Option W → Bool) :
    tSat s (tGateClauses g) ↔ s none = tGateEval g (fun i => s (some i)) := by
  cases g with
  | both i j =>
    cases hi : s (some i) <;> cases hj : s (some j) <;> cases ho : s none <;>
      simp [tSat, tGateClauses, TClause.Holds, TClause.bin, tGateEval, *]
  | inv i =>
    cases hi : s (some i) <;> cases ho : s none <;>
      simp [tSat, tGateClauses, TClause.Holds, TClause.bin, tGateEval, *]
  | copy i =>
    cases hi : s (some i) <;> cases ho : s none <;>
      simp [tSat, tGateClauses, TClause.Holds, TClause.bin, tGateEval, *]
  | fixed b =>
    simp [tSat, tGateClauses, TClause.Holds, TClause.unit, tGateEval]

inductive TNet (I : Type) : Type → Type 1 where
  | start : TNet I I
  | push {W : Type} (p : TNet I W) (g : TGate W) : TNet I (Option W)

def tExt {W : Type} (b : Bool) (s : W → Bool) : Option W → Bool
  | none => b
  | some i => s i

def tRun {I W : Type} (p : TNet I W) (a : I → Bool) : W → Bool :=
  match p with
  | .start => a
  | .push q g => tExt (tGateEval g (tRun q a)) (tRun q a)

def tBase {I W : Type} (p : TNet I W) : I → W :=
  match p with
  | .start => id
  | .push q _ => fun i => some (tBase q i)

def tFormula {I W : Type} (p : TNet I W) : List (TClause W) :=
  match p with
  | .start => []
  | .push q g => (tFormula q).map (TClause.liftWire some) ++ tGateClauses g

def tSteps {I W : Type} (p : TNet I W) : ℕ :=
  match p with
  | .start => 0
  | .push q _ => tSteps q + 1

theorem tFormula_length {I W : Type} (p : TNet I W) :
    (tFormula p).length ≤ 3 * tSteps p := by
  induction p with
  | start => simp [tFormula, tSteps]
  | push q g ih =>
    have hg : (tGateClauses g).length ≤ 3 := by cases g <;> simp [tGateClauses]
    simp only [tFormula, tSteps, List.length_append, List.length_map]
    omega

theorem tNet_fiber {I W : Type} (p : TNet I W) (a : I → Bool) (s : W → Bool) :
    (tSat s (tFormula p) ∧ ∀ i, s (tBase p i) = a i) ↔ s = tRun p a := by
  revert s
  induction p with
  | start =>
    intro s
    constructor
    · exact fun h => funext h.2
    · rintro rfl
      exact ⟨by simp [tSat, tFormula], fun _ => rfl⟩
  | push q g ih =>
    intro s
    simp only [tFormula, tSat_append, tSat_map, tGateClauses_spec]
    constructor
    · rintro ⟨⟨hs, hg⟩, hb⟩
      have hh := (ih (fun w => s (some w))).mp ⟨hs, hb⟩
      funext w
      cases w with
      | none => exact hg.trans (congrArg (tGateEval g) hh)
      | some w => exact congrFun hh w
    · rintro rfl
      have hh := (ih (tRun q a)).mpr rfl
      exact ⟨⟨hh.1, rfl⟩, hh.2⟩

def tAccept {I W : Type} (p : TNet I W) (o : W) : List (TClause W) :=
  tFormula p ++ [TClause.unit (o, true)]

theorem tAccept_fiber {I W : Type} (p : TNet I W) (o : W) (a : I → Bool)
    (s : W → Bool) :
    (tSat s (tAccept p o) ∧ ∀ i, s (tBase p i) = a i) ↔
      s = tRun p a ∧ tRun p a o = true := by
  have ha : tSat s (tAccept p o) ↔ tSat s (tFormula p) ∧ s o = true := by
    rw [tAccept, tSat_append]
    simp [tSat, TClause.Holds, TClause.unit]
  rw [ha]
  constructor
  · rintro ⟨⟨hs, ho⟩, hb⟩
    have hh := (tNet_fiber p a s).mp ⟨hs, hb⟩
    exact ⟨hh, hh ▸ ho⟩
  · rintro ⟨rfl, ho⟩
    have hh := (tNet_fiber p a (tRun p a)).mpr rfl
    exact ⟨⟨hh.1, ho⟩, hh.2⟩

noncomputable def tFiberSum {I W R : Type} [Fintype W] [AddCommMonoid R]
    (p : TNet I W) (o : W) (a : I → Bool) (weight : (W → Bool) → R) : R := by
  classical
  exact ∑ s : W → Bool,
    if tSat s (tAccept p o) ∧ (∀ i, s (tBase p i) = a i) then weight s else 0

theorem tFiberSum_eq {I W R : Type} [Fintype W] [AddCommMonoid R]
    (p : TNet I W) (o : W) (a : I → Bool) (weight : (W → Bool) → R) :
    tFiberSum p o a weight = if tRun p a o then weight (tRun p a) else 0 := by
  classical
  cases h : tRun p a o <;> simp [tFiberSum, tAccept_fiber, h]



end Problem
