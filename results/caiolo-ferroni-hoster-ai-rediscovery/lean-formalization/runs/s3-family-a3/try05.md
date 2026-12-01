```lean
import Mathlib

noncomputable section

open scoped Classical

namespace StageThree

namespace Presentation

variable {E : Type*}

def Forced (G : Finset E → Prop) (s : Set E) (x : E) : Prop :=
  ∀ H, G H → s ⊆ (H : Set E) → x ∈ H

structure Flat (G : Finset E → Prop) where
  val : Finset E
  closed : ∀ x, Forced G (val : Set E) x → x ∈ val

theorem flat_ext {G : Finset E → Prop} {A B : Flat G} (h : A.val = B.val) :
    A = B := by
  cases A
  cases B
  cases h
  rfl

instance [Finite E] (G : Finset E → Prop) : Finite (Flat G) :=
  Finite.of_injective (fun A : Flat G => A.val) (fun _ _ h => flat_ext h)

def ofGen {G : Finset E → Prop} {s : Finset E} (hs : G s) : Flat G :=
  ⟨s, fun _ hx => hx s hs (fun _ hy => hy)⟩

private def hull [Fintype E] (G : Finset E → Prop) (s : Set E) : Finset E := by
  classical
  exact Finset.univ.filter (Forced G s)

private theorem mem_hull [Fintype E] {G : Finset E → Prop} {s : Set E} {x : E} :
    x ∈ hull G s ↔ Forced G s x := by
  classical
  simp [hull]

private def close [Fintype E] (G : Finset E → Prop) (s : Set E) : Flat G :=
  ⟨hull G s, fun _ hx => mem_hull.mpr (fun H hg hs =>
    hx H hg (fun _ hy => (mem_hull.mp hy) H hg hs))⟩

section

local instance (G : Finset E → Prop) : PartialOrder (Flat G) :=
  PartialOrder.lift (fun A : Flat G => A.val) (fun _ _ h => flat_ext h)

private def insertion [Fintype E] (G : Finset E → Prop) :
    GaloisInsertion (close G) (fun A : Flat G => (A.val : Set E)) where
  choice s _ := close G s
  gc := by
    intro s A
    change hull G s ⊆ A.val ↔ s ⊆ (A.val : Set E)
    constructor
    · intro h x hx
      exact h (mem_hull.mpr (fun _ _ hs => hs hx))
    · intro h x hx
      apply A.closed x
      intro H hg hH
      exact (mem_hull.mp hx) H hg (h.trans hH)
  le_l_u A := by
    intro x hx
    exact mem_hull.mpr (fun _ _ hs => hs hx)
  choice_eq _ _ := rfl

instance flatLattice [Fintype E] (G : Finset E → Prop) : CompleteLattice (Flat G) :=
  (insertion G).liftCompleteLattice

end

theorem subset_top [Fintype E] (G : Finset E → Prop) (s : Finset E) :
    s ⊆ (⊤ : Flat G).val := by
  have h : (close G (s : Set E)).val ⊆ (⊤ : Flat G).val :=
    show close G (s : Set E) ≤ ⊤ from le_top
  intro x hx
  exact h (mem_hull.mpr (fun _ _ hs => hs hx))

theorem exists_bound [Fintype E] {G : Finset E → Prop} (A : Flat G) (hp : A ≠ ⊤) :
    ∃ H, G H ∧ A.val ⊆ H := by
  classical
  by_contra hn
  apply hp
  apply top_unique
  change (⊤ : Flat G).val ⊆ A.val
  intro x _
  apply A.closed x
  intro H hH hs
  exact (hn ⟨H, hH, hs⟩).elim

def atomEquiv [Fintype E] {G : Finset E → Prop}
    (h0 : G ∅) (h1 : ∀ x : E, G {x}) :
    E ≃ {A : Flat G // IsAtom A} := by
  classical
  let P (x : E) : Flat G := ofGen (h1 x)
  have hbot : (⊥ : Flat G).val = ∅ :=
    le_antisymm (show (⊥ : Flat G) ≤ ofGen h0 from bot_le) (Finset.empty_subset _)
  have atom (x : E) : IsAtom (P x) := by
    constructor
    · intro he
      have hx : x ∈ (P x).val := Finset.mem_singleton_self x
      rw [he, hbot] at hx
      simp at hx
    · intro B hb
      apply flat_ext
      rw [hbot]
      refine le_antisymm ?_ (Finset.empty_subset _)
      intro y hy
      exfalso
      have hxy : y = x := Finset.mem_singleton.mp
        (show y ∈ (P x).val from hb.le hy)
      apply hb.not_ge
      change ({x} : Finset E) ⊆ B.val
      exact Finset.singleton_subset_iff.mpr (hxy ▸ hy)
  refine Equiv.ofBijective (fun x => ⟨P x, atom x⟩) ⟨?_, ?_⟩
  · intro x y he
    have h : ({x} : Finset E) = {y} :=
      congrArg (fun A : {A : Flat G // IsAtom A} => A.val.val) he
    have hx : x ∈ ({x} : Finset E) := Finset.mem_singleton_self x
    rw [h] at hx
    exact Finset.mem_singleton.mp hx
  · rintro ⟨A, hA⟩
    have hn : A.val.Nonempty := by
      by_contra h
      apply hA.1
      apply flat_ext
      rw [hbot]
      refine le_antisymm ?_ (Finset.empty_subset _)
      intro x hx
      exact (h ⟨x, hx⟩).elim
    obtain ⟨x, hx⟩ := hn
    have hle : P x ≤ A := Finset.singleton_subset_iff.mpr hx
    refine ⟨x, Subtype.ext ?_⟩
    change P x = A
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    apply (atom x).1
    first | exact hA.2 hlt | exact hA.2 _ hlt

abbrev AtomsBelow [Fintype E] {G : Finset E → Prop} (H : Flat G) :=
  {B : {A : Flat G // IsAtom A} // B.val ≤ H}

theorem card_atomsBelow [Fintype E] {G : Finset E → Prop}
    (h0 : G ∅) (h1 : ∀ x : E, G {x}) (H : Flat G) :
    Nat.card (AtomsBelow H) = H.val.card := by
  classical
  let f : ↥H.val ≃ AtomsBelow H := by
    apply (atomEquiv h0 h1).subtypeEquiv
    intro x
    change x ∈ H.val ↔ ({x} : Finset E) ⊆ H.val
    exact Finset.singleton_subset_iff.symm
  rw [Nat.card_congr f.symm, Nat.card_eq_fintype_card, Fintype.card_coe]

end Presentation

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian q n k + q ^ (k + 1) * gaussian q n (k + 1)

/-- The pivot is the last nonzero coordinate, normalized to one. -/
abbrev Ray (F : Type*) := (i : Fin 4) × (Fin i.val → F)

/-- Normalize the first component if nonzero, and otherwise the second. -/
abbrev Point (F : Type*) := (Ray F × (Fin 4 → F)) ⊕ Ray F

abbrev Ground (F K : Type*) := Point F ⊕ K

abbrev Frame (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  (Fin 4 → F) ≃ₗ[F] K

structure Code (K : Type*) where
  a : K
  u : K
  v : K
  w : K

def Thin {F K : Type*} (S : Finset (Ground F K)) : Prop :=
  ∀ p r : Point F, Sum.inl p ∈ S → Sum.inl r ∈ S → p = r

private theorem thin_mono {F K : Type*} {S T : Finset (Ground F K)}
    (h : S ⊆ T) (ht : Thin T) : Thin S :=
  fun p r hp hr => ht p r (h hp) (h hr)

def traceAux {F K : Type*} [Fintype K] (S : Finset (Ground F K)) : Finset K := by
  classical
  exact Finset.univ.filter (fun a => Sum.inr a ∈ S)

@[simp] private theorem mem_trace {F K : Type*} [Fintype K]
    {S : Finset (Ground F K)} {a : K} :
    a ∈ traceAux S ↔ Sum.inr a ∈ S := by
  classical
  simp [traceAux]

private theorem trace_mono {F K : Type*} [Fintype K] {S T : Finset (Ground F K)}
    (h : S ⊆ T) : traceAux S ⊆ traceAux T :=
  fun _ ha => mem_trace.mpr (h (mem_trace.mp ha))

private def rightEmb (F K : Type*) : K ↪ Ground F K :=
  ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

def pureAux (F : Type*) {K : Type*} (T : Finset K) : Finset (Ground F K) :=
  T.map (rightEmb F K)

@[simp] private theorem mem_pure_right {F K : Type*} {a : K} {T : Finset K} :
    Sum.inr a ∈ pureAux F T ↔ a ∈ T := by
  change rightEmb F K a ∈ T.map (rightEmb F K) ↔ _
  simp

@[simp] private theorem not_mem_pure_left {F K : Type*} (p : Point F) (T : Finset K) :
    Sum.inl p ∉ pureAux F T := by
  classical
  simp [pureAux, Finset.mem_map, rightEmb]

@[simp] private theorem card_pure {K : Type*} (F : Type*) (T : Finset K) :
    (pureAux F T).card = T.card := by simp [pureAux]

def mixed {F K : Type*} (p : Point F) (T : Finset K) : Finset (Ground F K) := by
  classical
  exact insert (Sum.inl p) (pureAux F T)

@[simp] private theorem trace_pure {F K : Type*} [Fintype K] (T : Finset K) :
    traceAux (pureAux F T) = T := by ext a; simp

@[simp] private theorem trace_mixed {F K : Type*} [Fintype K] (p : Point F)
    (T : Finset K) : traceAux (mixed p T) = T := by
  classical
  ext a
  simp [mixed]

private theorem pure_trace_subset {F K : Type*} [Fintype K] (S : Finset (Ground F K)) :
    pureAux F (traceAux S) ⊆ S := by
  intro x hx
  cases x with
  | inl p => exact ((not_mem_pure_left p _) hx).elim
  | inr a => exact mem_trace.mp (mem_pure_right.mp hx)

private theorem thin_pure {K : Type*} (F : Type*) (T : Finset K) : Thin (pureAux F T) := by
  intro p r hp
  exact ((not_mem_pure_left p T) hp).elim

private theorem thin_mixed {F K : Type*} (p : Point F) (T : Finset K) :
    Thin (mixed p T) := by
  classical
  intro x y hx hy
  have hx' : x = p := by simpa [mixed] using hx
  have hy' : y = p := by simpa [mixed] using hy
  exact hx'.trans hy'.symm

universe u v

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K]

private def coord (z : Ray F) (i : Fin 4) : F :=
  if h : i.val < z.1.val then z.2 ⟨i.val, h⟩ else if i = z.1 then 1 else 0

def vector (e : Frame F K) : Point F → K × K
  | .inl (p, y) => (e (coord p), e y)
  | .inr p => (0, e (coord p))

private def collect (F K : Type*) [Fintype F] [Fintype K]
    (P : Point F → Prop) (T : K → Prop) : Finset (Ground F K) := by
  classical
  exact Finset.univ.filter (Sum.elim P T)

def oldSet (e : Frame F K) (U : Submodule F (K × K)) (T : Finset K) :
    Finset (Ground F K) :=
  collect F K (fun z => vector e z ∈ U) (fun a => a ∈ T)

private def prefixPoly (q : ℕ) (c : Code K) : Polynomial K :=
  Polynomial.monomial 1 c.u + Polynomial.monomial q c.v +
    Polynomial.monomial (q ^ 2) c.w

def graphValue (q : ℕ) (c : Code K) (x : K) : K :=
  (prefixPoly q c).eval x + c.a * x ^ (q ^ 3)

theorem graphValue_eq (q : ℕ) (c : Code K) (x : K) :
    graphValue q c x =
      c.u * x + c.v * x ^ q + c.w * x ^ (q ^ 2) + c.a * x ^ (q ^ 3) := by
  simp [graphValue, prefixPoly, Polynomial.eval_monomial]

private def graphEmb (e : Frame F K) (c : Code K) : Ray F ↪ Ground F K where
  toFun p := Sum.inl (Sum.inl (p, e.symm (graphValue (Fintype.card F) c (e (coord p)))))
  inj' _ _ h := congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj h))

def blockSet (e : Frame F K) (c : Code K) : Finset (Ground F K) := by
  classical
  exact insert (Sum.inr c.a) (Finset.univ.map (graphEmb e c))

@[simp] private theorem mem_block_aux (e : Frame F K) (c : Code K) (a : K) :
    Sum.inr a ∈ blockSet e c ↔ a = c.a := by
  classical
  simp [blockSet, graphEmb, Finset.mem_map]

private theorem mem_block_chart (e : Frame F K) (c : Code K) (p : Ray F) (y : Fin 4 → F) :
    Sum.inl (Sum.inl (p, y)) ∈ blockSet e c ↔
      y = e.symm (graphValue (Fintype.card F) c (e (coord p))) := by
  classical
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · cases h
    obtain ⟨r, _, he⟩ := Finset.mem_map.mp h
    have he' : (r, e.symm (graphValue (Fintype.card F) c (e (coord r)))) = (p, y) :=
      Sum.inl.inj (Sum.inl.inj he)
    have hr : r = p := congrArg Prod.fst he'
    subst r
    exact (congrArg Prod.snd he').symm
  · rintro rfl
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩)

private theorem card_block (e : Frame F K) (c : Code K) :
    (blockSet e c).card = Fintype.card (Ray F) + 1 := by
  classical
  have h : Sum.inr c.a ∉ Finset.univ.map (graphEmb e c) := by
    simp [Finset.mem_map, graphEmb]
  simp [blockSet, h]

/-- Proper-flat presentation by ground sets. `small` handles geometric dimensions
zero and one. For larger geometric dimension, an old rank-four flat survives
exactly when no block absorbs it. -/
inductive Generator (e : Frame F K) : Finset (Ground F K) → Prop
  | small (S : Finset (Ground F K)) (thin : Thin S) (size : S.card ≤ 4) : Generator e S
  | old (U : Submodule F (K × K)) (T : Finset K) (dim : 2 ≤ Module.finrank F U)
      (keep : Module.finrank F U + T.card ≤ 3 ∨
        (Module.finrank F U + T.card = 4 ∧
          ∀ c : Code K, ¬ oldSet e U T ⊆ blockSet e c)) :
      Generator e (oldSet e U T)
  | merged (c : Code K) : Generator e (blockSet e c)

abbrev Flats (e : Frame F K) := Presentation.Flat (Generator e)

private theorem emptyGen (e : Frame F K) : Generator e ∅ :=
  Generator.small _ (by intro p r hp; simp at hp) (by simp)

private theorem singleGen (e : Frame F K) (x : Ground F K) : Generator e {x} :=
  Generator.small _ (by
    intro p r hp hr
    exact Sum.inl.inj ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hr).symm))
    (by simp)

private theorem cardRay (F : Type*) [Fintype F] :
    Fintype.card (Ray F) = gaussian (Fintype.card F) 4 1 := by
  classical
  simp [Ray, Fintype.card_sigma, Fin.sum_univ_succ, Fin.val_succ, gaussian] <;> ring

private theorem cardPoint (F : Type*) [Fintype F] :
    Fintype.card (Point F) = gaussian (Fintype.card F) 8 1 := by
  classical
  calc
    Fintype.card (Point F) =
        Fintype.card (Ray F) * Fintype.card F ^ 4 + Fintype.card (Ray F) := by
      simp only [Point, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    _ = _ := by
      simp only [cardRay]
      simp [gaussian] <;> ring

private theorem cardK (e : Frame F K) : Fintype.card K = Fintype.card F ^ 4 := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using (Fintype.card_congr e.toEquiv).symm

private theorem card_gt_one (F : Type*) [Field F] [Fintype F] : 1 < Fintype.card F :=
  Fintype.one_lt_card

theorem flag_one (e : Frame F K) :
    Nat.card {A : Flats e // IsAtom A} = gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  rw [Nat.card_congr (Presentation.atomEquiv (emptyGen e) (singleGen e)).symm,
    Nat.card_eq_fintype_card]
  change Fintype.card (Point F ⊕ K) = _
  rw [Fintype.card_sum, cardPoint, cardK e]

private theorem largeGen (e : Frame F K) {S : Finset (Ground F K)} (hg : Generator e S)
    (h : 3 ≤ (traceAux S).card) : Thin S ∧ S.card ≤ 4 := by
  classical
  cases hg with
  | small _ ht hc => exact ⟨ht, hc⟩
  | old U T hd hk =>
    have he : traceAux (oldSet e U T) = T := by
      ext a
      simp [oldSet, collect, traceAux]
    rw [he] at h
    rcases hk with hk | ⟨hk, _⟩ <;> omega
  | merged c =>
    have he : traceAux (blockSet e c) = {c.a} := by ext a; simp
    simp [he] at h

private theorem largeFlat (e : Frame F K) (A : Flats e) (hp : A ≠ ⊤)
    (h : 3 ≤ (traceAux A.val).card) : Thin A.val ∧ A.val.card ≤ 4 := by
  obtain ⟨T, hg, hs⟩ := Presentation.exists_bound A hp
  obtain ⟨ht, hc⟩ := largeGen e hg (h.trans (Finset.card_le_card (trace_mono hs)))
  exact ⟨thin_mono hs ht, (Finset.card_le_card hs).trans hc⟩

private theorem four_lt_cardK (e : Frame F K) : 4 < Fintype.card K := by
  rw [cardK e]
  have h := card_gt_one F
  calc
    4 < 2 ^ 4 := by decide
    _ ≤ Fintype.card F ^ 4 := by gcongr <;> omega

private theorem not_all_aux (e : Frame F K) (S : Finset (Ground F K)) (hs : S.card ≤ 4) :
    ¬ pureAux F (Finset.univ : Finset K) ⊆ S := by
  intro h
  have hk : Fintype.card K ≤ S.card := by simpa using Finset.card_le_card h
  have := four_lt_cardK e
  omega

private theorem small_ne_top (e : Frame F K) (A : Flats e) (h : A.val.card ≤ 4) :
    A ≠ ⊤ := by
  rintro rfl
  exact not_all_aux e _ h (Presentation.subset_top _ _)

theorem coatom_large (e : Frame F K) (A : Flats e) (h3 : 3 ≤ (traceAux A.val).card) :
    IsCoatom A ↔ Thin A.val ∧ A.val.card = 4 := by
  classical
  constructor
  · intro hA
    obtain ⟨ht, hc⟩ := largeFlat e A hA.1 h3
    refine ⟨ht, ?_⟩
    by_contra hn
    have hex : ∃ a : K, Sum.inr a ∉ A.val := by
      by_contra! hall
      apply not_all_aux e A.val hc
      intro x hx
      cases x with
      | inl p => exact ((not_mem_pure_left p _) hx).elim
      | inr a => exact hall a
    obtain ⟨a, ha⟩ := hex
    have ht' : Thin (insert (Sum.inr a) A.val) := by
      intro p r hp hr
      exact ht p r (by simpa using hp) (by simpa using hr)
    have hc' : (insert (Sum.inr a) A.val).card ≤ 4 := by simp [ha] <;> omega
    let B : Flats e := Presentation.ofGen (Generator.small (e := e) _ ht' hc')
    have hle : A ≤ B := Finset.subset_insert _ _
    have hlt : A < B := lt_of_le_of_ne hle (by
      intro he
      have hx : Sum.inr a ∈ B.val := Finset.mem_insert_self _ _
      rw [← he] at hx
      exact ha hx)
    apply small_ne_top e B hc'
    first | exact hA.2 hlt | exact hA.2 _ hlt
  · rintro ⟨_, hc⟩
    refine ⟨small_ne_top e A hc.le, ?_⟩
    intro B hlt
    by_contra hb
    have hs : A.val ⊆ B.val := hlt.le
    have hB := (largeFlat e B hb (h3.trans (Finset.card_le_card (trace_mono hs)))).2
    exact hlt.ne (Presentation.flat_ext (Finset.eq_of_subset_of_card_le hs (by omega)))

abbrev Bucket (e : Frame F K) (j : ℕ) :=
  {A : Flats e // IsCoatom A ∧ (traceAux A.val).card = j}

abbrev SubsetsOf (K : Type*) (j : ℕ) := {T : Finset K // T.card = j}

private def asHyper (e : Frame F K) (j : ℕ) (hj : 3 ≤ j) (S : Finset (Ground F K))
    (ht : Thin S) (hc : S.card = 4) (ha : (traceAux S).card = j) : Bucket e j :=
  let A : Flats e := Presentation.ofGen (Generator.small (e := e) S ht hc.le)
  ⟨A, (coatom_large e A (hj.trans ha.ge)).mpr ⟨ht, hc⟩, ha⟩

private def pureHyper (e : Frame F K) (T : SubsetsOf K 4) : Bucket e 4 :=
  asHyper e 4 (by decide) (pureAux F T.val) (thin_pure F _)
    (by simpa using T.property) (by simpa using T.property)

private def mixedHyper (e : Frame F K) (z : Point F × SubsetsOf K 3) : Bucket e 3 :=
  asHyper e 3 (by decide) (mixed z.1 z.2.val) (thin_mixed _ _)
    (by simp [mixed, z.2.property]) (by simpa using z.2.property)

private def pureEquiv (e : Frame F K) : SubsetsOf K 4 ≃ Bucket e 4 := by
  classical
  apply Equiv.ofBijective (pureHyper e)
  constructor
  · intro T U he
    have hh := congrArg (fun A : Bucket e 4 => traceAux A.val.val) he
    change traceAux (pureAux F T.val) = traceAux (pureAux F U.val) at hh
    exact Subtype.ext (by simpa using hh)
  · rintro ⟨A, hA, ht⟩
    have hc := ((coatom_large e A (by omega)).mp hA).2
    refine ⟨⟨traceAux A.val, ht⟩, Subtype.ext (Presentation.flat_ext ?_)⟩
    change pureAux F (traceAux A.val) = A.val
    exact Finset.eq_of_subset_of_card_le (pure_trace_subset _) (by simp [hc, ht])

private def mixedEquiv (e : Frame F K) : (Point F × SubsetsOf K 3) ≃ Bucket e 3 := by
  classical
  apply Equiv.ofBijective (mixedHyper e)
  constructor
  · rintro ⟨p, T⟩ ⟨r, U⟩ he
    have hh : mixed p T.val = mixed r U.val := congrArg (fun A : Bucket e 3 => A.val.val) he
    apply Prod.ext
    · have hp : Sum.inl p ∈ mixed p T.val := Finset.mem_insert_self _ _
      rw [hh] at hp
      simpa [mixed] using hp
    · apply Subtype.ext
      simpa only [trace_mixed] using congrArg (fun S : Finset (Ground F K) => traceAux S) hh
  · rintro ⟨A, hA, ht⟩
    have hc := ((coatom_large e A ht.ge).mp hA).2
    have hex : ∃ p : Point F, Sum.inl p ∈ A.val := by
      by_contra! hn
      have hs : A.val ⊆ pureAux F (traceAux A.val) := by
        intro x hx
        cases x with
        | inl p => exact (hn p hx).elim
        | inr a => exact mem_pure_right.mpr (mem_trace.mpr hx)
      have hh := Finset.card_le_card hs
      rw [hc, card_pure, ht] at hh
      omega
    obtain ⟨p, hp⟩ := hex
    refine ⟨(p, ⟨traceAux A.val, ht⟩), Subtype.ext (Presentation.flat_ext ?_)⟩
    change mixed p (traceAux A.val) = A.val
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · exact pure_trace_subset _ hx
    · simp [mixed, ht, hc]

private theorem countSubsets (K : Type*) [Fintype K] (k : ℕ) :
    Nat.card (SubsetsOf K k) = (Fintype.card K).choose k := by
  classical
  let s := (Finset.univ : Finset K).powersetCard k
  have hs (T : Finset K) : T ∈ s ↔ T.card = k := by simp [s, Finset.mem_powersetCard]
  let bij : SubsetsOf K k ≃ ↥s :=
    { toFun := fun T => ⟨T.val, (hs T.val).mpr T.property⟩
      invFun := fun T => ⟨T.val, (hs T.val).mp T.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr bij, Nat.card_eq_fintype_card]
  simp [s]

theorem flag_four_aux (e : Frame F K) :
    Nat.card (Bucket e 4) = (Fintype.card F ^ 4).choose 4 := by
  rw [Nat.card_congr (pureEquiv e).symm, countSubsets, cardK e]

theorem flag_three_aux (e : Frame F K) :
    Nat.card (Bucket e 3) = gaussian (Fintype.card F) 8 1 * (Fintype.card F ^ 4).choose 3 := by
  rw [Nat.card_congr (mixedEquiv e).symm, Nat.card_prod, countSubsets, cardK e,
    Nat.card_eq_fintype_card, cardPoint]

def booleanInterval (e : Frame F K) (H : Flats e) (ht : Thin H.val) (hc : H.val.card ≤ 4) :
    Set.Iic H ≃o Set.Iic H.val where
  toFun A := ⟨A.val.val, A.property⟩
  invFun T := ⟨Presentation.ofGen (Generator.small (e := e) T.val
    (thin_mono T.property ht) ((Finset.card_le_card T.property).trans hc)), T.property⟩
  left_inv _ := Subtype.ext (Presentation.flat_ext rfl)
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

abbrev Slice (e : Frame F K) (H : Flats e) (k : ℕ) :=
  {A : Flats e // A ≤ H ∧ A.val.card = k}

private def sliceEquiv (e : Frame F K) (H : Flats e) (ht : Thin H.val)
    (hc : H.val.card ≤ 4) (k : ℕ) : Slice e H k ≃ ↥(H.val.powersetCard k) where
  toFun A := ⟨A.val.val, Finset.mem_powersetCard.mpr ⟨A.property.1, A.property.2⟩⟩
  invFun T :=
    let h := Finset.mem_powersetCard.mp T.property
    ⟨Presentation.ofGen (Generator.small (e := e) T.val
      (thin_mono h.1 ht) ((Finset.card_le_card h.1).trans hc)), h.1, h.2⟩
  left_inv _ := Subtype.ext (Presentation.flat_ext rfl)
  right_inv _ := Subtype.ext rfl

/-- On a Boolean lower interval the ground-set cardinality is the rank.
Read selected ranks from largest to smallest. -/
def LowerFlags (e : Frame F K) : List ℕ → Flats e → Type (max u v)
  | [], _ => PUnit
  | k :: rs, H => (A : Slice e H k) × LowerFlags e rs A.val

def booleanCount : List ℕ → ℕ → ℕ
  | [], _ => 1
  | k :: rs, n => n.choose k * booleanCount rs k

/-- The verifier's `A(d,t;S)`, with ranks in descending order.
Terms with `k-i > t` vanish by the ordinary binomial coefficient. -/
def productCount (q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | k :: rs, d, t =>
    ∑ i ∈ Finset.range (d + 1),
      if i ≤ k then gaussian q d i * t.choose (k - i) * productCount q rs i (k - i)
      else 0

private theorem productCount_zero (q : ℕ) (rs : List ℕ) (t : ℕ) :
    productCount q rs 0 t = booleanCount rs t := by
  induction rs generalizing t with
  | nil => rfl
  | cons k rs ih =>
    simp [productCount, Finset.sum_range_succ, gaussian, booleanCount, ih]

private theorem productCount_one (q : ℕ) (rs : List ℕ) (t : ℕ) :
    productCount q rs 1 t = booleanCount rs (t + 1) := by
  induction rs generalizing t with
  | nil => rfl
  | cons k rs ih =>
    cases k with
    | zero =>
      simp [productCount, Finset.sum_range_succ, gaussian, booleanCount, productCount_zero]
    | succ k =>
      simp [productCount, Finset.sum_range_succ, gaussian, booleanCount, productCount_zero,
        ih, Nat.choose_succ_succ, Nat.add_mul] <;> ring

private theorem finiteFlags (e : Frame F K) (rs : List ℕ) (H : Flats e) :
    Finite (LowerFlags e rs H) := by
  induction rs generalizing H with
  | nil =>
    change Finite PUnit
    infer_instance
  | cons k rs ih =>
    change Finite ((A : Slice e H k) × LowerFlags e rs A.val)
    letI (A : Slice e H k) : Finite (LowerFlags e rs A.val) := ih A.val
    infer_instance

private theorem card_sigma_const {ι : Type*} [Finite ι] {D : ι → Type*}
    [∀ i, Finite (D i)] (n : ℕ) (h : ∀ i, Nat.card (D i) = n) :
    Nat.card (Sigma D) = Nat.card ι * n := by
  classical
  letI : Fintype ι := Fintype.ofFinite _
  letI (i : ι) : Fintype (D i) := Fintype.ofFinite _
  have hd (i : ι) : Fintype.card (D i) = n := by
    simpa only [Nat.card_eq_fintype_card] using h i
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma, hd]

theorem boolean_flags (e : Frame F K) (rs : List ℕ) (H : Flats e)
    (ht : Thin H.val) (hc : H.val.card ≤ 4) :
    Nat.card (LowerFlags e rs H) = booleanCount rs H.val.card := by
  classical
  induction rs generalizing H with
  | nil =>
    change Nat.card PUnit = 1
    simp
  | cons k rs ih =>
    change Nat.card ((A : Slice e H k) × LowerFlags e rs A.val) =
      H.val.card.choose k * booleanCount rs k
    letI (A : Slice e H k) : Finite (LowerFlags e rs A.val) := finiteFlags e rs A.val
    have hf (A : Slice e H k) : Nat.card (LowerFlags e rs A.val) = booleanCount rs k := by
      have hs : A.val.val ⊆ H.val := A.property.1
      exact (ih A.val (thin_mono hs ht) ((Finset.card_le_card hs).trans hc)).trans
        (congrArg (booleanCount rs) A.property.2)
    have hn : Nat.card (Slice e H k) = H.val.card.choose k := by
      rw [Nat.card_congr (sliceEquiv e H ht hc k), Nat.card_eq_fintype_card]
      exact (Fintype.card_coe (H.val.powersetCard k)).trans (Finset.card_powersetCard _ _)
    rw [card_sigma_const (D := fun A : Slice e H k => LowerFlags e rs A.val) _ hf, hn]

private theorem bucket_flags (e : Frame F K) (j : ℕ) (hj : 3 ≤ j) (rs : List ℕ) :
    Nat.card ((H : Bucket e j) × LowerFlags e rs H.val) =
      Nat.card (Bucket e j) * booleanCount rs 4 := by
  letI (H : Bucket e j) : Finite (LowerFlags e rs H.val) := finiteFlags e rs H.val
  apply card_sigma_const
  intro H
  obtain ⟨ht, hc⟩ :=
    (coatom_large e H.val (hj.trans H.property.2.ge)).mp H.property.1
  exact (boolean_flags e rs H.val ht hc.le).trans (congrArg (booleanCount rs) hc)

theorem flag_four_aux_row (e : Frame F K) (rs : List ℕ) :
    Nat.card ((H : Bucket e 4) × LowerFlags e rs H.val) =
      (Fintype.card F ^ 4).choose 4 * productCount (Fintype.card F) rs 0 4 := by
  rw [bucket_flags e 4 (by decide), flag_four_aux e, productCount_zero]

theorem flag_three_aux_row (e : Frame F K) (rs : List ℕ) :
    Nat.card ((H : Bucket e 3) × LowerFlags e rs H.val) =
      gaussian (Fintype.card F) 8 1 * (Fintype.card F ^ 4).choose 3 *
        productCount (Fintype.card F) rs 1 3 := by
  rw [bucket_flags e 3 (by decide), flag_three_aux e, productCount_one]

/-- A single affine chart gives `q³` distinct normalized inputs. -/
private def chartEmb (e : Frame F K) : (Fin 3 → F) ↪ K where
  toFun t := e (coord (⟨3, t⟩ : Ray F))
  inj' s t h := by
    have hh : coord (⟨3, s⟩ : Ray F) = coord (⟨3, t⟩ : Ray F) := e.injective h
    funext i
    fin_cases i
    · simpa [coord] using congrFun hh (0 : Fin 4)
    · simpa [coord] using congrFun hh (1 : Fin 4)
    · simpa [coord] using congrFun hh (2 : Fin 4)

private theorem power_steps {q : ℕ} (hq : 1 < q) : q < q ^ 2 ∧ q ^ 2 < q ^ 3 := by
  have step (n : ℕ) : q ^ n < q ^ (n + 1) := by
    rw [pow_succ]
    simpa only [mul_one] using
      Nat.mul_lt_mul_of_pos_left hq (pow_pos (by omega : 0 < q) n)
  exact ⟨by simpa using step 1, step 2⟩

private theorem mono_bound (i : ℕ) (a : K) :
    (Polynomial.monomial i a).natDegree ≤ i := by
  apply Polynomial.natDegree_monomial_le

private theorem prefix_bound {q : ℕ} (hq : 1 < q) (c : Code K) :
    (prefixPoly q c).natDegree ≤ q ^ 2 := by
  have h2 := (power_steps hq).1
  unfold prefixPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (mono_bound _ _))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (mono_bound 1 c.u).trans (by omega)
  · exact (mono_bound q c.v).trans h2.le

theorem blockSet_injective (e : Frame F K) : Function.Injective (blockSet e) := by
  classical
  intro c d hs
  let q := Fintype.card F
  have hq : 1 < q := card_gt_one F
  obtain ⟨h2, h3⟩ := power_steps hq
  have ha : c.a = d.a := by
    apply (mem_block_aux e d _).mp
    rw [← hs]
    exact (mem_block_aux e c _).mpr rfl
  let P := prefixPoly q c - prefixPoly q d
  have van (t : Fin 3 → F) : P.eval (chartEmb e t) = 0 := by
    let p : Ray F := ⟨3, t⟩
    let x := e (coord p)
    let y := e.symm (graphValue q c x)
    have hm := (mem_block_chart e c p y).mpr rfl
    rw [hs] at hm
    have hv : graphValue q c x = graphValue q d x :=
      e.symm.injective ((mem_block_chart e d p y).mp hm)
    unfold graphValue at hv
    rw [ha] at hv
    change (prefixPoly q c - prefixPoly q d).eval x = 0
    rw [Polynomial.eval_sub, sub_eq_zero]
    exact add_right_cancel hv
  have hp : prefixPoly q c = prefixPoly q d := by
    by_contra hn
    have hP : P ≠ 0 := sub_ne_zero.mpr hn
    have hsub : Finset.univ.map (chartEmb e) ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (van t))
    have hb : q ^ 3 ≤ P.roots.toFinset.card := by
      simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        using Finset.card_le_card hsub
    have hm : P.roots.toFinset.card ≤ P.roots.card := by apply Multiset.toFinset_card_le
    have hd : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    have hu : P.natDegree ≤ q ^ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (prefix_bound hq c) (prefix_bound hq d))
    exact h3.not_ge (hb.trans (hm.trans (hd.trans hu)))
  have get (n : ℕ) := congrArg (fun f : Polynomial K => f.coeff n) hp
  have hu := get 1
  have hv := get q
  have hw := get (q ^ 2)
  have h12 : 1 < q ^ 2 := hq.trans h2
  simp [prefixPoly, Polynomial.coeff_monomial, hq.ne, hq.ne', h2.ne, h2.ne',
    h12.ne, h12.ne'] at hu hv hw
  cases c
  cases d
  congr 1 <;> assumption

def mergedFlat (e : Frame F K) (c : Code K) : Flats e :=
  Presentation.ofGen (Generator.merged c)

/-- An old flat containing the auxiliary label has geometric dimension at
most three. It cannot contain both zero and all `q³` vectors of the chart. -/
private theorem not_block_subset_old (e : Frame F K) (c : Code K)
    (U : Submodule F (K × K)) (T : Finset K) (hr : Module.finrank F U + T.card ≤ 4) :
    ¬ blockSet e c ⊆ oldSet e U T := by
  classical
  intro hs
  have ha : c.a ∈ T := by
    simpa [oldSet, collect] using hs ((mem_block_aux e c c.a).mpr rfl)
  have ht : 0 < T.card := Finset.card_pos.mpr ⟨c.a, ha⟩
  have hd : Module.finrank F U ≤ 3 := by omega
  let z (t : Fin 3 → F) : Point F :=
    .inl ((⟨3, t⟩ : Ray F), e.symm (graphValue (Fintype.card F) c (chartEmb e t)))
  have hz (t : Fin 3 → F) : Sum.inl (z t) ∈ blockSet e c :=
    (mem_block_chart e c (⟨3, t⟩ : Ray F) _).mpr rfl
  have hzU (t : Fin 3 → F) : vector e (z t) ∈ U := by
    simpa [oldSet, collect] using hs (hz t)
  let f : (Fin 3 → F) ↪ U :=
    ⟨fun t => ⟨vector e (z t), hzU t⟩,
      fun _ _ he => (chartEmb e).injective (congrArg (fun x : U => x.val.1) he)⟩
  let D := Finset.univ.map f
  have hD : D.card = Fintype.card F ^ 3 := by
    simp only [D, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hn : (0 : U) ∉ D := by
    intro h
    obtain ⟨t, _, he⟩ := Finset.mem_map.mp h
    have hfirst : e (coord (⟨3, t⟩ : Ray F)) = 0 :=
      congrArg (fun x : U => x.val.1) he
    have hzero : coord (⟨3, t⟩ : Ray F) = 0 := e.injective (by simpa using hfirst)
    have hpivot := congrFun hzero (3 : Fin 4)
    simpa [coord] using hpivot
  letI : Fintype U := Fintype.ofFinite _
  have lb : Fintype.card F ^ 3 + 1 ≤ Fintype.card U := by
    calc
      _ = (insert (0 : U) D).card := by simp [hn, hD]
      _ ≤ _ := Finset.card_le_univ _
  have hcard : Fintype.card U = Fintype.card F ^ Module.finrank F U := by
    first
    | apply Module.card_eq_pow_finrank <;> infer_instance
    | simpa only [Fintype.card_fun, Fintype.card_fin] using
        Fintype.card_congr (Module.finBasis F U).equivFun.toEquiv
    | exact?
  have ub : Fintype.card U ≤ Fintype.card F ^ 3 := by
    rw [hcard]
    have := card_gt_one F
    gcongr <;> omega
  omega

theorem merged_coatom (e : Frame F K) (c : Code K) : IsCoatom (mergedFlat e c) := by
  classical
  constructor
  · intro he
    obtain ⟨a, ha⟩ := exists_ne c.a
    have h := Presentation.subset_top (Generator e) ({Sum.inr a} : Finset (Ground F K))
    rw [← he] at h
    exact ha ((mem_block_aux e c a).mp (h (Finset.mem_singleton_self _)))
  · intro B hb
    by_contra hp
    obtain ⟨S, hg, hB⟩ := Presentation.exists_bound B hp
    have hle : blockSet e c ⊆ B.val := hb.le
    cases hg with
    | small S _ hc =>
      have hmono (a b : ℕ) (hab : a ≤ b) : gaussian a 4 1 + 1 ≤ gaussian b 4 1 + 1 := by
        simp only [gaussian]
        gcongr
      have hbig : 4 < (blockSet e c).card := by
        rw [card_block, cardRay]
        exact (by decide : 4 < gaussian 2 4 1 + 1).trans_le
          (hmono 2 _ (card_gt_one F))
      exact hbig.not_ge ((Finset.card_le_card (hle.trans hB)).trans hc)
    | old U T _ hk =>
      have hr : Module.finrank F U + T.card ≤ 4 := by
        rcases hk with h | ⟨h, _⟩ <;> omega
      exact not_block_subset_old e c U T hr (hle.trans hB)
    | merged d =>
      have he := Finset.eq_of_subset_of_card_le (hle.trans hB) (by simp only [card_block, le_refl])
      apply hb.not_ge
      change B.val ⊆ blockSet e c
      simpa only [he] using hB

abbrev Merged (e : Frame F K) := Set.range (mergedFlat e)

private def codeEquiv (K : Type*) : Code K ≃ K × K × K × K where
  toFun c := (c.a, c.u, c.v, c.w)
  invFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem merged_count (e : Frame F K) :
    Nat.card (Merged e) = Fintype.card F ^ 16 := by
  classical
  have hi : Function.Injective (mergedFlat e) := fun c d h =>
    blockSet_injective e (congrArg (fun A : Flats e => A.val) h)
  rw [Nat.card_congr (Equiv.ofInjective (mergedFlat e) hi).symm,
    Nat.card_congr (codeEquiv K), Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, cardK e]
  ring

theorem atomsBelow_merged (e : Frame F K) (H : Merged e) :
    Nat.card (Presentation.AtomsBelow H.val) = gaussian (Fintype.card F) 4 1 + 1 := by
  rcases H with ⟨_, c, rfl⟩
  rw [Presentation.card_atomsBelow (emptyGen e) (singleGen e)]
  exact (card_block e c).trans (congrArg (fun n : ℕ => n + 1) (cardRay F))

theorem flag_one_merged_row (e : Frame F K) :
    Nat.card ((H : Merged e) × Presentation.AtomsBelow H.val) =
      Fintype.card F ^ 16 * (gaussian (Fintype.card F) 4 1 + 1) := by
  rw [card_sigma_const (D := fun H : Merged e => Presentation.AtomsBelow H.val)
    _ (atomsBelow_merged e), merged_count e]

end StageThree

end

#print axioms StageThree.graphValue_eq
#print axioms StageThree.flag_one
#print axioms StageThree.coatom_large
#print axioms StageThree.flag_four_aux
#print axioms StageThree.flag_three_aux
#print axioms StageThree.booleanInterval
#print axioms StageThree.boolean_flags
#print axioms StageThree.flag_four_aux_row
#print axioms StageThree.flag_three_aux_row
#print axioms StageThree.blockSet_injective
#print axioms StageThree.merged_coatom
#print axioms StageThree.merged_count
#print axioms StageThree.atomsBelow_merged
#print axioms StageThree.flag_one_merged_row
```

For the presented lattice, this proves the atom count, all flag counts in the \((0,4)\) and \((1,3)\) rows, and the multiplicity and atom incidences of the \(q^{16}\) merged coatoms; the remaining flag counts and matroid identification are not proved here.
