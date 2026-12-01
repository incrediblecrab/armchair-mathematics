```lean
import Mathlib

noncomputable section

namespace StageThree

namespace Moore

variable {E : Type*}

def hull (G : Set (Set E)) (s : Set E) : Set E :=
  {x | ∀ H ∈ G, s ⊆ H → x ∈ H}

private theorem leHull (G : Set (Set E)) (s : Set E) : s ⊆ hull G s := by
  intro x hx H _ hs
  exact hs hx

private theorem hullMono (G : Set (Set E)) {s t : Set E} (h : s ⊆ t) :
    hull G s ⊆ hull G t := by
  intro x hx H hH ht
  exact hx H hH (h.trans ht)

abbrev Flat (G : Set (Set E)) := {s : Set E // hull G s = s}

def ofGen {G : Set (Set E)} {s : Set E} (hs : s ∈ G) : Flat G :=
  ⟨s, Set.Subset.antisymm (by
    intro x hx
    exact hx s hs (fun _ hy => hy)) (leHull G s)⟩

private def close (G : Set (Set E)) (s : Set E) : Flat G :=
  ⟨hull G s, Set.Subset.antisymm (by
    intro x hx H hH hs
    apply hx H hH
    intro y hy
    exact hy H hH hs) (leHull G _)⟩

private def insertion (G : Set (Set E)) :
    GaloisInsertion (close G) (fun A : Flat G => A.val) where
  choice s _ := close G s
  gc := by
    intro s A
    change (hull G s ⊆ A.val) ↔ s ⊆ A.val
    constructor
    · intro h
      exact (leHull G s).trans h
    · intro h
      simpa only [A.property] using hullMono G h
  le_l_u A := leHull G A.val
  choice_eq _ _ := rfl

instance (G : Set (Set E)) : CompleteLattice (Flat G) :=
  (insertion G).liftCompleteLattice

theorem topVal (G : Set (Set E)) : (⊤ : Flat G).val = Set.univ := by
  let U : Flat G :=
    ⟨Set.univ, Set.Subset.antisymm (Set.subset_univ _) (leHull G _)⟩
  exact Set.Subset.antisymm (Set.subset_univ _) (show U ≤ ⊤ from le_top)

theorem botVal {G : Set (Set E)} (h : (∅ : Set E) ∈ G) :
    (⊥ : Flat G).val = ∅ := by
  exact Set.Subset.antisymm (show (⊥ : Flat G) ≤ ofGen h from bot_le)
    (Set.empty_subset _)

end Moore

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian q n k + q ^ (k + 1) * gaussian q n (k + 1)

/-- Normalize the last nonzero coordinate to one; only its prefix is stored. -/
abbrev Point (F : Type*) := (i : Fin 8) × (Fin i.val → F)

abbrev Ground (F K : Type*) := Point F ⊕ K

abbrev Frame (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  (Fin 4 → F) ≃ₗ[F] K

structure Code (K : Type*) where
  a : K
  u : K
  v : K
  w : K

def auxSet (F : Type*) {K : Type*} (T : Finset K) : Set (Ground F K)
  | .inl _ => False
  | .inr a => a ∈ T

def traceAux {F K : Type*} [Fintype K] (s : Set (Ground F K)) : Finset K := by
  classical
  exact Finset.univ.filter (fun a => Sum.inr a ∈ s)

@[simp] private theorem memTrace {F K : Type*} [Fintype K]
    {s : Set (Ground F K)} {a : K} :
    a ∈ traceAux s ↔ Sum.inr a ∈ s := by
  classical
  simp [traceAux]

@[simp] private theorem trace_auxSet (F : Type*) {K : Type*} [Fintype K]
    (T : Finset K) : traceAux (auxSet F T) = T := by
  ext a
  exact memTrace

private theorem traceMono {F K : Type*} [Fintype K] {s t : Set (Ground F K)}
    (h : s ⊆ t) : traceAux s ⊆ traceAux t := by
  intro a ha
  exact memTrace.mpr (h (memTrace.mp ha))

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

private def coord (z : Point F) (i : Fin 8) : F :=
  if h : i.val < z.1.val then z.2 ⟨i.val, h⟩ else if i = z.1 then 1 else 0

def vector (e : Frame F K) (z : Point F) : K × K :=
  (e (fun j => coord z ⟨j.val, by have := j.isLt; omega⟩),
   e (fun j => coord z ⟨4 + j.val, by have := j.isLt; omega⟩))

def oldSet (e : Frame F K) (U : Submodule F (K × K)) (T : Finset K) :
    Set (Ground F K)
  | .inl z => vector e z ∈ U
  | .inr a => a ∈ T

def blockSet (e : Frame F K) (c : Code K) : Set (Ground F K)
  | .inl z =>
    let q := Fintype.card F
    let p := vector e z
    p.2 = c.u * p.1 + c.v * p.1 ^ q + c.w * p.1 ^ (q ^ 2) + c.a * p.1 ^ (q ^ 3)
  | .inr a => a = c.a

/-- Proper-flat generators from the coalescence construction.
The purely auxiliary case is separated so its intervals can be counted directly. -/
inductive Generator (e : Frame F K) : Set (Ground F K) → Prop
  | aux (T : Finset K) (small : T.card ≤ 4) : Generator e (auxSet F T)
  | point (p : Point F) : Generator e ({Sum.inl p} : Set (Ground F K))
  | old (U : Submodule F (K × K)) (T : Finset K) (pos : 0 < Module.finrank F U)
      (keep : Module.finrank F U + T.card ≤ 3 ∨
        (Module.finrank F U + T.card = 4 ∧
          ∀ c : Code K, ¬ oldSet e U T ⊆ blockSet e c)) :
      Generator e (oldSet e U T)
  | merged (c : Code K) : Generator e (blockSet e c)

abbrev Flats (e : Frame F K) := Moore.Flat (Generator e)

private theorem emptyGen (e : Frame F K) : Generator e ∅ := by
  have h : auxSet F (∅ : Finset K) = ∅ := by
    ext x
    cases x <;> simp [auxSet]
  rw [← h]
  exact Generator.aux (e := e) _ (by simp)

private theorem singleGen (e : Frame F K) (x : Ground F K) : Generator e {x} := by
  cases x with
  | inl z => exact Generator.point (e := e) z
  | inr a =>
    have h : auxSet F ({a} : Finset K) = ({Sum.inr a} : Set (Ground F K)) := by
      ext y
      cases y <;> simp [auxSet]
    rw [← h]
    exact Generator.aux (e := e) _ (by simp)

private def oneFlat (e : Frame F K) (x : Ground F K) : Flats e :=
  Moore.ofGen (G := Generator e) (singleGen e x)

private theorem oneAtom (e : Frame F K) (x : Ground F K) : IsAtom (oneFlat e x) := by
  have hbot := Moore.botVal (G := Generator e) (emptyGen e)
  constructor
  · intro he
    have hh := congrArg (fun A : Flats e => A.val) he
    change ({x} : Set (Ground F K)) = (⊥ : Flats e).val at hh
    rw [hbot] at hh
    exact (show x ∈ (∅ : Set (Ground F K)) from hh ▸ Set.mem_singleton x)
  · intro B hb
    apply Subtype.ext
    rw [hbot]
    refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    intro y hy
    exfalso
    have hxy : y = x := Set.mem_singleton_iff.mp (show y ∈ (oneFlat e x).val from hb.le hy)
    apply hb.not_ge
    change ({x} : Set (Ground F K)) ⊆ B.val
    exact Set.singleton_subset_iff.mpr (hxy ▸ hy)

abbrev Atom (e : Frame F K) := {A : Flats e // IsAtom A}

private def atomEquiv (e : Frame F K) : Ground F K ≃ Atom e := by
  classical
  refine Equiv.ofBijective (fun x => ⟨oneFlat e x, oneAtom e x⟩) ⟨?_, ?_⟩
  · intro x y he
    have h : ({x} : Set (Ground F K)) = {y} :=
      congrArg (fun a : Atom e => a.val.val) he
    exact Set.mem_singleton_iff.mp (show x ∈ ({y} : Set (Ground F K)) from
      h ▸ Set.mem_singleton x)
  · rintro ⟨A, hA⟩
    have hn : A.val.Nonempty := by
      by_contra h
      apply hA.1
      apply Subtype.ext
      rw [Moore.botVal (G := Generator e) (emptyGen e)]
      refine Set.Subset.antisymm ?_ (Set.empty_subset _)
      intro y hy
      exact (h ⟨y, hy⟩).elim
    obtain ⟨x, hx⟩ := hn
    have hle : oneFlat e x ≤ A := Set.singleton_subset_iff.mpr hx
    refine ⟨x, Subtype.ext ?_⟩
    change oneFlat e x = A
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    apply (oneAtom e x).1
    first | exact hA.2 _ hlt | exact hA.2 hlt

private theorem cardPoint (F : Type*) [Fintype F] :
    Fintype.card (Point F) = gaussian (Fintype.card F) 8 1 := by
  classical
  simp [Point, Fintype.card_sigma, Fintype.card_fun, Fin.sum_univ_succ,
    Fin.val_succ, gaussian] <;> ring

private theorem cardK (e : Frame F K) : Fintype.card K = Fintype.card F ^ 4 := by
  classical
  simpa only [Fintype.card_fun, Fintype.card_fin] using (Fintype.card_congr e.toEquiv).symm

theorem flag_one (e : Frame F K) :
    Nat.card (Atom e) = gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  classical
  rw [Nat.card_congr (atomEquiv e).symm, Nat.card_eq_fintype_card]
  change Fintype.card (Point F ⊕ K) = _
  rw [Fintype.card_sum, cardPoint, cardK e]

private theorem largeGenerator (e : Frame F K) {S : Set (Ground F K)}
    (hg : Generator e S) (h : 4 ≤ (traceAux S).card) :
    ∃ T : Finset K, T.card = 4 ∧ S = auxSet F T := by
  classical
  cases hg with
  | aux T small =>
    rw [trace_auxSet] at h
    exact ⟨T, le_antisymm small h, rfl⟩
  | point p =>
    have he : traceAux ({Sum.inl p} : Set (Ground F K)) = ∅ := by
      ext a
      simp
    simp [he] at h
  | old U T pos keep =>
    have he : traceAux (oldSet e U T) = T := by
      ext a
      exact memTrace
    rw [he] at h
    rcases keep with hk | ⟨hk, _⟩ <;> omega
  | merged c =>
    have he : traceAux (blockSet e c) = {c.a} := by
      ext a
      simp [blockSet]
    simp [he] at h

private theorem carrierTop (e : Frame F K) (A : Flats e) :
    A.val = Set.univ ↔ A = ⊤ := by
  constructor
  · intro h
    exact Subtype.ext (h.trans (Moore.topVal (Generator e)).symm)
  · rintro rfl
    exact Moore.topVal _

/-- Intersections introduce no additional proper flats containing four auxiliary points. -/
theorem fourAux_description (e : Frame F K) (A : Flats e) (hp : A ≠ ⊤)
    (h4 : 4 ≤ (traceAux A.val).card) :
    ∃ T : Finset K, T.card = 4 ∧ A.val = auxSet F T := by
  classical
  have hex : ∃ H, Generator e H ∧ A.val ⊆ H := by
    by_contra hn
    apply hp
    apply (carrierTop e A).mp
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    intro x _
    rw [← A.property]
    intro H hH hs
    exact (hn ⟨H, hH, hs⟩).elim
  obtain ⟨H, hg, hs⟩ := hex
  obtain ⟨T, ht, rfl⟩ := largeGenerator e hg
    (h4.trans (Finset.card_le_card (traceMono hs)))
  have hle : traceAux A.val ⊆ T := by simpa only [trace_auxSet] using traceMono hs
  have he : traceAux A.val = T := Finset.eq_of_subset_of_card_le hle (by omega)
  refine ⟨T, ht, Set.Subset.antisymm hs ?_⟩
  intro x hx
  cases x with
  | inl p => exact False.elim hx
  | inr a =>
    apply memTrace.mp
    rw [he]
    exact hx

private def fourFlat (e : Frame F K) (T : Finset K) (ht : T.card = 4) : Flats e :=
  Moore.ofGen (G := Generator e) (Generator.aux (e := e) T ht.le)

theorem fourAux_coatom (e : Frame F K) (T : Finset K) (ht : T.card = 4) :
    IsCoatom (fourFlat e T ht) := by
  classical
  constructor
  · intro he
    let p : Point F := ⟨0, fun _ => 0⟩
    have hu := (carrierTop e (fourFlat e T ht)).mpr he
    have hx : (Sum.inl p : Ground F K) ∈ (fourFlat e T ht).val :=
      hu.symm ▸ Set.mem_univ _
    exact hx
  · intro B hb
    by_contra hp
    have hs : auxSet F T ⊆ B.val := hb.le
    have hle : T ⊆ traceAux B.val := by simpa only [trace_auxSet] using traceMono hs
    obtain ⟨U, hU, hB⟩ := fourAux_description e B hp
      (by simpa only [ht] using Finset.card_le_card hle)
    have hTU : T ⊆ U := by simpa only [hB, trace_auxSet] using hle
    have he : T = U := Finset.eq_of_subset_of_card_le hTU (by omega)
    apply hb.ne
    apply Subtype.ext
    change auxSet F T = B.val
    rw [hB, he]

abbrev FourHyper (e : Frame F K) :=
  {A : Flats e // IsCoatom A ∧ 4 ≤ (traceAux A.val).card}

private def fourEquiv (e : Frame F K) :
    {T : Finset K // T.card = 4} ≃ FourHyper e where
  toFun T := ⟨fourFlat e T.val T.property, fourAux_coatom e T.val T.property, by
    change 4 ≤ (traceAux (auxSet F T.val)).card
    rw [trace_auxSet, T.property]⟩
  invFun A := ⟨traceAux A.val.val, by
    obtain ⟨T, ht, he⟩ := fourAux_description e A.val A.property.1.1 A.property.2
    simpa only [he, trace_auxSet] using ht⟩
  left_inv T := Subtype.ext (trace_auxSet F T.val)
  right_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    change auxSet F (traceAux A.val.val) = A.val.val
    obtain ⟨T, _, he⟩ := fourAux_description e A.val A.property.1.1 A.property.2
    rw [he, trace_auxSet]

private theorem countSubsets (K : Type*) [Fintype K] (k : ℕ) :
    Nat.card {T : Finset K // T.card = k} = (Fintype.card K).choose k := by
  classical
  let s := (Finset.univ : Finset K).powersetCard k
  have hs (T : Finset K) : T ∈ s ↔ T.card = k := by simp [s, Finset.mem_powersetCard]
  let bij : {T : Finset K // T.card = k} ≃ ↥s :=
    { toFun := fun T => ⟨T.val, (hs T.val).mpr T.property⟩
      invFun := fun T => ⟨T.val, (hs T.val).mp T.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr bij, Nat.card_eq_fintype_card]
  simp [s, Finset.card_powersetCard]

theorem flag_four_aux (e : Frame F K) :
    Nat.card (FourHyper e) = (Fintype.card F ^ 4).choose 4 := by
  rw [Nat.card_congr (fourEquiv e).symm, countSubsets, cardK e]

abbrev AtomsBelow (e : Frame F K) (H : Flats e) := {a : Atom e // a.val ≤ H}

private def belowEquiv (e : Frame F K) (H : Flats e) :
    {x : Ground F K // x ∈ H.val} ≃ AtomsBelow e H := by
  apply (atomEquiv e).subtypeEquiv
  intro x
  change x ∈ H.val ↔ ({x} : Set (Ground F K)) ⊆ H.val
  exact Set.singleton_subset_iff.symm

private def auxPointsEquiv (F : Type*) {K : Type*} (T : Finset K) :
    ↥T ≃ {x : Ground F K // x ∈ auxSet F T} where
  toFun a := ⟨Sum.inr a.val, a.property⟩
  invFun
    | ⟨.inr a, h⟩ => ⟨a, h⟩
    | ⟨.inl _, h⟩ => False.elim h
  left_inv _ := rfl
  right_inv
    | ⟨.inr _, _⟩ => rfl
    | ⟨.inl _, h⟩ => False.elim h

theorem atomsBelow_four_aux (e : Frame F K) (H : FourHyper e) :
    Nat.card (AtomsBelow e H.val) = 4 := by
  classical
  obtain ⟨T, ht, he⟩ := fourAux_description e H.val H.property.1.1 H.property.2
  rw [Nat.card_congr (belowEquiv e H.val).symm, he,
    Nat.card_congr (auxPointsEquiv F T).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe, ht]

theorem flag_one_four_aux (e : Frame F K) :
    Nat.card ((H : FourHyper e) × AtomsBelow e H.val) =
      (Fintype.card F ^ 4).choose 4 * 4 := by
  classical
  letI : Fintype (FourHyper e) := Fintype.ofFinite _
  letI (H : FourHyper e) : Fintype (AtomsBelow e H.val) := Fintype.ofFinite _
  have hf (H : FourHyper e) : Fintype.card (AtomsBelow e H.val) = 4 := by
    simpa only [Nat.card_eq_fintype_card] using atomsBelow_four_aux e H
  have hn : Fintype.card (FourHyper e) = (Fintype.card F ^ 4).choose 4 := by
    simpa only [Nat.card_eq_fintype_card] using flag_four_aux e
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [hf, hn, nsmul_eq_mul]

end StageThree

end

#print axioms StageThree.flag_one
#print axioms StageThree.fourAux_description
#print axioms StageThree.fourAux_coatom
#print axioms StageThree.flag_four_aux
#print axioms StageThree.atomsBelow_four_aux
#print axioms StageThree.flag_one_four_aux
```

For the generated flat lattice, the file proves the atom count \({8\brack1}_q+q^4\), classifies the \(\binom{q^4}{4}\) purely auxiliary hyperplanes, and counts their \(4\binom{q^4}{4}\) point–hyperplane flags; the matroid identification and remaining flag counts are not proved.
