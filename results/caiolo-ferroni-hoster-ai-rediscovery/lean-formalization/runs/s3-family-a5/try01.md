```lean
import Mathlib

namespace CFHStageThree

noncomputable section

/-- The Gaussian recurrence, with out-of-range entries zero. -/
def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian q n k + q ^ (k + 1) * gaussian q n (k + 1)

/-- Projective coordinates in dimension four, normalized at the last
nonzero coordinate. -/
abbrev Dir (F : Type*) := Unit ⊕ F ⊕ (F × F) ⊕ (F × F × F)

def coords {F : Type*} [Field F] : Dir F → F × F × F × F
  | .inl _ => (1, 0, 0, 0)
  | .inr (.inl x) => (x, 1, 0, 0)
  | .inr (.inr (.inl (x, y))) => (x, y, 1, 0)
  | .inr (.inr (.inr (x, y, z))) => (x, y, z, 1)

private theorem coords_injective {F : Type*} [Field F] :
    Function.Injective (coords (F := F)) := by
  rintro (⟨⟩ | x | ⟨x, y⟩ | ⟨x, y, z⟩)
    (⟨⟩ | u | ⟨u, v⟩ | ⟨u, v, w⟩) h <;> simp_all [coords]

/-- A choice of coordinates in the degree-four extension. The base field
is an arbitrary finite field, not necessarily a prime field. -/
abbrev Frame (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  (F × F × F × F) ≃ₗ[F] K

/-- A nonvertical projective point has a normalized first coordinate
and an unrestricted second coordinate. -/
abbrev Geom (F K : Type*) := (Dir F × K) ⊕ Dir F
abbrev Ground (F K : Type*) := Geom F K ⊕ K
abbrev Code (K : Type*) := K × K × K × K

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def liftPoint (B : Frame F K) : Geom F K → K × K
  | .inl (i, y) => (B (coords i), y)
  | .inr i => (0, B (coords i))

def lowPoly (q : ℕ) (c : K × K × K) : Polynomial K :=
  Polynomial.monomial 1 c.1 + Polynomial.monomial q c.2.1 +
    Polynomial.monomial (q ^ 2) c.2.2

/-- The codeword is stored in the order `(a,u,v,w)`. -/
def value (q : ℕ) (c : Code K) (t : K) : K :=
  (lowPoly q c.2).eval t + c.1 * t ^ (q ^ 3)

private theorem lt_square {q : ℕ} (hq : 1 < q) : q < q ^ 2 := by
  simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hq (by omega : 0 < q)

private theorem lowPoly_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (lowPoly (K := K) q) := by
  rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ h
  have hs := lt_square hq
  have ht := hq.trans hs
  have e₁ := congrArg (fun P : Polynomial K => P.coeff 1) h
  have e₂ := congrArg (fun P : Polynomial K => P.coeff q) h
  have e₃ := congrArg (fun P : Polynomial K => P.coeff (q ^ 2)) h
  simp [lowPoly, Polynomial.coeff_monomial, hq.ne, hq.ne', hs.ne, hs.ne',
    ht.ne, ht.ne'] at e₁ e₂ e₃
  simp [e₁, e₂, e₃]

private theorem lowPoly_degree {q : ℕ} (hq : 1 < q) (c : K × K × K) :
    (lowPoly q c).natDegree ≤ q ^ 2 := by
  have hm (n : ℕ) (z : K) : (Polynomial.monomial n z).natDegree ≤ n := by
    first | exact Polynomial.natDegree_monomial_le .. | exact?
  unfold lowPoly
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le ((hm _ _).trans (hq.trans (lt_square hq)).le)
      ((hm _ _).trans (lt_square hq).le)
  · exact hm _ _

/-- This bound applies to any set of distinct test inputs, including
all the elements of a putative common geometric subspace. -/
theorem sameTag_agreement_bound {q : ℕ} (hq : 1 < q) {c d : Code K}
    (htag : c.1 = d.1) (hne : c ≠ d) {I : Type*} [Fintype I]
    (x : I ↪ K) (agree : ∀ i, value q c (x i) = value q d (x i)) :
    Fintype.card I ≤ q ^ 2 := by
  classical
  let P := lowPoly q c.2 - lowPoly q d.2
  have hP : P ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact hne (Prod.ext htag (lowPoly_injective hq h))
  have hsub : Finset.univ.map x ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hP).mpr
    change (lowPoly q c.2 - lowPoly q d.2).eval (x i) = 0
    rw [Polynomial.eval_sub]
    apply sub_eq_zero.mpr
    have he := agree i
    unfold value at he
    rw [htag] at he
    exact add_right_cancel he
  calc
    Fintype.card I = (Finset.univ.map x).card := by simp
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := by first | exact Polynomial.card_roots' _ | exact?
    _ ≤ q ^ 2 := (Polynomial.natDegree_sub_le _ _).trans
      (max_le (lowPoly_degree hq _) (lowPoly_degree hq _))

variable [Fintype F]

def block (B : Frame F K) (c : Code K) : Set (Ground F K)
  | .inl (.inl (i, y)) => y = value (Fintype.card F) c (B (coords i))
  | .inl (.inr _) => False
  | .inr a => a = c.1

theorem block_injective (B : Frame F K) : Function.Injective (block B) := by
  intro c d h
  have htag : c.1 = d.1 := by
    have hc : (Sum.inr c.1 : Ground F K) ∈ block B c := rfl
    rw [h] at hc
    exact hc
  by_contra hne
  let x : Dir F ↪ K := ⟨fun i => B (coords i), B.injective.comp coords_injective⟩
  have hq : 1 < Fintype.card F := by first | exact Fintype.one_lt_card | exact?
  have hb := sameTag_agreement_bound hq htag hne x (by
    intro i
    let y := value (Fintype.card F) c (x i)
    have hc : (Sum.inl (.inl (i, y)) : Ground F K) ∈ block B c := rfl
    rw [h] at hc
    exact hc)
  simp [Dir, pow_two] at hb <;> omega

def productFlat (B : Frame F K) (U : Submodule F (K × K)) (T : Finset K) :
    Set (Ground F K)
  | .inl g => liftPoint B g ∈ U
  | .inr a => a ∈ T

/-- Generators of the flat lattice. Empty and singleton generators are
listed explicitly. The top is the intersection of the empty family. -/
inductive Cut (B : Frame F K) : Set (Ground F K) → Prop where
  | empty : Cut B ∅
  | point (x : Ground F K) : Cut B {x}
  | low (U : Submodule F (K × K)) (T : Finset K)
      (hr : Module.finrank F U + T.card ≤ 3) : Cut B (productFlat B U T)
  | oldFour (U : Submodule F (K × K)) (T : Finset K)
      (hr : Module.finrank F U + T.card = 4)
      (keep : ∀ c : Code K, ¬ (productFlat B U T ⊆ block B c)) :
      Cut B (productFlat B U T)
  | newFour (c : Code K) : Cut B (block B c)

section Intersections

variable {E : Type*}

def hull (G : Set E → Prop) (s : Set E) : Set E :=
  {x | ∀ H, G H → s ⊆ H → x ∈ H}

abbrev ClosedSets (G : Set E → Prop) :=
  {s : Set E // ∀ x, x ∈ hull G s → x ∈ s}

private def generated {G : Set E → Prop} {s : Set E} (hs : G s) : ClosedSets G :=
  ⟨s, fun _ hx => hx s hs (fun _ h => h)⟩

private def close (G : Set E → Prop) (s : Set E) : ClosedSets G :=
  ⟨hull G s, fun _ hx H hg hs => hx H hg (fun _ hy => hy H hg hs)⟩

instance closedSetsLattice (G : Set E → Prop) : Lattice (ClosedSets G) where
  __ := inferInstanceAs (PartialOrder (ClosedSets G))
  sup A D := close G (A.1 ∪ D.1)
  le_sup_left A D := by
    intro x hx H hg h
    exact h (Or.inl hx)
  le_sup_right A D := by
    intro x hx H hg h
    exact h (Or.inr hx)
  sup_le A D T ha hd := by
    intro x hx
    apply T.2 x
    intro H hg hT
    exact hx H hg (Set.union_subset (fun _ hy => hT (ha hy)) (fun _ hy => hT (hd hy)))
  inf A D := ⟨A.1 ∩ D.1, by
    intro x hx
    exact ⟨A.2 x (fun H hg h => hx H hg (fun _ hy => h hy.1)),
      D.2 x (fun H hg h => hx H hg (fun _ hy => h hy.2))⟩⟩
  inf_le_left _ _ := fun _ hx => hx.1
  inf_le_right _ _ := fun _ hx => hx.2
  le_inf _ _ _ ha hd := fun _ hx => ⟨ha hx, hd hx⟩

end Intersections

abbrev Flats (B : Frame F K) := ClosedSets (Cut B)

instance flatsBot (B : Frame F K) : OrderBot (Flats B) where
  bot := generated (Cut.empty (B := B))
  bot_le _ := Set.empty_subset _

instance flatsTop (B : Frame F K) : OrderTop (Flats B) where
  top := ⟨Set.univ, fun _ _ => Set.mem_univ _⟩
  le_top _ := Set.subset_univ _

def pointFlat (B : Frame F K) (x : Ground F K) : Flats B :=
  generated (Cut.point (B := B) x)

theorem point_isAtom (B : Frame F K) (x : Ground F K) : IsAtom (pointFlat B x) := by
  constructor
  · intro h
    have he := congrArg (fun T : Flats B => T.val) h
    change ({x} : Set (Ground F K)) = ∅ at he
    simpa using he
  · intro T h
    apply le_antisymm ?_ bot_le
    intro y hy
    have hyx : y = x := h.le hy
    have hx : x ∈ T.val := hyx ▸ hy
    have hle : pointFlat B x ≤ T := Set.singleton_subset_iff.mpr hx
    exact (h.not_ge hle).elim

abbrev Atoms (B : Frame F K) := {A : Flats B // IsAtom A}

def pointEquiv (B : Frame F K) : Ground F K ≃ Atoms B :=
  Equiv.ofBijective (fun x => ⟨pointFlat B x, point_isAtom B x⟩) (by
    constructor
    · intro x y he
      have h := congrArg (fun a : Atoms B => a.1.1) he
      change ({x} : Set (Ground F K)) = {y} at h
      simpa using h
    · intro A
      have hn : A.1.val.Nonempty := by
        by_contra h
        apply A.2.1
        apply Subtype.ext
        exact Set.not_nonempty_iff_eq_empty.mp h
      obtain ⟨x, hx⟩ := hn
      have hle : pointFlat B x ≤ A.1 := Set.singleton_subset_iff.mpr hx
      refine ⟨x, Subtype.ext ?_⟩
      rcases hle.lt_or_eq with h | h
      · have hb : pointFlat B x = ⊥ := by
          first | exact A.2.2 _ h | exact A.2.2 h
        exact ((point_isAtom B x).1 hb).elim
      · exact h)

variable [Fintype K]

private theorem card_extension (B : Frame F K) : Fintype.card K = Fintype.card F ^ 4 := by
  calc
    Fintype.card K = Fintype.card (F × F × F × F) := Fintype.card_congr B.symm.toEquiv
    _ = _ := by simp <;> ring

/-- The verifier entry for the rank set `{1}`. -/
theorem rankOne_count (B : Frame F K) :
    Nat.card (Atoms B) = gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  rw [Nat.card_congr (pointEquiv B).symm, Nat.card_eq_fintype_card]
  simp [Ground, Geom, Dir, card_extension B, gaussian] <;> ring

abbrev BlockFlats (B : Frame F K) :=
  {H : Flats B // ∃ c : Code K, H.val = block B c}

def indexedBlock (B : Frame F K) (c : Code K) : BlockFlats B :=
  ⟨generated (Cut.newFour (B := B) c), ⟨c, rfl⟩⟩

def blockEquiv (B : Frame F K) : Code K ≃ BlockFlats B :=
  Equiv.ofBijective (indexedBlock B) (by
    constructor
    · intro c d h
      exact block_injective B (congrArg (fun H : BlockFlats B => H.1.1) h)
    · intro H
      obtain ⟨c, hc⟩ := H.2
      exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩)

/-- The multiplicity `b` counts distinct flats, not code presentations. -/
theorem blockFlat_count (B : Frame F K) :
    Nat.card (BlockFlats B) = Fintype.card F ^ 16 := by
  rw [Nat.card_congr (blockEquiv B).symm, Nat.card_eq_fintype_card]
  simp [Code, card_extension B] <;> ring

def blockPoints (B : Frame F K) (c : Code K) : Option (Dir F) ≃ ↥(block B c) where
  toFun
    | none => ⟨.inr c.1, rfl⟩
    | some i => ⟨.inl (.inl (i, value (Fintype.card F) c (B (coords i)))), rfl⟩
  invFun
    | ⟨.inr _, _⟩ => none
    | ⟨.inl (.inl (i, _)), _⟩ => some i
    | ⟨.inl (.inr _), h⟩ => False.elim h
  left_inv i := by cases i <;> rfl
  right_inv p := by
    rcases p with ⟨g | a, h⟩
    · rcases g with ⟨i, y⟩ | j
      · change y = value (Fintype.card F) c (B (coords i)) at h
        subst y
        rfl
      · exact False.elim h
    · change a = c.1 at h
      subst a
      rfl

abbrev Below (B : Frame F K) (H : Flats B) := {A : Atoms B // A.val ≤ H}

def belowEquiv (B : Frame F K) (H : Flats B) : ↥H.val ≃ Below B H :=
  Equiv.ofBijective
    (fun p => ⟨pointEquiv B p.val, Set.singleton_subset_iff.mpr p.property⟩) (by
      constructor
      · intro p r h
        exact Subtype.ext ((pointEquiv B).injective (congrArg Subtype.val h))
      · intro A
        obtain ⟨p, hp⟩ := (pointEquiv B).surjective A.val
        have hle := A.property
        rw [← hp] at hle
        have hm : p ∈ H.val := hle (show p ∈ (pointFlat B p).val from rfl)
        exact ⟨⟨p, hm⟩, Subtype.ext hp⟩)

theorem atomsBelowBlock_count (B : Frame F K) (c : Code K) :
    Nat.card (Below B (indexedBlock B c).val) = gaussian (Fintype.card F) 4 1 + 1 := by
  let e := (blockPoints B c).trans (belowEquiv B (indexedBlock B c).val)
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  simp [Dir, gaussian] <;> ring

/-- The contribution of the coalesced-block row to the `{1,4}` count. -/
theorem blockIncidence_count (B : Frame F K) :
    Nat.card (Σ H : BlockFlats B, Below B H.val) =
      Fintype.card F ^ 16 * (gaussian (Fintype.card F) 4 1 + 1) := by
  classical
  letI : Fintype (BlockFlats B) := Fintype.ofEquiv _ (blockEquiv B)
  letI (H : BlockFlats B) : Fintype (Below B H.val) :=
    Fintype.ofEquiv _ (belowEquiv B H.val)
  have hf (H : BlockFlats B) :
      Fintype.card (Below B H.val) = gaussian (Fintype.card F) 4 1 + 1 := by
    obtain ⟨c, hc⟩ := H.property
    have he : H.val = (indexedBlock B c).val := Subtype.ext hc
    calc
      Fintype.card (Below B H.val) = Nat.card (Below B H.val) := Nat.card_eq_fintype_card.symm
      _ = _ := by rw [he]; exact atomsBelowBlock_count B c
  have hb : Fintype.card (BlockFlats B) = Fintype.card F ^ 16 := by
    simpa only [Nat.card_eq_fintype_card] using blockFlat_count B
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [hf, hb, nsmul_eq_mul]

end

end CFHStageThree

#print axioms CFHStageThree.sameTag_agreement_bound
#print axioms CFHStageThree.block_injective
#print axioms CFHStageThree.point_isAtom
#print axioms CFHStageThree.rankOne_count
#print axioms CFHStageThree.blockFlat_count
#print axioms CFHStageThree.atomsBelowBlock_count
#print axioms CFHStageThree.blockIncidence_count
```

The file defines the intersection lattice and gives proofs for the rank-one count, the \(q^{16}\) distinct block flats, and their point incidences; the other hyperplane types and full flag table remain open, and I could not run Lean here.
