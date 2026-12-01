```lean
import Mathlib

namespace CFHStageThree

noncomputable section

open Module

/- The flat lattice is presented by generators under intersection. In particular,
   a flag count below is a cardinality of elements or incidences in a lattice,
   not a recursively specified number. -/

variable {P : Type*}

def hull (G : Set (Set P)) (s : Set P) : Set P :=
  {z | ∀ H ∈ G, s ⊆ H → z ∈ H}

abbrev Flats (G : Set (Set P)) :=
  {s : Set P // hull G s ⊆ s}

private theorem subHull (G : Set (Set P)) (s : Set P) : s ⊆ hull G s :=
  fun _ hz _ _ hs => hs hz

private theorem hullClosed (G : Set (Set P)) (s : Set P) :
    hull G (hull G s) ⊆ hull G s :=
  fun _ hz H hH hs => hz H hH (fun _ hy => hy H hH hs)

private theorem hull_le {G : Set (Set P)} {s t : Set P}
    (hst : s ⊆ t) (ht : hull G t ⊆ t) : hull G s ⊆ t :=
  fun _ hz => ht (fun H hH hsub => hz H hH (hst.trans hsub))

instance (G : Set (Set P)) : Lattice (Flats G) where
  __ := inferInstanceAs (PartialOrder {s : Set P // hull G s ⊆ s})
  sup X Y := ⟨hull G (X.1 ∪ Y.1), hullClosed _ _⟩
  le_sup_left X Y := fun _ hz => subHull G (X.1 ∪ Y.1) (Or.inl hz)
  le_sup_right X Y := fun _ hz => subHull G (X.1 ∪ Y.1) (Or.inr hz)
  sup_le X Y Z h k := hull_le (Set.union_subset h k) Z.2
  inf X Y := ⟨X.1 ∩ Y.1, fun _ hz =>
    ⟨hull_le (Set.inter_subset_left : X.1 ∩ Y.1 ⊆ X.1) X.2 hz,
     hull_le (Set.inter_subset_right : X.1 ∩ Y.1 ⊆ Y.1) Y.2 hz⟩⟩
  inf_le_left _ _ := fun _ hz => hz.1
  inf_le_right _ _ := fun _ hz => hz.2
  le_inf _ _ _ h k := fun _ hz => ⟨h hz, k hz⟩

instance (G : Set (Set P)) : OrderTop (Flats G) where
  top := ⟨Set.univ, Set.subset_univ _⟩
  le_top _ := Set.subset_univ _

instance (G : Set (Set P)) : OrderBot (Flats G) where
  bot := ⟨hull G ∅, hullClosed _ _⟩
  bot_le X := hull_le (Set.empty_subset _) X.2

private def ofGenerator {G : Set (Set P)} {H : Set P} (h : H ∈ G) : Flats G :=
  ⟨H, fun _ hz => hz H h (fun _ hy => hy)⟩

private theorem supporting_generator {G : Set (Set P)} (X : Flats G)
    (hx : X ≠ ⊤) : ∃ H ∈ G, X.1 ⊆ H := by
  classical
  by_contra hn
  apply hx
  apply Subtype.ext
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  intro z _
  exact X.2 (fun H hH hs => (hn ⟨H, hH, hs⟩).elim)

/- Chart i consists of vectors with last nonzero coordinate i, normalized
   to have coordinate 1 there. Thus we use projective points, not all the
   parallel nonzero vectors of the vector representation. -/

abbrev Chart (F : Type*) := Σ i : Fin 8, Fin i.val → F
abbrev Point (F K : Type*) := Chart F ⊕ K

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

def coord (p : Chart F) (j : Fin 8) : F :=
  if h : j.val < p.1.val then p.2 ⟨j.val, h⟩
  else if j = p.1 then 1 else 0

private theorem coord_ne_zero (p : Chart F) : coord p ≠ 0 := by
  intro h
  have hh := congrFun h p.1
  simpa [coord] using hh

private theorem ray_unique {p r : Chart F} {c : F}
    (h : c • coord p = coord r) : r = p := by
  rcases p with ⟨i, u⟩
  rcases r with ⟨j, v⟩
  have hc : c ≠ 0 := by
    intro hz
    exact coord_ne_zero (⟨j, v⟩ : Chart F) (by simpa [hz] using h.symm)
  have hij : i = j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hh : ¬ j.val < i.val := not_lt.mpr (show i.val ≤ j.val from hl.le)
      simpa [Pi.smul_apply, smul_eq_mul, coord, hh, Ne.symm hn] using congrFun h j
    · have hh : ¬ i.val < j.val := not_lt.mpr (show j.val ≤ i.val from hl.le)
      simpa [Pi.smul_apply, smul_eq_mul, coord, hh, hn, hc] using congrFun h i
  subst j
  have hc1 : c = 1 := by
    simpa [Pi.smul_apply, smul_eq_mul, coord] using congrFun h i
  have hv : coord (⟨i, u⟩ : Chart F) = coord ⟨i, v⟩ := by
    simpa [hc1] using h
  have huv : u = v := by
    funext k
    simpa [coord, k.isLt] using
      congrFun hv (⟨k.val, k.isLt.trans i.isLt⟩ : Fin 8)
  cases huv
  rfl

def ordinary (U : Submodule F (Fin 8 → F)) (s : Finset K) : Set (Point F K)
  | .inl p => coord p ∈ U
  | .inr k => k ∈ s

def freeSet (F : Type*) (s : Finset K) : Set (Point F K)
  | .inl _ => False
  | .inr k => k ∈ s

private theorem ordinary_bot (s : Finset K) :
    ordinary (⊥ : Submodule F (Fin 8 → F)) s = freeSet F s := by
  ext z
  cases z with
  | inl p =>
    change coord p ∈ (⊥ : Submodule F (Fin 8 → F)) ↔ False
    simp [coord_ne_zero]
  | inr k => rfl

private theorem free_subset_iff (s t : Finset K) :
    freeSet F s ⊆ freeSet F t ↔ s ⊆ t := by
  constructor
  · intro h k hk
    exact h (show (Sum.inr k : Point F K) ∈ freeSet F s from hk)
  · intro h z hz
    cases z with
    | inl p => exact (show False from hz).elim
    | inr k => exact h hz

/- F is the field of order q. The basis is the degree-four extension datum;
   its two copies identify the eight projective coordinates with K × K. -/

def block (b : Basis (Fin 4) F K) (a u v w : K) : Set (Point F K)
  | .inr k => k = a
  | .inl p =>
    let x := b.equivFun.symm (fun j : Fin 4 =>
      coord p ⟨j.val, j.isLt.trans (by decide : 4 < 8)⟩)
    let y := b.equivFun.symm (fun j : Fin 4 =>
      coord p ⟨j.val + 4, by have := j.isLt; omega⟩)
    let q := Fintype.card F
    y = u * x + v * x ^ q + w * x ^ (q ^ 2) + a * x ^ (q ^ 3)

def generators (b : Basis (Fin 4) F K) : Set (Set (Point F K)) :=
  {H | (∃ (U : Submodule F (Fin 8 → F)) (s : Finset K),
          H = ordinary U s ∧
            (finrank F U + s.card ≤ 3 ∨
              (finrank F U + s.card = 4 ∧
                ∀ a u v w : K, ¬ (ordinary U s ⊆ block b a u v w)))) ∨
       ∃ a u v w : K, H = block b a u v w}

abbrev Geometry (b : Basis (Fin 4) F K) := Flats (generators b)

variable (b : Basis (Fin 4) F K)

private theorem not_in_block {s : Finset K} (hs : 2 ≤ s.card) (a u v w : K) :
    ¬ (freeSet F s ⊆ block b a u v w) := by
  classical
  intro h
  have sub : s ⊆ ({a} : Finset K) := by
    intro k hk
    exact Finset.mem_singleton.mpr
      (h (show (Sum.inr k : Point F K) ∈ freeSet F s from hk))
  have hn := Finset.card_le_card sub
  rw [Finset.card_singleton] at hn
  omega

private theorem free_gen (s : Finset K) (hs : s.card ≤ 4) :
    freeSet F s ∈ generators b := by
  refine Or.inl ⟨⊥, s, (ordinary_bot s).symm, ?_⟩
  by_cases h : s.card ≤ 3
  · exact Or.inl (by simpa using h)
  · refine Or.inr ⟨by simpa using (show s.card = 4 by omega), ?_⟩
    rw [ordinary_bot]
    exact not_in_block b (by omega)

def freeFlat (s : Finset K) (hs : s.card ≤ 4) : Geometry b :=
  ofGenerator (free_gen b s hs)

private theorem bottom_val : (⊥ : Geometry b).1 = ∅ := by
  have he : freeSet F (∅ : Finset K) = ∅ := by
    ext z
    cases z with
    | inl p => rfl
    | inr k => change k ∈ (∅ : Finset K) ↔ False; simp
  have hg : (∅ : Set (Point F K)) ∈ generators b :=
    he ▸ free_gen b ∅ (by simp)
  exact Set.Subset.antisymm
    (fun _ hz => hz ∅ hg (fun _ h => h)) (Set.empty_subset _)

private theorem singleton_gen (z : Point F K) : {z} ∈ generators b := by
  classical
  cases z with
  | inr k =>
    have he : ({Sum.inr k} : Set (Point F K)) = freeSet F {k} := by
      ext y
      cases y with
      | inl p => change (Sum.inl p : Point F K) = Sum.inr k ↔ False; simp
      | inr j => change (Sum.inr j : Point F K) = Sum.inr k ↔ j ∈ ({k} : Finset K); simp
    rw [he]
    exact free_gen b _ (by simp)
  | inl p =>
    let U := Submodule.span F ({coord p} : Set (Fin 8 → F))
    have hd : finrank F U = 1 := by
      dsimp only [U]
      have hn := coord_ne_zero p
      first
      | exact finrank_span_singleton hn
      | exact finrank_span_singleton F hn
      | exact?
    refine Or.inl ⟨U, ∅, ?_, Or.inl (by simp [hd])⟩
    ext y
    cases y with
    | inr k => change (Sum.inr k : Point F K) = Sum.inl p ↔ k ∈ (∅ : Finset K); simp
    | inl r =>
      change (Sum.inl r : Point F K) = Sum.inl p ↔
        coord r ∈ Submodule.span F {coord p}
      rw [Submodule.mem_span_singleton]
      constructor
      · intro he
        cases Sum.inl.inj he
        exact ⟨1, one_smul _ _⟩
      · rintro ⟨c, hc⟩
        exact congrArg Sum.inl (ray_unique hc)

def pointFlat (p : Point F K) : Geometry b := ofGenerator (singleton_gen b p)

private theorem point_atom (p : Point F K) : IsAtom (pointFlat b p) := by
  constructor
  · intro he
    have hh : ({p} : Set (Point F K)) = ∅ :=
      (congrArg (fun X : Geometry b => X.1) he).trans (bottom_val b)
    exact Set.singleton_ne_empty p hh
  · intro Y hY
    apply Subtype.ext
    rw [bottom_val b]
    refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    intro z hz
    have hzp : z = p := hY.le hz
    subst z
    apply False.elim
    apply hY.not_ge
    intro w hw
    have hwp : w = p := hw
    simpa only [hwp] using hz

abbrev Atoms (b : Basis (Fin 4) F K) := {X : Geometry b // IsAtom X}

def pointEquiv : Point F K ≃ Atoms b := by
  let f : Point F K → Atoms b := fun p => ⟨pointFlat b p, point_atom b p⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p r h
    have he : ({p} : Set (Point F K)) = {r} :=
      congrArg (fun A : Atoms b => A.1.1) h
    have hp : p ∈ ({p} : Set (Point F K)) := rfl
    exact (show p ∈ ({r} : Set (Point F K)) from he ▸ hp)
  · intro A
    have hn : A.1.1 ≠ ∅ := by
      intro he
      exact A.2.1 (Subtype.ext (he.trans (bottom_val b).symm))
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hn
    have hle : pointFlat b p ≤ A.1 := by
      intro z hz
      have hzp : z = p := hz
      simpa only [hzp] using hp
    refine ⟨p, Subtype.ext ?_⟩
    change pointFlat b p = A.1
    by_contra he
    have hl := lt_of_le_of_ne hle he
    have hb : pointFlat b p = ⊥ := by
      first | exact A.2.2 _ hl | exact A.2.2 hl
    exact (point_atom b p).1 hb

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else 0
  | _ + 1, 0 => 1
  | d + 1, i + 1 => gaussian q d i + q ^ (i + 1) * gaussian q d (i + 1)

private theorem extension_card [Fintype K] :
    Fintype.card K = Fintype.card F ^ 4 := by
  simpa [Fintype.card_fun] using Fintype.card_congr b.equivFun.toEquiv

theorem flag_one_count [Fintype K] :
    Nat.card (Atoms b) = gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  classical
  calc
    Nat.card (Atoms b) = Nat.card (Point F K) := Nat.card_congr (pointEquiv b).symm
    _ = (∑ i : Fin 8, Fintype.card F ^ i.val) + Fintype.card F ^ 4 := by
      rw [Nat.card_eq_fintype_card]
      simp [Point, Chart, Fintype.card_sigma, Fintype.card_fun, extension_card b]
    _ = _ := by norm_num [Fin.sum_univ_succ, gaussian] <;> ring

/- Four auxiliary points force the entire proper flat: an ordinary generator
   containing them has no geometric dimension left, and a block has only one
   auxiliary point. This also rules out extra flats introduced by intersection. -/

private theorem rigid_four {s : Finset K} (hs : s.card = 4) {X : Geometry b}
    (hx : X ≠ ⊤) (hsub : freeSet F s ⊆ X.1) : X.1 = freeSet F s := by
  obtain ⟨H, hg, hXH⟩ := supporting_generator X hx
  have hH := hsub.trans hXH
  rcases hg with ⟨U, t, rfl, hr⟩ | ⟨a, u, v, w, rfl⟩
  · have hst : s ⊆ t := by
      intro k hk
      exact hH (show (Sum.inr k : Point F K) ∈ freeSet F s from hk)
    have hc := Finset.card_le_card hst
    have hbound : finrank F U + t.card ≤ 4 := by
      rcases hr with h | ⟨h, _⟩ <;> omega
    have ht : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
    have hz : finrank F U = 0 := by omega
    have hu : U = ⊥ := by
      first
      | exact Submodule.finrank_eq_zero.mp hz
      | exact (Submodule.eq_of_le_of_finrank_eq bot_le (by simpa using hz.symm)).symm
      | exact?
    rw [hu, ordinary_bot, ← ht] at hXH
    exact Set.Subset.antisymm hXH hsub
  · exact (not_in_block b (by omega : 2 ≤ s.card) a u v w hH).elim

theorem free_four_isCoatom (s : Finset K) (hs : s.card = 4) :
    IsCoatom (freeFlat b s hs.le) := by
  constructor
  · intro he
    let p : Chart F := ⟨0, fun _ => 0⟩
    have hz : (Sum.inl p : Point F K) ∈ (⊤ : Geometry b).1 := Set.mem_univ _
    rw [← he] at hz
    exact hz
  · intro Y hY
    by_contra hy
    exact hY.ne (Subtype.ext (rigid_four b hs hy hY.le).symm)

/-- The entire lower interval is Boolean, including when `s` has four points. -/
def booleanInterval (s : Finset K) (hs : s.card ≤ 4) :
    Set.Iic s ≃o Set.Iic (freeFlat b s hs) := by
  classical
  exact
    { toFun := fun t =>
        ⟨freeFlat b t.1 ((Finset.card_le_card t.2).trans hs),
          (free_subset_iff t.1 s).2 t.2⟩
      invFun := fun X =>
        ⟨s.filter (fun k => Sum.inr k ∈ X.1.1), Finset.filter_subset _ _⟩
      left_inv := by
        intro t
        apply Subtype.ext
        apply Finset.ext
        intro k
        change k ∈ s.filter (fun j => Sum.inr j ∈ freeSet F t.1) ↔ k ∈ t.1
        rw [Finset.mem_filter]
        exact ⟨And.right, fun hk => ⟨t.2 hk, hk⟩⟩
      right_inv := by
        intro X
        apply Subtype.ext
        apply Subtype.ext
        ext z
        cases z with
        | inl p =>
          change False ↔ Sum.inl p ∈ X.1.1
          exact ⟨False.elim, fun hz => X.2 hz⟩
        | inr k =>
          change k ∈ s.filter (fun j => Sum.inr j ∈ X.1.1) ↔ Sum.inr k ∈ X.1.1
          rw [Finset.mem_filter]
          exact ⟨And.right, fun hk => ⟨X.2 hk, hk⟩⟩
      map_rel_iff' := by
        intro t u
        exact free_subset_iff (F := F) t.1 u.1 }

variable [Fintype K]

abbrev FourSets (K : Type*) [Fintype K] :=
  ↥((Finset.univ : Finset K).powersetCard 4)

private theorem fourSize (s : FourSets K) : s.1.card = 4 :=
  (Finset.mem_powersetCard.mp s.2).2

abbrev FourAux (b : Basis (Fin 4) F K) :=
  {X : Geometry b // IsCoatom X ∧ ∃ s : FourSets K, freeSet F s.1 ⊆ X.1}

def fourEquiv : FourSets K ≃ FourAux b := by
  let f : FourSets K → FourAux b := fun s =>
    ⟨freeFlat b s.1 (fourSize s).le, free_four_isCoatom b s.1 (fourSize s),
      s, fun _ hz => hz⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t h
    have he : freeSet F s.1 = freeSet F t.1 :=
      congrArg (fun X : FourAux b => X.1.1) h
    apply Subtype.ext
    exact le_antisymm ((free_subset_iff _ _).1 he.le) ((free_subset_iff _ _).1 he.symm.le)
  · intro X
    obtain ⟨s, hs⟩ := X.2.2
    refine ⟨s, Subtype.ext (Subtype.ext ?_)⟩
    exact (rigid_four b (fourSize s) X.2.1.1 hs).symm

theorem four_aux_hyperplane_count :
    Nat.card (FourAux b) = (Fintype.card F ^ 4).choose 4 := by
  classical
  rw [Nat.card_congr (fourEquiv b).symm, Nat.card_eq_fintype_card]
  simp [FourSets, Finset.card_powersetCard, extension_card b]

/-- Point-hyperplane incidences contributing to the `(0,4)` row. -/
theorem four_aux_incidence_count :
    Nat.card (Σ H : FourAux b, {z : Point F K // z ∈ H.1.1}) =
      (Fintype.card F ^ 4).choose 4 * 4 := by
  classical
  letI : Fintype (FourAux b) := Fintype.ofEquiv (FourSets K) (fourEquiv b)
  have fiber (H : FourAux b) : Fintype.card {z : Point F K // z ∈ H.1.1} = 4 := by
    obtain ⟨s, hs⟩ := H.2.2
    have he := rigid_four b (fourSize s) H.2.1.1 hs
    let f : ↥s.1 → {z : Point F K // z ∈ H.1.1} := fun k =>
      ⟨Sum.inr k.1, hs (show (Sum.inr k.1 : Point F K) ∈ freeSet F s.1 from k.2)⟩
    have hf : Function.Bijective f := by
      constructor
      · intro j k h
        exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
      · rintro ⟨z, hz⟩
        have hfree := he.le hz
        cases z with
        | inl p => exact (show False from hfree).elim
        | inr k => exact ⟨⟨k, hfree⟩, rfl⟩
    calc
      _ = Fintype.card ↥s.1 := (Fintype.card_congr (Equiv.ofBijective f hf)).symm
      _ = 4 := by simpa using fourSize s
  calc
    _ = ∑ H : FourAux b, Fintype.card {z : Point F K // z ∈ H.1.1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = Nat.card (FourAux b) * 4 := by simp [fiber, Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ = _ := by rw [four_aux_hyperplane_count b]

end

end CFHStageThree

#print axioms CFHStageThree.pointEquiv
#print axioms CFHStageThree.flag_one_count
#print axioms CFHStageThree.free_four_isCoatom
#print axioms CFHStageThree.booleanInterval
#print axioms CFHStageThree.fourEquiv
#print axioms CFHStageThree.four_aux_hyperplane_count
#print axioms CFHStageThree.four_aux_incidence_count
```

For the intersection-generated flat lattice, the file proves the full rank-one flag count and the Boolean \((0,4)\) hyperplane row, including its point incidences; the other hyperplane types and their flag counts remain open here.
