```lean
import Mathlib

namespace CFHStageThree

noncomputable section

open Module

variable {P : Type*}

/- Present the lattice by intersections of the ordinary low-rank flats,
   the surviving ordinary hyperplanes, and the coalesced blocks. -/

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

instance (G : Set (Set P)) : Lattice (Flats G) := by
  let joinF (X Y : Flats G) : Flats G :=
    ⟨hull G (X.1 ∪ Y.1), hullClosed _ _⟩
  let meetF (X Y : Flats G) : Flats G :=
    ⟨X.1 ∩ Y.1, fun _ hz =>
      ⟨hull_le (Set.inter_subset_left : X.1 ∩ Y.1 ⊆ X.1) X.2 hz,
       hull_le (Set.inter_subset_right : X.1 ∩ Y.1 ⊆ Y.1) Y.2 hz⟩⟩
  first
  | refine { (inferInstance : PartialOrder (Flats G)) with
      max := joinF, min := meetF,
      le_sup_left := ?_, le_sup_right := ?_, sup_le := ?_,
      inf_le_left := ?_, inf_le_right := ?_, le_inf := ?_ }
  | refine { (inferInstance : PartialOrder (Flats G)) with
      sup := joinF, inf := meetF,
      le_sup_left := ?_, le_sup_right := ?_, sup_le := ?_,
      inf_le_left := ?_, inf_le_right := ?_, le_inf := ?_ }
  · exact fun X Y _ hz => subHull G (X.1 ∪ Y.1) (Or.inl hz)
  · exact fun X Y _ hz => subHull G (X.1 ∪ Y.1) (Or.inr hz)
  · exact fun _ _ Z h k => hull_le (Set.union_subset h k) Z.2
  · exact fun _ _ _ hz => hz.1
  · exact fun _ _ _ hz => hz.2
  · exact fun _ _ _ h k _ hz => ⟨h hz, k hz⟩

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

def BooleanBelow {G : Set (Set P)} (X : Flats G) : Prop :=
  ∀ T : Set P, T ⊆ X.1 → hull G T ⊆ T

def booleanInterval {G : Set (Set P)} (X : Flats G) (h : BooleanBelow X) :
    Set.Iic X.1 ≃o Set.Iic X where
  toFun T := ⟨⟨T.1, h T.1 T.2⟩, T.2⟩
  invFun Y := ⟨Y.1.1, Y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro T U; rfl

/- `FlagIn` chooses actual closed point sets, largest selected rank first.
   In a Boolean lower interval the rank of each such set is its cardinality.
   Strictly decreasing rank lists therefore count strict flags. -/

abbrev ClosedStep (G : Set (Set P)) (s : Finset P) (r : ℕ) :=
  {t : ↥(s.powersetCard r) // hull G (↑t.1 : Set P) ⊆ (↑t.1 : Set P)}

def FlagIn (G : Set (Set P)) : Finset P → List ℕ → Type _
  | _, [] => PUnit
  | s, r :: rs => Σ t : ClosedStep G s r, FlagIn G t.1.1 rs

def chooseFlags : ℕ → List ℕ → ℕ
  | _, [] => 1
  | n, r :: rs => n.choose r * chooseFlags r rs

private instance flagFinite (G : Set (Set P)) (s : Finset P) (rs : List ℕ) :
    Finite (FlagIn G s rs) := by
  induction rs generalizing s with
  | nil => change Finite PUnit; infer_instance
  | cons r rs ih =>
    change Finite (Σ t : ClosedStep G s r, FlagIn G t.1.1 rs)
    letI (t : ClosedStep G s r) : Finite (FlagIn G t.1.1 rs) := ih t.1.1
    infer_instance

private theorem uniformSigmaCard {A : Type*} [Finite A] {B : A → Type*}
    [∀ a, Finite (B a)] {n : ℕ} (h : ∀ a, Nat.card (B a) = n) :
    Nat.card (Σ a, B a) = Nat.card A * n := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI (a : A) : Fintype (B a) := Fintype.ofFinite (B a)
  have hh (a : A) : Fintype.card (B a) = n := by
    simpa only [Nat.card_eq_fintype_card] using h a
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma, hh]

private def AllClosed (G : Set (Set P)) (s : Finset P) : Prop :=
  ∀ t : Finset P, t ⊆ s → hull G (↑t : Set P) ⊆ (↑t : Set P)

private theorem stepCard {G : Set (Set P)} {s : Finset P}
    (hs : AllClosed G s) (r : ℕ) :
    Nat.card (ClosedStep G s r) = s.card.choose r := by
  classical
  let e : ClosedStep G s r ≃ ↥(s.powersetCard r) :=
    { toFun := Subtype.val
      invFun := fun t => ⟨t, hs t.1 (Finset.mem_powersetCard.mp t.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

private theorem boolean_flags {G : Set (Set P)} (s : Finset P) (rs : List ℕ)
    (hs : AllClosed G s) : Nat.card (FlagIn G s rs) = chooseFlags s.card rs := by
  induction rs generalizing s with
  | nil => simp [FlagIn, chooseFlags, Nat.card_eq_fintype_card]
  | cons r rs ih =>
    change Nat.card (Σ t : ClosedStep G s r, FlagIn G t.1.1 rs) =
      s.card.choose r * chooseFlags r rs
    calc
      _ = Nat.card (ClosedStep G s r) * chooseFlags r rs := by
        apply uniformSigmaCard
        intro t
        have ht := Finset.mem_powersetCard.mp t.1.2
        have hc : AllClosed G t.1.1 := fun u hu => hs u (hu.trans ht.1)
        simpa only [ht.2] using ih t.1.1 hc
      _ = _ := by rw [stepCard hs r]

def members [Fintype P] {G : Set (Set P)} (X : Flats G) : Finset P := by
  classical
  exact X.1.toFinset

private theorem coe_members [Fintype P] {G : Set (Set P)} (X : Flats G) :
    (↑(members X) : Set P) = X.1 := by
  classical
  simp [members]

theorem count_boolean_interval [Fintype P] {G : Set (Set P)}
    (X : Flats G) (hX : BooleanBelow X) (rs : List ℕ) :
    Nat.card (FlagIn G (members X) rs) = chooseFlags (Nat.card X.1) rs := by
  classical
  have hn : (members X).card = Nat.card X.1 := by
    rw [← coe_members X]
    simp [Nat.card_eq_fintype_card]
  rw [← hn]
  apply boolean_flags
  intro t ht
  exact hX _ (by rw [← coe_members X]; exact ht)

/- A chart representative has last nonzero coordinate equal to one. The
   basis of K over F supplies the two four-coordinate halves of the graph. -/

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
  have hv : coord (⟨i, u⟩ : Chart F) = coord ⟨i, v⟩ := by simpa [hc1] using h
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

def mixedSet (p : Chart F) (s : Finset K) : Set (Point F K)
  | .inl r => r = p
  | .inr k => k ∈ s

private def line (p : Chart F) : Submodule F (Fin 8 → F) :=
  Submodule.span F {coord p}

private theorem line_dim (p : Chart F) : finrank F (line p) = 1 :=
  finrank_span_singleton (coord_ne_zero p)

private theorem ordinary_bot (s : Finset K) :
    ordinary (⊥ : Submodule F (Fin 8 → F)) s = freeSet F s := by
  ext z
  cases z with
  | inl p =>
    change coord p ∈ (⊥ : Submodule F (Fin 8 → F)) ↔ False
    simp [coord_ne_zero]
  | inr k => rfl

private theorem ordinary_line (p : Chart F) (s : Finset K) :
    ordinary (line p) s = mixedSet p s := by
  ext z
  cases z with
  | inr k => rfl
  | inl r =>
    change coord r ∈ Submodule.span F {coord p} ↔ r = p
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨_, h⟩ => ray_unique h, fun h => ⟨1, by rw [h, one_smul]⟩⟩

private theorem free_sub_mixed (p : Chart F) (s : Finset K) :
    freeSet F s ⊆ mixedSet p s := by
  intro z hz
  cases z with
  | inl r => exact (show False from hz).elim
  | inr k => exact hz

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

private theorem mixed_gen (p : Chart F) (s : Finset K) (hs : s.card ≤ 3) :
    mixedSet p s ∈ generators b := by
  refine Or.inl ⟨line p, s, (ordinary_line p s).symm, ?_⟩
  rw [line_dim p]
  by_cases h : s.card ≤ 2
  · exact Or.inl (by omega)
  · refine Or.inr ⟨by omega, ?_⟩
    rw [ordinary_line]
    intro a u v w hsub
    exact not_in_block b (by omega : 2 ≤ s.card) a u v w
      ((free_sub_mixed p s).trans hsub)

def freeFlat (s : Finset K) (hs : s.card ≤ 4) : Geometry b :=
  ofGenerator (free_gen b s hs)

def mixedFlat (p : Chart F) (s : Finset K) (hs : s.card ≤ 3) : Geometry b :=
  ofGenerator (mixed_gen b p s hs)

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
    have he : ({Sum.inl p} : Set (Point F K)) = mixedSet p (∅ : Finset K) := by
      ext y
      cases y with
      | inl r => change (Sum.inl r : Point F K) = Sum.inl p ↔ r = p; simp
      | inr k => change (Sum.inr k : Point F K) = Sum.inl p ↔ k ∈ (∅ : Finset K); simp
    rw [he]
    exact mixed_gen b _ _ (by simp)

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
    exact (point_atom b p).1 (A.2.2 _ (lt_of_le_of_ne hle he))

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else 0
  | _ + 1, 0 => 1
  | d + 1, i + 1 => gaussian q d i + q ^ (i + 1) * gaussian q d (i + 1)

private theorem extension_card (basis : Basis (Fin 4) F K) [Fintype K] :
    Fintype.card K = Fintype.card F ^ 4 := by
  simpa [Fintype.card_fun] using Fintype.card_congr basis.equivFun.toEquiv

private theorem chart_card :
    Fintype.card (Chart F) = gaussian (Fintype.card F) 8 1 := by
  classical
  calc
    _ = ∑ i : Fin 8, Fintype.card F ^ i.val := by
      simp [Chart, Fintype.card_sigma, Fintype.card_fun]
    _ = _ := by norm_num [Fin.sum_univ_succ, gaussian] <;> ring

theorem flag_one_count [Fintype K] :
    Nat.card (Atoms b) = gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  classical
  calc
    _ = Nat.card (Point F K) := Nat.card_congr (pointEquiv b).symm
    _ = Fintype.card (Chart F) + Fintype.card K := by
      simp [Point, Nat.card_eq_fintype_card]
    _ = _ := by rw [chart_card, extension_card b]

/- A proper flat is supported by a generator. Three auxiliary points and
   one geometric point exhaust its rank budget, as do four auxiliary points.
   Neither configuration can be supported by a coalesced block. -/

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
    have hu : U = ⊥ := Submodule.finrank_eq_zero.mp hz
    rw [hu, ordinary_bot, ← ht] at hXH
    exact Set.Subset.antisymm hXH hsub
  · exact (not_in_block b (by omega : 2 ≤ s.card) a u v w hH).elim

private theorem rigid_three {s : Finset K} (p : Chart F) (hs : s.card = 3)
    {X : Geometry b} (hx : X ≠ ⊤) (hsub : mixedSet p s ⊆ X.1) :
    X.1 = mixedSet p s := by
  obtain ⟨H, hg, hXH⟩ := supporting_generator X hx
  have hH := hsub.trans hXH
  rcases hg with ⟨U, t, rfl, hr⟩ | ⟨a, u, v, w, rfl⟩
  · have hst : s ⊆ t := by
      intro k hk
      exact hH (show (Sum.inr k : Point F K) ∈ mixedSet p s from hk)
    have hp : coord p ∈ U :=
      hH (show (Sum.inl p : Point F K) ∈ mixedSet p s from rfl)
    have hl : line p ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp)
    have hc := Finset.card_le_card hst
    have hd := Submodule.finrank_mono hl
    have h1 := line_dim p
    have hbound : finrank F U + t.card ≤ 4 := by
      rcases hr with h | ⟨h, _⟩ <;> omega
    have ht : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
    have he : finrank F (line p) = finrank F U := by omega
    have hu : line p = U := Submodule.eq_of_le_of_finrank_eq hl he
    rw [← hu, ordinary_line, ← ht] at hXH
    exact Set.Subset.antisymm hXH hsub
  · exact (not_in_block b (by omega : 2 ≤ s.card) a u v w
      ((free_sub_mixed p s).trans hH)).elim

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

theorem mixed_three_isCoatom (p : Chart F) (s : Finset K) (hs : s.card = 3) :
    IsCoatom (mixedFlat b p s hs.le) := by
  constructor
  · intro he
    have hall (r : Chart F) : r = p := by
      have hz : (Sum.inl r : Point F K) ∈ (⊤ : Geometry b).1 := Set.mem_univ _
      rw [← he] at hz
      exact hz
    let p₀ : Chart F := ⟨0, fun _ => 0⟩
    let p₁ : Chart F := ⟨1, fun _ => 0⟩
    have h01 : (0 : Fin 8) = 1 :=
      congrArg (fun z : Chart F => z.1) ((hall p₀).trans (hall p₁).symm)
    exact (by decide : (0 : Fin 8) ≠ 1) h01
  · intro Y hY
    by_contra hy
    exact hY.ne (Subtype.ext (rigid_three b p hs hy hY.le).symm)

private theorem free_closed (s : Finset K) (hs : s.card ≤ 4)
    (T : Set (Point F K)) (hT : T ⊆ freeSet F s) : hull (generators b) T ⊆ T := by
  classical
  let t := s.filter (fun k => Sum.inr k ∈ T)
  have ht : t ⊆ s := Finset.filter_subset _ _
  have he : T = freeSet F t := by
    ext z
    cases z with
    | inl r => exact ⟨fun h => hT h, False.elim⟩
    | inr k =>
      change Sum.inr k ∈ T ↔ k ∈ s.filter _
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨hT h, h⟩, And.right⟩
  rw [he]
  exact (freeFlat b t ((Finset.card_le_card ht).trans hs)).2

private theorem mixed_closed (p : Chart F) (s : Finset K) (hs : s.card ≤ 3)
    (T : Set (Point F K)) (hT : T ⊆ mixedSet p s) : hull (generators b) T ⊆ T := by
  classical
  by_cases hp : Sum.inl p ∈ T
  · let t := s.filter (fun k => Sum.inr k ∈ T)
    have ht : t ⊆ s := Finset.filter_subset _ _
    have he : T = mixedSet p t := by
      ext z
      cases z with
      | inl r =>
        change Sum.inl r ∈ T ↔ r = p
        constructor
        · intro hz; exact hT hz
        · rintro rfl; exact hp
      | inr k =>
        change Sum.inr k ∈ T ↔ k ∈ s.filter _
        rw [Finset.mem_filter]
        exact ⟨fun h => ⟨hT h, h⟩, And.right⟩
    rw [he]
    exact (mixedFlat b p t ((Finset.card_le_card ht).trans hs)).2
  · apply free_closed b s (by omega) T
    intro z hz
    cases z with
    | inr k => exact hT hz
    | inl r =>
      have hr : r = p := hT hz
      exact (hp (hr ▸ hz)).elim

theorem free_boolean (s : Finset K) (hs : s.card ≤ 4) :
    BooleanBelow (freeFlat b s hs) :=
  free_closed b s hs

theorem mixed_boolean (p : Chart F) (s : Finset K) (hs : s.card ≤ 3) :
    BooleanBelow (mixedFlat b p s hs) :=
  mixed_closed b p s hs

private def freePoints (s : Finset K) : ↥s ≃ ↥(freeSet F s) where
  toFun k := ⟨Sum.inr k.1, k.2⟩
  invFun
    | ⟨.inl _, h⟩ => False.elim h
    | ⟨.inr k, h⟩ => ⟨k, h⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨z, h⟩
    cases z with
    | inl r => exact (show False from h).elim
    | inr k => rfl

private def mixedPoints (p : Chart F) (s : Finset K) :
    Option ↥s ≃ ↥(mixedSet p s) where
  toFun
    | none => ⟨Sum.inl p, rfl⟩
    | some k => ⟨Sum.inr k.1, k.2⟩
  invFun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr k, h⟩ => some ⟨k, h⟩
  left_inv := by intro k; cases k <;> rfl
  right_inv := by
    rintro ⟨z, h⟩
    cases z with
    | inl r =>
      have hr : r = p := h
      subst r
      rfl
    | inr k => rfl

private theorem free_card (s : Finset K) : Nat.card ↥(freeSet F s) = s.card := by
  classical
  rw [Nat.card_congr (freePoints (F := F) s).symm]
  simp [Nat.card_eq_fintype_card]

private theorem mixed_card (p : Chart F) (s : Finset K) :
    Nat.card ↥(mixedSet p s) = s.card + 1 := by
  classical
  rw [Nat.card_congr (mixedPoints p s).symm]
  simp [Nat.card_eq_fintype_card]

variable [Fintype K]

abbrev SizedSets (K : Type*) [Fintype K] (n : ℕ) :=
  ↥((Finset.univ : Finset K).powersetCard n)

private theorem sized {n : ℕ} (s : SizedSets K n) : s.1.card = n :=
  (Finset.mem_powersetCard.mp s.2).2

abbrev FourAux (b : Basis (Fin 4) F K) :=
  {X : Geometry b // IsCoatom X ∧ ∃ s : SizedSets K 4, freeSet F s.1 ⊆ X.1}

abbrev ThreeMixed (b : Basis (Fin 4) F K) :=
  {X : Geometry b // IsCoatom X ∧
    ∃ (p : Chart F) (s : SizedSets K 3), mixedSet p s.1 ⊆ X.1}

def fourEquiv : SizedSets K 4 ≃ FourAux b := by
  let f : SizedSets K 4 → FourAux b := fun s =>
    ⟨freeFlat b s.1 (sized s).le, free_four_isCoatom b s.1 (sized s),
      s, fun _ hz => hz⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t h
    have he : freeSet F s.1 = freeSet F t.1 :=
      congrArg (fun H : FourAux b => H.1.1) h
    apply Subtype.ext
    apply Finset.ext
    intro k
    exact Set.ext_iff.mp he (Sum.inr k)
  · intro H
    obtain ⟨s, hs⟩ := H.2.2
    exact ⟨s, Subtype.ext (Subtype.ext (rigid_four b (sized s) H.2.1.1 hs).symm)⟩

def threeEquiv : (Chart F × SizedSets K 3) ≃ ThreeMixed b := by
  let f : (Chart F × SizedSets K 3) → ThreeMixed b := fun x =>
    ⟨mixedFlat b x.1 x.2.1 (sized x.2).le,
      mixed_three_isCoatom b x.1 x.2.1 (sized x.2), x.1, x.2, fun _ hz => hz⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have he : mixedSet x.1 x.2.1 = mixedSet y.1 y.2.1 :=
      congrArg (fun H : ThreeMixed b => H.1.1) h
    have hp : x.1 = y.1 :=
      he.le (show (Sum.inl x.1 : Point F K) ∈ mixedSet x.1 x.2.1 from rfl)
    apply Prod.ext hp
    apply Subtype.ext
    apply Finset.ext
    intro k
    exact Set.ext_iff.mp he (Sum.inr k)
  · intro H
    obtain ⟨p, s, hs⟩ := H.2.2
    exact ⟨(p, s), Subtype.ext (Subtype.ext (rigid_three b p (sized s) H.2.1.1 hs).symm)⟩

theorem four_aux_hyperplane_count :
    Nat.card (FourAux b) = (Fintype.card F ^ 4).choose 4 := by
  classical
  rw [Nat.card_congr (fourEquiv b).symm, Nat.card_eq_fintype_card]
  simp [SizedSets, extension_card b]

theorem three_mixed_hyperplane_count :
    Nat.card (ThreeMixed b) =
      gaussian (Fintype.card F) 8 1 * (Fintype.card F ^ 4).choose 3 := by
  classical
  rw [Nat.card_congr (threeEquiv b).symm, Nat.card_eq_fintype_card,
    Fintype.card_prod, chart_card]
  simp [SizedSets, extension_card b]

theorem four_aux_flag_count (rs : List ℕ) :
    Nat.card (Σ H : FourAux b, FlagIn (generators b) (members H.1) rs) =
      (Fintype.card F ^ 4).choose 4 * chooseFlags 4 rs := by
  classical
  letI : Fintype (FourAux b) := Fintype.ofEquiv (SizedSets K 4) (fourEquiv b)
  calc
    _ = Nat.card (FourAux b) * chooseFlags 4 rs := by
      apply uniformSigmaCard
      intro H
      obtain ⟨s, hs⟩ := H.2.2
      have he := rigid_four b (sized s) H.2.1.1 hs
      have hc : BooleanBelow H.1 := by
        intro T hT
        rw [he] at hT
        exact free_closed b s.1 (sized s).le T hT
      rw [count_boolean_interval H.1 hc rs, he, free_card, sized s]
    _ = _ := by rw [four_aux_hyperplane_count b]

theorem three_mixed_flag_count (rs : List ℕ) :
    Nat.card (Σ H : ThreeMixed b, FlagIn (generators b) (members H.1) rs) =
      (gaussian (Fintype.card F) 8 1 * (Fintype.card F ^ 4).choose 3) *
        chooseFlags 4 rs := by
  classical
  letI : Fintype (ThreeMixed b) :=
    Fintype.ofEquiv (Chart F × SizedSets K 3) (threeEquiv b)
  calc
    _ = Nat.card (ThreeMixed b) * chooseFlags 4 rs := by
      apply uniformSigmaCard
      intro H
      obtain ⟨p, s, hs⟩ := H.2.2
      have he := rigid_three b p (sized s) H.2.1.1 hs
      have hc : BooleanBelow H.1 := by
        intro T hT
        rw [he] at hT
        exact mixed_closed b p s.1 (sized s).le T hT
      rw [count_boolean_interval H.1 hc rs, he, mixed_card, sized s]
    _ = _ := by rw [three_mixed_hyperplane_count b]

end

end CFHStageThree

#print axioms CFHStageThree.booleanInterval
#print axioms CFHStageThree.count_boolean_interval
#print axioms CFHStageThree.pointEquiv
#print axioms CFHStageThree.flag_one_count
#print axioms CFHStageThree.free_four_isCoatom
#print axioms CFHStageThree.mixed_three_isCoatom
#print axioms CFHStageThree.free_boolean
#print axioms CFHStageThree.mixed_boolean
#print axioms CFHStageThree.fourEquiv
#print axioms CFHStageThree.threeEquiv
#print axioms CFHStageThree.four_aux_hyperplane_count
#print axioms CFHStageThree.three_mixed_hyperplane_count
#print axioms CFHStageThree.four_aux_flag_count
#print axioms CFHStageThree.three_mixed_flag_count
```

For the lattice generated by the published flat presentation, the file proves the rank-one flag count and all flag contributions from the `(0,4)` and `(1,3)` hyperplane rows; it does not establish the remaining rows or the matroid exchange axiom.
