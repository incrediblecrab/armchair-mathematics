```lean
import Mathlib

noncomputable section

namespace CFHStage3

/- A lattice specified by generating flats: its elements are intersections
   of generators, including the empty intersection. -/
namespace Intersections

variable {D : Type*} [CompleteLattice D]

def hull (G : Set D) (x : D) : D :=
  sInf {z : D | z ∈ G ∧ x ≤ z}

private theorem extensive (G : Set D) (x : D) : x ≤ hull G x :=
  le_sInf fun _ hz => hz.2

private theorem below {G : Set D} {x z : D} (hz : z ∈ G) (h : x ≤ z) :
    hull G x ≤ z :=
  sInf_le (show z ∈ {v : D | v ∈ G ∧ x ≤ v} from ⟨hz, h⟩)

private theorem mono (G : Set D) {x y : D} (h : x ≤ y) :
    hull G x ≤ hull G y :=
  le_sInf fun _ hz => below hz.1 (h.trans hz.2)

private theorem idem (G : Set D) (x : D) : hull G (hull G x) = hull G x :=
  le_antisymm (le_sInf fun _ hz => below hz.1 (below hz.1 hz.2)) (extensive G _)

abbrev Fixed (G : Set D) := {x : D // hull G x = x}

theorem fixed_of_mem {G : Set D} {x : D} (hx : x ∈ G) : hull G x = x :=
  le_antisymm (below hx le_rfl) (extensive G x)

private theorem belowFixed {G : Set D} (y : Fixed G) {x : D} (h : x ≤ y.1) :
    hull G x ≤ y.1 := (mono G h).trans_eq y.2

instance (G : Set D) : Lattice (Fixed G) where
  __ := inferInstanceAs (PartialOrder (Fixed G))
  sup x y := ⟨hull G (x.1 ⊔ y.1), idem G _⟩
  le_sup_left x y := (le_sup_left : x.1 ≤ x.1 ⊔ y.1).trans (extensive G _)
  le_sup_right x y := (le_sup_right : y.1 ≤ x.1 ⊔ y.1).trans (extensive G _)
  sup_le _ _ z hx hy := belowFixed z (sup_le hx hy)
  inf x y := ⟨x.1 ⊓ y.1, le_antisymm
    (le_inf (belowFixed x inf_le_left) (belowFixed y inf_le_right)) (extensive G _)⟩
  inf_le_left x y := (inf_le_left : x.1 ⊓ y.1 ≤ x.1)
  inf_le_right x y := (inf_le_right : x.1 ⊓ y.1 ≤ y.1)
  le_inf x y z hy hz := (show x.1 ≤ y.1 ⊓ z.1 from le_inf hy hz)

instance (G : Set D) : OrderTop (Fixed G) where
  top := ⟨⊤, le_antisymm le_top (extensive G _)⟩
  le_top x := (le_top : x.1 ≤ ⊤)

theorem boundedByGenerator {G : Set D} (x : Fixed G) (hx : x.1 ≠ ⊤) :
    ∃ g ∈ G, x.1 ≤ g := by
  by_contra hn
  apply hx
  calc
    x.1 = hull G x.1 := x.2.symm
    _ = ⊤ := le_antisymm le_top
      (le_sInf fun g hg => False.elim (hn ⟨g, hg.1, hg.2⟩))

end Intersections

open Intersections

/- A geometric flat is recorded by its vector subspace, not by a choice
   of projective representatives. The second coordinate records free points. -/
abbrev Ambient (F K : Type) [Field F] [Field K] [Algebra F K] :=
  Submodule F (K × K) × Set K

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def weight (x : Ambient F K) : ℕ :=
  Module.finrank F x.1 + x.2.ncard

variable (F K) [Fintype F]

def block (a u v w : K) : Ambient F K :=
  let q := Fintype.card F
  (Submodule.span F {z : K × K |
    z.2 = u * z.1 + v * z.1 ^ q + w * z.1 ^ (q ^ 2) + a * z.1 ^ (q ^ 3)}, {a})

def Ordinary (x : Ambient F K) : Prop :=
  weight x < 4 ∨
    (weight x = 4 ∧ ∀ a u v w : K, ¬ x ≤ block F K a u v w)

def generators : Set (Ambient F K) :=
  {x | Ordinary F K x ∨ ∃ a u v w : K, x = block F K a u v w}

abbrev Flat := Fixed (generators F K)

variable {F K}

private theorem ordinary_fixed {x : Ambient F K} (hx : Ordinary F K x) :
    hull (generators F K) x = x :=
  fixed_of_mem (show x ∈ generators F K from Or.inl hx)

private theorem ordinary_size {x : Ambient F K} (hx : Ordinary F K x) :
    weight x ≤ 4 := by
  rcases hx with h | ⟨h, _⟩ <;> omega

variable [Fintype K]

private theorem weight_strict [FiniteDimensional F K] :
    StrictMono (weight (F := F) (K := K)) := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ≤ y.2 := h.le.2
  have hdim := Submodule.finrank_mono hu
  have hcard : x.2.ncard ≤ y.2.ncard := Set.ncard_le_ncard hs
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have hlt : x.2 < y.2 := lt_of_le_of_ne hs hn
    have hcard' : x.2.ncard < y.2.ncard := by
      first
      | exact Set.ncard_lt_ncard hlt (Set.toFinite _)
      | exact Set.ncard_lt_ncard hlt
    unfold weight
    omega
  · have hlt := lt_of_le_of_ne hu he
    have hdim' : Module.finrank F x.1 < Module.finrank F y.1 := by
      first
      | exact Submodule.finrank_lt_finrank_of_lt hlt
      | exact?
    unfold weight
    omega

theorem ordinary_lower_fixed [FiniteDimensional F K] {x y : Ambient F K}
    (hx : Ordinary F K x) (hy : y ≤ x) : hull (generators F K) y = y := by
  by_cases he : y = x
  · exact he ▸ ordinary_fixed hx
  · have hlt := weight_strict (lt_of_le_of_ne hy he)
    have hsize := ordinary_size hx
    exact ordinary_fixed (Or.inl (by omega))

def ordinaryLowerIso [FiniteDimensional F K] {x : Ambient F K}
    (hx : Ordinary F K x) :
    Set.Iic x ≃o Set.Iic (⟨x, ordinary_fixed hx⟩ : Flat F K) where
  toFun y := ⟨⟨y.1, ordinary_lower_fixed hx y.2⟩, y.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem surviving_coatom [FiniteDimensional F K] (x : Flat F K)
    (hproper : x.1 ≠ ⊤) (hr : weight x.1 = 4)
    (hn : ∀ a u v w : K, ¬ x.1 ≤ block F K a u v w) : IsCoatom x := by
  refine ⟨fun h => hproper (congrArg Subtype.val h), ?_⟩
  intro y hxy
  by_contra hy
  have hy' : y.1 ≠ ⊤ := fun e => hy (Subtype.ext e)
  obtain ⟨g, hg, hyg⟩ := boundedByGenerator y hy'
  have hxg : x.1 < g := lt_of_lt_of_le (show x.1 < y.1 from hxy) hyg
  rcases hg with ho | ⟨a, u, v, w, rfl⟩
  · have hlt := weight_strict hxg
    have hsize := ordinary_size ho
    omega
  · exact hn a u v w hxg.le

private theorem ordinary_of_two_aux {x : Ambient F K}
    (hs : weight x ≤ 4) (ht : 2 ≤ x.2.ncard) : Ordinary F K x := by
  rcases lt_or_eq_of_le hs with h | h
  · exact Or.inl h
  refine Or.inr ⟨h, ?_⟩
  intro a u v w hb
  have sub : x.2 ⊆ ({a} : Set K) := hb.2
  have hc : x.2.ncard ≤ ({a} : Set K).ncard := Set.ncard_le_ncard sub
  simp only [Set.ncard_singleton] at hc
  omega

private def asFin {A : Type} [Fintype A] (s : Set A) : Finset A := by
  classical
  exact Finset.univ.filter (fun a => a ∈ s)

@[simp] private theorem mem_asFin {A : Type} [Fintype A] {a : A} {s : Set A} :
    a ∈ asFin s ↔ a ∈ s := by classical simp [asFin]

@[simp] private theorem coe_asFin {A : Type} [Fintype A] (s : Set A) :
    (↑(asFin s) : Set A) = s := Set.ext fun _ => mem_asFin

@[simp] private theorem asFin_coe {A : Type} [Fintype A] (s : Finset A) :
    asFin (s : Set A) = s := by ext; simp

@[simp] private theorem card_asFin {A : Type} [Fintype A] (s : Set A) :
    (asFin s).card = s.ncard := by
  calc
    (asFin s).card = (↑(asFin s) : Set A).ncard := by simp only [Set.ncard_coe_finset]
    _ = s.ncard := congrArg Set.ncard (coe_asFin s)

abbrev Cell (F K : Type) [Field F] [Field K] [Algebra F K] [Fintype F] (d j : ℕ) :=
  {x : Flat F K // Module.finrank F x.1.1 = d ∧ x.1.2.ncard = j}

private def cellEquiv (d j : ℕ) (h : d + j < 4 ∨ (d + j = 4 ∧ 2 ≤ j)) :
    Cell F K d j ≃
      {U : Submodule F (K × K) // Module.finrank F U = d} ×
        ↥((Finset.univ : Finset K).powersetCard j) := by
  classical
  refine
    { toFun := fun x =>
        (⟨x.1.1.1, x.2.1⟩, ⟨asFin x.1.1.2, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (card_asFin _).trans x.2.2⟩⟩)
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨U, s⟩
    let x : Ambient F K := (U.1, (s.1 : Set K))
    have hd : Module.finrank F x.1 = d := U.2
    have hj : x.2.ncard = j := by
      simpa [x] using (Finset.mem_powersetCard.mp s.2).2
    have hw : weight x = d + j := by unfold weight; rw [hd, hj]
    have ho : Ordinary F K x := by
      rcases h with h | ⟨h, ht⟩
      · exact Or.inl (by omega)
      · exact ordinary_of_two_aux (by omega) (by omega)
    exact ⟨⟨x, ordinary_fixed ho⟩, hd, hj⟩
  · intro x
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (coe_asFin _)))
  · rintro ⟨u, s⟩
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (asFin_coe _))

theorem field_card_four (coord : K ≃ₗ[F] (Fin 4 → F)) :
    Fintype.card K = (Fintype.card F) ^ 4 := by
  simpa using Fintype.card_congr coord.toEquiv

/- The geometric factor is the cardinality of the actual Grassmannian.
   No Gaussian-binomial identity is assumed. -/
theorem cell_count (coord : K ≃ₗ[F] (Fin 4 → F)) (d j : ℕ)
    (h : d + j < 4 ∨ (d + j = 4 ∧ 2 ≤ j)) :
    Nat.card (Cell F K d j) =
      Nat.card {U : Submodule F (K × K) // Module.finrank F U = d} *
        ((Fintype.card F) ^ 4).choose j := by
  classical
  rw [Nat.card_congr (cellEquiv (F := F) (K := K) d j h), Nat.card_prod]
  have hc : Nat.card ↥((Finset.univ : Finset K).powersetCard j) =
      (Fintype.card K).choose j := by
    simp [Nat.card_eq_fintype_card, Finset.card_powersetCard]
  rw [hc, field_card_four coord]

variable (F) in
def pureAux (s : Finset K) : Ambient F K := (⊥, (s : Set K))

@[simp] private theorem weight_pure (s : Finset K) :
    weight (pureAux F s) = s.card := by simp [weight, pureAux]

private theorem pure_ordinary {s : Finset K} (hs : s.card ≤ 4) :
    Ordinary F K (pureAux F s) := by
  by_cases h : s.card < 4
  · exact Or.inl (by simpa using h)
  apply ordinary_of_two_aux
  · simpa using hs
  · change 2 ≤ (s : Set K).ncard
    simpa using (show 2 ≤ s.card by omega)

theorem pure_four_coatom [FiniteDimensional F K] (s : Finset K) (hs : s.card = 4) :
    IsCoatom (⟨pureAux F s, ordinary_fixed (pure_ordinary hs.le)⟩ : Flat F K) := by
  have hr : weight (pureAux F s) = 4 := (weight_pure s).trans hs
  have ho : Ordinary F K (pureAux F s) := pure_ordinary hs.le
  apply surviving_coatom _ _ hr
  · rcases ho with h | ⟨_, h⟩
    · omega
    · exact h
  · intro e
    exact (bot_ne_top : (⊥ : Submodule F (K × K)) ≠ ⊤) (congrArg Prod.fst e)

private theorem aux_shape {s : Finset K} {x : Ambient F K} (h : x ≤ pureAux F s) :
    x = pureAux F (asFin x.2) :=
  Prod.ext (le_antisymm h.1 bot_le) (coe_asFin _).symm

abbrev Choice (b : Ambient F K) (r : ℕ) :=
  {y : Flat F K // y.1 ≤ b ∧ weight y.1 = r}

/- Ranks are supplied largest first. For strictly decreasing ranks these
   are strict flags. The bound is not counted unless its rank is selected. -/
def FlagsBelow : List ℕ → Ambient F K → Type
  | [], _ => Unit
  | r :: rs, b => Σ y : Choice b r, FlagsBelow rs y.1.1

private def auxChoice (s : Finset K) (r : ℕ) (hr : r ≤ 4) :
    Choice (pureAux F s) r ≃ ↥(s.powersetCard r) := by
  classical
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · intro y
    have hc : (asFin y.1.1.2).card = r := calc
      _ = weight (pureAux F (asFin y.1.1.2)) := (weight_pure _).symm
      _ = weight y.1.1 := congrArg weight (aux_shape y.2.1).symm
      _ = r := y.2.2
    refine ⟨asFin y.1.1.2, Finset.mem_powersetCard.mpr ⟨?_, hc⟩⟩
    intro a ha
    exact y.2.1.2 (mem_asFin.mp ha)
  · intro t
    have hc := (Finset.mem_powersetCard.mp t.2).2
    have hs : t.1.card ≤ 4 := by omega
    exact ⟨⟨pureAux F t.1, ordinary_fixed (pure_ordinary hs)⟩,
      ⟨le_rfl, (Finset.mem_powersetCard.mp t.2).1⟩, (weight_pure _).trans hc⟩
  · intro y
    exact Subtype.ext (Subtype.ext (aux_shape y.2.1).symm)
  · intro t
    exact Subtype.ext (asFin_coe _)

private def Code : ℕ → List ℕ → Type
  | _, [] => Unit
  | n, r :: rs => Fin (n.choose r) × Code r rs

def booleanWays : ℕ → List ℕ → ℕ
  | _, [] => 1
  | n, r :: rs => n.choose r * booleanWays r rs

private def uniformSigma {A B C : Type} {T : A → Type} (e : A ≃ B)
    (f : ∀ a, T a ≃ C) : (Σ a, T a) ≃ B × C := by
  let split : (Σ a, T a) ≃ A × C :=
    { toFun := fun x => (x.1, f x.1 x.2)
      invFun := fun x => ⟨x.1, (f x.1).symm x.2⟩
      left_inv := by rintro ⟨a, t⟩; simp
      right_inv := by rintro ⟨a, c⟩; simp }
  exact split.trans (e.prodCongr (Equiv.refl C))

private def auxFlagEquiv (rs : List ℕ) (s : Finset K) (small : ∀ i ∈ rs, i ≤ 4) :
    FlagsBelow rs (pureAux F s) ≃ Code s.card rs := by
  classical
  induction rs generalizing s with
  | nil => exact Equiv.refl _
  | cons r rs ih =>
    let e := auxChoice (F := F) s r (small r (by simp))
    have hc : Fintype.card ↥(s.powersetCard r) = s.card.choose r := by
      simp [Finset.card_powersetCard]
    let index := (Fintype.equivFin ↥(s.powersetCard r)).trans (finCongr hc)
    refine uniformSigma (e.trans index) (fun y => ?_)
    let t := asFin y.1.1.2
    have ht : t.card = r := (Finset.mem_powersetCard.mp (e y).2).2
    change FlagsBelow rs y.1.1 ≃ Code r rs
    have hy : y.1.1 = pureAux F t := aux_shape y.2.1
    rw [hy, ← ht]
    exact ih t (fun i hi => small i (List.mem_cons_of_mem _ hi))

private theorem card_code (n : ℕ) (rs : List ℕ) :
    Nat.card (Code n rs) = booleanWays n rs := by
  induction rs generalizing n with
  | nil => simp [Code, booleanWays]
  | cons r rs ih => simp [Code, booleanWays, Nat.card_prod, ih]

theorem pure_flag_count (rs : List ℕ) (s : Finset K) (small : ∀ i ∈ rs, i ≤ 4) :
    Nat.card (FlagsBelow rs (pureAux F s)) = booleanWays s.card rs :=
  (Nat.card_congr (auxFlagEquiv (F := F) rs s small)).trans (card_code _ _)

theorem pure_hyperplane_flag_count (coord : K ≃ₗ[F] (Fin 4 → F))
    (rs : List ℕ) (small : ∀ i ∈ rs, i < 4) :
    Nat.card (FlagsBelow (4 :: rs) (pureAux F (Finset.univ : Finset K))) =
      ((Fintype.card F) ^ 4).choose 4 * booleanWays 4 rs := by
  have h : ∀ i ∈ 4 :: rs, i ≤ 4 := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_rfl
    · exact (small i hi).le
  rw [pure_flag_count _ _ h]
  simp [booleanWays, field_card_four coord]

end CFHStage3

#print axioms CFHStage3.ordinary_lower_fixed
#print axioms CFHStage3.ordinaryLowerIso
#print axioms CFHStage3.surviving_coatom
#print axioms CFHStage3.field_card_four
#print axioms CFHStage3.cell_count
#print axioms CFHStage3.pure_four_coatom
#print axioms CFHStage3.pure_flag_count
#print axioms CFHStage3.pure_hyperplane_flag_count
```

The file constructs the intersection lattice, identifies surviving ordinary lower intervals, and proves the full \((0,4)\) flag contribution \(\binom{q^4}{4}A(0,4;S)\); the Gaussian recurrence, coalesced-block counts, and matroid identification remain open here.
