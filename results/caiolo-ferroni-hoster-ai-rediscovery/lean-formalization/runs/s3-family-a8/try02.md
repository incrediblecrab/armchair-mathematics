```lean
import Mathlib

noncomputable section

namespace CFHStage3

set_option maxHeartbeats 1600000

/- Intersections of the proposed flats, ordered by inclusion. The empty
   intersection gives the top of the lattice. -/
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
    hull G x ≤ y.1 :=
  (mono G h).trans_eq y.2

instance (G : Set D) : Lattice (Fixed G) where
  __ := (inferInstance : PartialOrder (Fixed G))
  sup x y := ⟨hull G (x.1 ⊔ y.1), idem G _⟩
  le_sup_left x y := (le_sup_left : x.1 ≤ x.1 ⊔ y.1).trans (extensive G _)
  le_sup_right x y := (le_sup_right : y.1 ≤ x.1 ⊔ y.1).trans (extensive G _)
  sup_le x y z hx hy := belowFixed z
    (sup_le (show x.1 ≤ z.1 from hx) (show y.1 ≤ z.1 from hy))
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

abbrev Lines (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  {U : Submodule F V // Module.finrank F U = 1}

section LineCounting

open FiniteDimensional Submodule

variable (F : Type) [Field F]
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private def lineOf (v : V) (hv : v ≠ 0) : Lines F V :=
  ⟨Submodule.span F ({v} : Set V), by
    first
    | exact finrank_span_singleton hv
    | exact finrank_span_singleton F hv
    | exact?⟩

private theorem lineOf_eq (v : V) (hv : v ≠ 0) (U : Lines F V)
    (hu : v ∈ U.1) : lineOf F v hv = U := by
  apply Subtype.ext
  have hs : (lineOf F v hv).1 ≤ U.1 :=
    Submodule.span_le.mpr (by simpa using hu)
  by_contra hn
  have ht := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hs hn)
  rw [(lineOf F v hv).2, U.2] at ht
  omega

private theorem finiteLines [Finite V] : Finite (Lines F V) :=
  Finite.of_injective (fun U : Lines F V => (U.1 : Set V))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

/- A nonzero vector occurs in exactly one punctured line. -/
private def puncturedLinesEquiv :
    (Σ U : Lines F V, {v : U.1 // v ≠ 0}) ≃ {v : V // v ≠ 0} := by
  let f : (Σ U : Lines F V, {v : U.1 // v ≠ 0}) → {v : V // v ≠ 0} :=
    fun z => ⟨z.2.1.1, fun h => z.2.2 (Subtype.ext h)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨U, x⟩ ⟨W, y⟩ h
    have e : (x.1 : V) = (y.1 : V) := congrArg Subtype.val h
    have hx : (x.1 : V) ≠ 0 := fun he => x.2 (Subtype.ext he)
    have hw : (x.1 : V) ∈ W.1 := e.symm ▸ y.1.2
    have huw : U = W :=
      (lineOf_eq F _ hx U x.1.2).symm.trans (lineOf_eq F _ hx W hw)
    subst W
    have hxy : x = y := Subtype.ext (Subtype.ext e)
    cases hxy
    rfl
  · rintro ⟨v, hv⟩
    let U := lineOf F v hv
    have hm : v ∈ U.1 := Submodule.subset_span (Set.mem_singleton v)
    refine ⟨⟨U, ⟨⟨v, hm⟩, ?_⟩⟩, rfl⟩
    intro he
    exact hv (congrArg Subtype.val he)

private theorem puncturedCard (A : Type) [Fintype A] [Zero A] [DecidableEq A] :
    Fintype.card {v : A // v ≠ 0} = Fintype.card A - 1 := by
  let s := (Finset.univ : Finset A).erase 0
  let e : {v : A // v ≠ 0} ≃ ↥s :=
    { toFun := fun v => ⟨v.1, by simpa [s] using v.2⟩
      invFun := fun v => ⟨v.1, by simpa [s] using v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = s.card := (Fintype.card_congr e).trans (Fintype.card_coe _)
    _ = _ := by
      change ((Finset.univ : Finset A).erase 0).card = _
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

variable [Fintype F] [Fintype V]

private theorem spaceCard :
    Fintype.card V = (Fintype.card F) ^ Module.finrank F V := by
  classical
  simpa using Fintype.card_congr (Module.finBasis F V).equivFun.toEquiv

theorem line_count_mul :
    Nat.card (Lines F V) * (Fintype.card F - 1) = Fintype.card V - 1 := by
  classical
  letI : Finite (Lines F V) := finiteLines F
  letI : Fintype (Lines F V) := Fintype.ofFinite _
  have hf (U : Lines F V) :
      Fintype.card {v : U.1 // v ≠ 0} = Fintype.card F - 1 := by
    rw [puncturedCard, spaceCard F (V := ↥U.1), U.2, pow_one]
  calc
    _ = Fintype.card (Σ U : Lines F V, {v : U.1 // v ≠ 0}) := by
      rw [Fintype.card_sigma]
      simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
    _ = Fintype.card {v : V // v ≠ 0} := Fintype.card_congr (puncturedLinesEquiv F)
    _ = _ := puncturedCard V

end LineCounting

/- F is the field of order q. The coordinate equivalence in the counting
   theorems specifies the degree-four extension K without choosing a model
   of either finite field. -/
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
  have hd := Submodule.finrank_mono hu
  have hc : x.2.ncard ≤ y.2.ncard := Set.ncard_le_ncard hs
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
    unfold weight
    omega
  · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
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
  have hc := Set.ncard_le_ncard sub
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

theorem cell_count (coord : K ≃ₗ[F] (Fin 4 → F)) (d j : ℕ)
    (h : d + j < 4 ∨ (d + j = 4 ∧ 2 ≤ j)) :
    Nat.card (Cell F K d j) =
      Nat.card {U : Submodule F (K × K) // Module.finrank F U = d} *
        ((Fintype.card F) ^ 4).choose j := by
  classical
  rw [Nat.card_congr (cellEquiv (F := F) (K := K) d j h), Nat.card_prod]
  have hc : Nat.card ↥((Finset.univ : Finset K).powersetCard j) =
      (Fintype.card K).choose j := by
    simp [Nat.card_eq_fintype_card]
  rw [hc, field_card_four coord]

variable [FiniteDimensional F K]

theorem geometric_point_count (coord : K ≃ₗ[F] (Fin 4 → F)) :
    Nat.card (Lines F (K × K)) = ((Fintype.card F) ^ 8 - 1) / (Fintype.card F - 1) := by
  have hm := line_count_mul F (V := K × K)
  have hc : Fintype.card (K × K) = (Fintype.card F) ^ 8 := by
    rw [Fintype.card_prod, field_card_four coord]
    ring
  have hq : 1 < Fintype.card F := by
    first
    | exact Fintype.one_lt_card
    | exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    | exact?
  have hp : 0 < Fintype.card F - 1 := by omega
  rw [hc] at hm
  rw [← hm, Nat.mul_div_cancel _ hp]

theorem one_three_count (coord : K ≃ₗ[F] (Fin 4 → F)) :
    Nat.card (Cell F K 1 3) =
      (((Fintype.card F) ^ 8 - 1) / (Fintype.card F - 1)) *
        ((Fintype.card F) ^ 4).choose 3 := by
  have h := cell_count coord 1 3 (Or.inr ⟨rfl, by decide⟩)
  change Nat.card (Cell F K 1 3) =
    Nat.card (Lines F (K × K)) * ((Fintype.card F) ^ 4).choose 3 at h
  rwa [geometric_point_count coord] at h

private theorem botDim :
    Module.finrank F (⊥ : Submodule F (K × K)) = 0 := by
  first
  | exact finrank_bot F (K × K)
  | exact Submodule.finrank_bot F (K × K)
  | exact Submodule.finrank_bot
  | exact Module.finrank_zero_of_subsingleton
  | exact?

private theorem weight_bot : weight (⊥ : Ambient F K) = 0 := by
  change Module.finrank F (⊥ : Submodule F (K × K)) + (∅ : Set K).ncard = 0
  simp [botDim (F := F) (K := K)]

instance : OrderBot (Flat F K) where
  bot := ⟨⊥, ordinary_fixed (Or.inl (by rw [weight_bot]; decide))⟩
  bot_le x := (bot_le : (⊥ : Ambient F K) ≤ x.1)

private def pointVal : Lines F (K × K) ⊕ K → Ambient F K
  | .inl U => (U.1, ∅)
  | .inr a => (⊥, {a})

private theorem point_weight (p : Lines F (K × K) ⊕ K) : weight (pointVal p) = 1 := by
  cases p with
  | inl U => simp [weight, pointVal, U.2]
  | inr a => simp [weight, pointVal, botDim (F := F) (K := K)]

private def pointFlat (p : Lines F (K × K) ⊕ K) : Flat F K :=
  ⟨pointVal p, ordinary_fixed (Or.inl (by rw [point_weight]; decide))⟩

private theorem point_isAtom (p : Lines F (K × K) ⊕ K) : IsAtom (pointFlat p) := by
  have hw : weight (pointFlat p).1 = 1 := point_weight p
  constructor
  · intro h
    have e : (pointFlat p).1 = ⊥ := congrArg Subtype.val h
    rw [e, weight_bot] at hw
    omega
  · intro y hy
    by_contra hn
    have hpos : (⊥ : Flat F K) < y := lt_of_le_of_ne bot_le (Ne.symm hn)
    have h₁ := weight_strict (show (⊥ : Ambient F K) < y.1 from hpos)
    have h₂ := weight_strict (show y.1 < (pointFlat p).1 from hy)
    rw [weight_bot] at h₁
    omega

private theorem point_below (x : Flat F K) (hn : x ≠ ⊥) :
    ∃ p : Lines F (K × K) ⊕ K, pointFlat p ≤ x := by
  classical
  by_cases hu : x.1.1 = ⊥
  · have hs : x.1.2 ≠ ∅ := fun he => hn (Subtype.ext (Prod.ext hu he))
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hs
    exact ⟨.inr a, bot_le, Set.singleton_subset_iff.mpr ha⟩
  · obtain ⟨v, hv, hv₀⟩ : ∃ v ∈ x.1.1, v ≠ 0 := by
      by_contra! h
      apply hu
      refine le_antisymm ?_ bot_le
      intro v hv
      exact Submodule.mem_bot.mpr (h v hv)
    exact ⟨.inl (lineOf F v hv₀),
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv), Set.empty_subset _⟩

private theorem pointVal_injective :
    Function.Injective (pointVal (F := F) (K := K)) := by
  rintro (U | a) (W | b) h
  · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst h))
  · have e : (∅ : Set K) = {b} := congrArg Prod.snd h
    exact False.elim (show b ∈ (∅ : Set K) from e.symm ▸ Set.mem_singleton b)
  · have e : ({a} : Set K) = ∅ := congrArg Prod.snd h
    exact False.elim (show a ∈ (∅ : Set K) from e ▸ Set.mem_singleton a)
  · have e : ({a} : Set K) = {b} := congrArg Prod.snd h
    exact congrArg Sum.inr (show a = b by simpa using e)

def atomEquiv : (Lines F (K × K) ⊕ K) ≃ {x : Flat F K // IsAtom x} := by
  let f : (Lines F (K × K) ⊕ K) → {x : Flat F K // IsAtom x} :=
    fun p => ⟨pointFlat p, point_isAtom p⟩
  apply Equiv.ofBijective f
  constructor
  · intro p t h
    exact pointVal_injective (congrArg (fun x : {x : Flat F K // IsAtom x} => x.1.1) h)
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := point_below x hx.1
    refine ⟨p, Subtype.ext ?_⟩
    rcases lt_or_eq_of_le hp with h | h
    · exact False.elim ((point_isAtom p).1 (hx.2 _ h))
    · exact h

theorem atom_count (coord : K ≃ₗ[F] (Fin 4 → F)) :
    Nat.card {x : Flat F K // IsAtom x} =
      ((Fintype.card F) ^ 8 - 1) / (Fintype.card F - 1) + (Fintype.card F) ^ 4 := by
  letI : Finite (Lines F (K × K)) := finiteLines F
  rw [Nat.card_congr (atomEquiv (F := F) (K := K)).symm, Nat.card_sum,
    geometric_point_count coord, Nat.card_eq_fintype_card, field_card_four coord]

variable (F) in
def pureAux (s : Finset K) : Ambient F K := (⊥, (s : Set K))

@[simp] private theorem weight_pure (s : Finset K) :
    weight (pureAux F s) = s.card := by
  simp [weight, pureAux, botDim (F := F) (K := K)]

private theorem pure_ordinary {s : Finset K} (hs : s.card ≤ 4) :
    Ordinary F K (pureAux F s) := by
  by_cases h : s.card < 4
  · exact Or.inl (by simpa using h)
  apply ordinary_of_two_aux
  · simpa using hs
  · change 2 ≤ (s : Set K).ncard
    simpa using (show 2 ≤ s.card by omega)

def pureFlat (s : Finset K) (hs : s.card ≤ 4) : Flat F K :=
  ⟨pureAux F s, ordinary_fixed (pure_ordinary (F := F) hs)⟩

theorem pure_four_coatom (s : Finset K) (hs : s.card = 4) :
    IsCoatom (pureFlat (F := F) s hs.le) := by
  have hr : weight (pureAux F s) = 4 := (weight_pure s).trans hs
  have hp : pureAux F s ≠ ⊤ := by
    intro e
    have he : (⊥ : Submodule F (K × K)) = ⊤ := congrArg Prod.fst e
    exact bot_ne_top he
  have hn : ∀ a u v w : K, ¬ pureAux F s ≤ block F K a u v w := by
    rcases pure_ordinary (F := F) hs.le with h | ⟨_, h⟩
    · omega
    · exact h
  exact surviving_coatom (pureFlat (F := F) s hs.le) hp hr hn

private theorem aux_shape {s : Finset K} {x : Ambient F K} (h : x ≤ pureAux F s) :
    x = pureAux F (asFin x.2) :=
  Prod.ext (le_antisymm h.1 bot_le) (coe_asFin _).symm

abbrev Choice (b : Ambient F K) (r : ℕ) :=
  {y : Flat F K // y.1 ≤ b ∧ weight y.1 = r}

/- Ranks are listed largest first. For strictly decreasing ranks each
   successive inequality in this definition is strict. -/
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
    exact ⟨pureFlat (F := F) t.1 hs,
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
    have hc : Fintype.card ↥(s.powersetCard r) = s.card.choose r := calc
      _ = (s.powersetCard r).card := Fintype.card_coe _
      _ = _ := by simp only [Finset.card_powersetCard]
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

#print axioms CFHStage3.Intersections.fixed_of_mem
#print axioms CFHStage3.Intersections.boundedByGenerator
#print axioms CFHStage3.line_count_mul
#print axioms CFHStage3.ordinary_lower_fixed
#print axioms CFHStage3.ordinaryLowerIso
#print axioms CFHStage3.surviving_coatom
#print axioms CFHStage3.field_card_four
#print axioms CFHStage3.cell_count
#print axioms CFHStage3.geometric_point_count
#print axioms CFHStage3.one_three_count
#print axioms CFHStage3.atomEquiv
#print axioms CFHStage3.atom_count
#print axioms CFHStage3.pure_four_coatom
#print axioms CFHStage3.pure_flag_count
#print axioms CFHStage3.pure_hyperplane_flag_count
```

For the generated lattice, the file proves the atom count \((q^8-1)/(q-1)+q^4\), the \((1,3)\) multiplicity, and every flag contribution from the \((0,4)\) hyperplanes; the coalesced-block classification and full flag table remain unproved.
