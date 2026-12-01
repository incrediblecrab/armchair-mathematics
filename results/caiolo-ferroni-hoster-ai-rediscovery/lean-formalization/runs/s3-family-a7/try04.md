```lean
import Mathlib

noncomputable section

namespace CFHStageThree

open scoped Classical BigOperators

universe u

variable {E : Type u}

/-- Intersection closure of the generators, including the empty intersection. -/
def Closed (G : Finset E → Prop) (s : Finset E) : Prop :=
  ∀ p : E, (∀ t, G t → s ⊆ t → p ∈ t) → p ∈ s

abbrev Flat (G : Finset E → Prop) := {s : Finset E // Closed G s}

private theorem generator_closed {G : Finset E → Prop} {s : Finset E}
    (hs : G s) : Closed G s :=
  fun _ h => h s hs (fun _ hp => hp)

private theorem inter_closed {G : Finset E → Prop} {s t : Finset E}
    (hs : Closed G s) (ht : Closed G t) : Closed G (s ∩ t) := by
  intro p hp
  exact Finset.mem_inter.mpr
    ⟨hs p fun a ha hsa => hp a ha (fun _ h => hsa (Finset.mem_inter.mp h).1),
     ht p fun a ha hta => hp a ha (fun _ h => hta (Finset.mem_inter.mp h).2)⟩

section Hull

variable [Fintype E]

private def hull (G : Finset E → Prop) (s : Finset E) : Finset E :=
  Finset.univ.filter fun p => ∀ t, G t → s ⊆ t → p ∈ t

private theorem mem_hull {G : Finset E → Prop} {s : Finset E} {p : E} :
    p ∈ hull G s ↔ ∀ t, G t → s ⊆ t → p ∈ t := by
  simp [hull]

private theorem subset_hull (G : Finset E → Prop) (s : Finset E) : s ⊆ hull G s :=
  fun _ hp => mem_hull.mpr fun _ _ h => h hp

private theorem hull_closed (G : Finset E → Prop) (s : Finset E) :
    Closed G (hull G s) := by
  intro p hp
  apply mem_hull.mpr
  intro t ht hst
  exact hp t ht (fun _ h => mem_hull.mp h t ht hst)

private theorem hull_min {G : Finset E → Prop} {s t : Finset E}
    (ht : Closed G t) (hst : s ⊆ t) : hull G s ⊆ t :=
  fun p hp => ht p fun a ha hta =>
    mem_hull.mp hp a ha (fun _ h => hta (hst h))

instance (G : Finset E → Prop) : OrderTop (Flat G) where
  top := ⟨Finset.univ, fun p _ => Finset.mem_univ p⟩
  le_top _ := Finset.subset_univ _

instance (G : Finset E → Prop) : OrderBot (Flat G) where
  bot := ⟨hull G ∅, hull_closed _ _⟩
  bot_le x := hull_min x.property (Finset.empty_subset _)

private theorem bot_val {G : Finset E → Prop} (h₀ : G ∅) :
    (⊥ : Flat G).val = ∅ :=
  le_antisymm (hull_min (generator_closed h₀) (Finset.empty_subset _))
    (Finset.empty_subset _)

private theorem generator_above {G : Finset E → Prop} (x : Flat G)
    (hx : x ≠ ⊤) : ∃ t, G t ∧ x.val ⊆ t := by
  by_contra hn
  apply hx
  apply Subtype.ext
  exact le_antisymm (Finset.subset_univ _)
    (fun p _ => x.property p fun t ht hxt => (hn ⟨t, ht, hxt⟩).elim)

private def pointFlat {G : Finset E → Prop} (h₁ : ∀ p, G {p}) (p : E) :
    Flat G := ⟨{p}, generator_closed (h₁ p)⟩

private theorem point_atom {G : Finset E → Prop} (h₀ : G ∅)
    (h₁ : ∀ p, G {p}) (p : E) : IsAtom (pointFlat h₁ p) := by
  constructor
  · intro he
    have h := congrArg Subtype.val he
    change ({p} : Finset E) = (⊥ : Flat G).val at h
    simp [bot_val h₀] at h
  · intro y hy
    apply Subtype.ext
    rw [bot_val h₀]
    by_contra hn
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have hap : a = p := Finset.mem_singleton.mp (hy.le ha)
    have hp : p ∈ y.val := hap ▸ ha
    exact hy.not_ge (show ({p} : Finset E) ⊆ y.val from
      Finset.singleton_subset_iff.mpr hp)

private def atomEquiv {G : Finset E → Prop} (h₀ : G ∅) (h₁ : ∀ p, G {p}) :
    E ≃ {x : Flat G // IsAtom x} := by
  refine Equiv.ofBijective (fun p => ⟨pointFlat h₁ p, point_atom h₀ h₁ p⟩) ⟨?_, ?_⟩
  · intro p q h
    have he := congrArg (fun a : {x : Flat G // IsAtom x} => a.val.val) h
    change ({p} : Finset E) = {q} at he
    simpa using he
  · rintro ⟨x, hx⟩
    have hn : x.val ≠ ∅ :=
      fun he => hx.1 (Subtype.ext (he.trans (bot_val h₀).symm))
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have hle : pointFlat h₁ p ≤ x := Finset.singleton_subset_iff.mpr hp
    have he : pointFlat h₁ p = x := by
      by_contra h
      exact (point_atom h₀ h₁ p).1 (hx.2 _ (lt_of_le_of_ne hle h))
    exact ⟨p, Subtype.ext he⟩

end Hull

/-- Only in these intervals do we use subset cardinality as rank. -/
def BooleanBelow {G : Finset E → Prop} (x : Flat G) : Prop :=
  ∀ t : Finset E, t ⊆ x.val → Closed G t

private def intervalIso {G : Finset E → Prop} (x : Flat G) (h : BooleanBelow x) :
    Set.Iic x ≃o Set.Iic x.val where
  toFun y := ⟨y.val.val, y.property⟩
  invFun t := ⟨⟨t.val, h t.val t.property⟩, t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intros; rfl

abbrev Slice {G : Finset E → Prop} (x : Flat G) (k : ℕ) :=
  {y : Flat G // y < x ∧ y.val.card = k}

private def sliceEquiv {G : Finset E → Prop} (x : Flat G) (h : BooleanBelow x)
    {k : ℕ} (hk : k < x.val.card) : ↥(x.val.powersetCard k) ≃ Slice x k where
  toFun s :=
    let hs := Finset.mem_powersetCard.mp s.property
    let y : Flat G := ⟨s.val, h _ hs.1⟩
    ⟨y, lt_of_le_of_ne (show y ≤ x from hs.1) (fun he => by
      have hc : s.val.card = x.val.card := congrArg (fun z : Flat G => z.val.card) he
      exact hk.ne (hs.2.symm.trans hc)), hs.2⟩
  invFun y := ⟨y.val.val, Finset.mem_powersetCard.mpr ⟨y.property.1.le, y.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Strict chains below a supplied terminal flat, with ranks listed largest first. -/
def BelowFlags {G : Finset E → Prop} : List ℕ → Flat G → Type u
  | [], _ => PUnit
  | k :: ks, x => Σ y : Slice x k, BelowFlags ks y.val

def Descending : ℕ → List ℕ → Prop
  | _, [] => True
  | n, k :: ks => k < n ∧ Descending k ks

def booleanCount : ℕ → List ℕ → ℕ
  | _, [] => 1
  | n, k :: ks => n.choose k * booleanCount k ks

private def Code : ℕ → List ℕ → Type
  | _, [] => Unit
  | n, k :: ks => Fin (n.choose k) × Code k ks

private def constantFibers {I B : Type*} {P : I → Type*} (f : ∀ i, P i ≃ B) :
    (Σ i, P i) ≃ I × B where
  toFun z := (z.1, f z.1 z.2)
  invFun z := ⟨z.1, (f z.1).symm z.2⟩
  left_inv := by rintro ⟨i, x⟩; simp
  right_inv := by rintro ⟨i, x⟩; simp

private def flagCoding {G : Finset E → Prop} (ks : List ℕ) :
    ∀ x : Flat G, BooleanBelow x → Descending x.val.card ks →
      BelowFlags ks x ≃ Code x.val.card ks := by
  induction ks with
  | nil =>
    intro x _ _
    change PUnit ≃ Unit
    exact ⟨fun _ => (), fun _ => PUnit.unit,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  | cons k ks ih =>
    intro x hx hr
    change k < x.val.card ∧ Descending k ks at hr
    let idx : Slice x k ≃ Fin (x.val.card.choose k) :=
      (sliceEquiv x hx hr.1).symm.trans
        ((Fintype.equivFin ↥(x.val.powersetCard k)).trans
          (finCongr (by simp [Finset.card_powersetCard])))
    have tails (y : Slice x k) : BelowFlags ks y.val ≃ Code k ks := by
      have hy : BooleanBelow y.val :=
        fun t ht => hx t (fun _ hp => y.property.1.le (ht hp))
      have hd : Descending y.val.val.card ks := by simpa only [y.property.2] using hr.2
      simpa only [y.property.2] using ih y.val hy hd
    exact (constantFibers tails).trans (Equiv.prodCongr idx (Equiv.refl _))

private theorem code_card (n : ℕ) (ks : List ℕ) :
    Nat.card (Code n ks) = booleanCount n ks := by
  induction ks generalizing n with
  | nil => simp [Code, booleanCount, Nat.card_eq_fintype_card]
  | cons k ks ih => simp [Code, booleanCount, Nat.card_prod, ih]

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian q n k + q ^ (k + 1) * gaussian q n (k + 1)

/-- The verifier's `A(d,t;S)`. Terms with `t < k - i` have zero binomial factor. -/
def verifierA (q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | k :: ks, d, t =>
      ∑ i ∈ Finset.range (min d k + 1),
        gaussian q d i * t.choose (k - i) * verifierA q ks i (k - i)

private theorem verifier_zero (q : ℕ) (ks : List ℕ) (t : ℕ) :
    verifierA q ks 0 t = booleanCount t ks := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    have hm : min 0 k = 0 := min_eq_left (Nat.zero_le k)
    simp [verifierA, hm, Finset.sum_range_succ, gaussian, ih, booleanCount]

private theorem verifier_one (q : ℕ) (ks : List ℕ) (t : ℕ) :
    verifierA q ks 1 t = booleanCount (t + 1) ks := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | zero =>
      simp [verifierA, Finset.sum_range_succ, gaussian, verifier_zero, booleanCount]
    | succ k =>
      have hm : min 1 (k + 1) = 1 := min_eq_left (by omega)
      simp [verifierA, hm, Finset.sum_range_succ, gaussian, verifier_zero, ih,
        booleanCount, Nat.choose_succ_succ, add_mul] <;> ring

theorem verifier_boolean (q i j : ℕ) (hi : i ≤ 1) (ks : List ℕ) :
    verifierA q ks i j = booleanCount (i + j) ks := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simpa only [Nat.zero_add] using verifier_zero q ks j
  · rw [Nat.add_comm 1 j]
    exact verifier_one q ks j

/-- The projective chart in which the last nonzero coordinate is one. -/
abbrev Chart (F : Type*) := Σ j : Fin 8, Fin j.val → F
abbrev Ground (F K : Type*) := Chart F ⊕ K

def coordinates {F : Type*} [Field F] (p : Chart F) (i : Fin 8) : F :=
  if h : i.val < p.1.val then p.2 ⟨i.val, h⟩ else if i = p.1 then 1 else 0

theorem geometric_point_count (F : Type*) [Fintype F] :
    Fintype.card (Chart F) = gaussian (Fintype.card F) 8 1 := by
  norm_num [Chart, Fintype.card_sigma, Fin.sum_univ_succ, Fin.val_succ, gaussian] <;> ring

section Parts

variable {A B : Type*}

def geomPart [Fintype A] (X : Finset (A ⊕ B)) : Finset A :=
  Finset.univ.filter fun a => Sum.inl a ∈ X

def auxPart [Fintype B] (X : Finset (A ⊕ B)) : Finset B :=
  Finset.univ.filter fun b => Sum.inr b ∈ X

private theorem geomPart_sum [Fintype A] (s : Finset A) (t : Finset B) :
    geomPart (s.disjSum t) = s := by ext a; simp [geomPart]

private theorem auxPart_sum [Fintype B] (s : Finset A) (t : Finset B) :
    auxPart (s.disjSum t) = t := by ext b; simp [auxPart]

private theorem join_parts [Fintype A] [Fintype B] (X : Finset (A ⊕ B)) :
    (geomPart X).disjSum (auxPart X) = X := by
  ext z
  cases z <;> simp [geomPart, auxPart]

private theorem parts_card [Fintype A] [Fintype B] (X : Finset (A ⊕ B)) :
    (geomPart X).card + (auxPart X).card = X.card := by
  simpa only [Finset.card_disjSum] using congrArg Finset.card (join_parts X)

private theorem geom_mono [Fintype A] {X Y : Finset (A ⊕ B)} (h : X ⊆ Y) :
    geomPart X ⊆ geomPart Y :=
  fun _ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hp).2⟩

private theorem aux_mono [Fintype B] {X Y : Finset (A ⊕ B)} (h : X ⊆ Y) :
    auxPart X ⊆ auxPart Y :=
  fun _ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hp).2⟩

def Small [Fintype A] (X : Finset (A ⊕ B)) : Prop :=
  X.card ≤ 4 ∧ (geomPart X).card ≤ 1

private theorem small_mono [Fintype A] {X Y : Finset (A ⊕ B)} (h : X ⊆ Y)
    (hy : Small Y) : Small X :=
  ⟨(Finset.card_le_card h).trans hy.1, (Finset.card_le_card (geom_mono h)).trans hy.2⟩

end Parts

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- `e` supplies coordinates for the degree-four extension; `q` is the
order of `F`, not necessarily its characteristic. -/
def splitCoordinates (e : (Fin 4 → F) ≃ₗ[F] K) (p : Chart F) : K × K :=
  (e fun i => coordinates p ⟨i.val, by have := i.isLt; omega⟩,
   e fun i => coordinates p ⟨i.val + 4, by have := i.isLt; omega⟩)

def oldPoints (U : Submodule F (Fin 8 → F)) : Finset (Chart F) :=
  Finset.univ.filter fun p => coordinates p ∈ U

def graphPoints (e : (Fin 4 → F) ≃ₗ[F] K) (c : Fin 4 → K) : Finset (Chart F) :=
  Finset.univ.filter fun p =>
    let v := splitCoordinates e p
    let q := Fintype.card F
    v.2 = c 0 * v.1 + c 1 * v.1 ^ q + c 2 * v.1 ^ (q ^ 2) + c 3 * v.1 ^ (q ^ 3)

def block (e : (Fin 4 → F) ≃ₗ[F] K) (c : Fin 4 → K) : Finset (Ground F K) :=
  (graphPoints e c).disjSum {c 3}

/-- Old flats of rank at most three, surviving old rank-four flats, and
the coalesced blocks. A four-element `Small` set cannot be in a block:
it has at least three auxiliary points. -/
def Generator (e : (Fin 4 → F) ≃ₗ[F] K) (X : Finset (Ground F K)) : Prop :=
  Small X ∨
  (∃ (U : Submodule F (Fin 8 → F)) (s : Finset K),
    2 ≤ Module.finrank F U ∧ X = (oldPoints U).disjSum s ∧
    (Module.finrank F U + s.card ≤ 3 ∨
      (Module.finrank F U + s.card = 4 ∧ ∀ c, ¬ X ⊆ block e c))) ∨
  ∃ c, X = block e c

abbrev Family (e : (Fin 4 → F) ≃ₗ[F] K) := Flat (Generator e)

omit [Fintype K] in
private theorem gen_empty (e : (Fin 4 → F) ≃ₗ[F] K) : Generator e ∅ :=
  Or.inl ⟨by simp, by simp [geomPart]⟩

private theorem gen_point (e : (Fin 4 → F) ≃ₗ[F] K) (p : Ground F K) :
    Generator e {p} := by
  have h := parts_card ({p} : Finset (Ground F K))
  simp only [Finset.card_singleton] at h
  exact Or.inl ⟨by simp, by omega⟩

private theorem aux_card (e : (Fin 4 → F) ≃ₗ[F] K) :
    Fintype.card K = Fintype.card F ^ 4 := by
  simpa using Fintype.card_congr e.symm.toEquiv

private theorem aux_large (e : (Fin 4 → F) ≃ₗ[F] K) : 4 < Fintype.card K := by
  rw [aux_card e]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hb : 2 ^ 4 ≤ Fintype.card F ^ 4 := Nat.pow_le_pow_left (by omega) _
  omega

theorem rank_one_flag_count (e : (Fin 4 → F) ≃ₗ[F] K) :
    Nat.card {x : Family e // IsAtom x} =
      gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  rw [Nat.card_congr (atomEquiv (gen_empty e) (gen_point e)).symm,
    Nat.card_eq_fintype_card]
  change Fintype.card (Chart F ⊕ K) = _
  rw [Fintype.card_sum, geometric_point_count, aux_card e]

theorem rank_one_verifier_count (e : (Fin 4 → F) ≃ₗ[F] K) :
    Nat.card {x : Family e // IsAtom x} =
      verifierA (Fintype.card F) [1] 8 (Fintype.card F ^ 4) := by
  rw [rank_one_flag_count e]
  have hm : min (8 : ℕ) 1 = 1 := by decide
  have hz : gaussian (Fintype.card F) 8 0 = 1 := rfl
  simp [verifierA, hm, Finset.sum_range_succ, hz, Nat.add_comm]

abbrev Thin (e : (Fin 4 → F) ≃ₗ[F] K) (i j : ℕ) :=
  {x : Family e // (geomPart x.val).card = i ∧ (auxPart x.val).card = j}

private abbrev Picks (A : Type*) [Fintype A] (k : ℕ) :=
  ↥((Finset.univ : Finset A).powersetCard k)

private theorem pick_size {A : Type*} [Fintype A] {k : ℕ} (s : Picks A k) :
    s.val.card = k := (Finset.mem_powersetCard.mp s.property).2

private def pick {A : Type*} [Fintype A] {k : ℕ} (s : Finset A) (hs : s.card = k) :
    Picks A k := ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩

private theorem picks_card (A : Type*) [Fintype A] (k : ℕ) :
    Nat.card (Picks A k) = (Fintype.card A).choose k := by
  rw [Nat.card_eq_fintype_card]
  simp [Picks]

private def thinEquiv (e : (Fin 4 → F) ≃ₗ[F] K) (i j : ℕ) (hi : i ≤ 1)
    (hn : i + j ≤ 4) : Picks (Chart F) i × Picks K j ≃ Thin e i j := by
  let make (z : Picks (Chart F) i × Picks K j) : Thin e i j := by
    let s := z.1.val.disjSum z.2.val
    have hg : (geomPart s).card = i := by
      simpa only [s, geomPart_sum] using pick_size z.1
    have ha : (auxPart s).card = j := by
      simpa only [s, auxPart_sum] using pick_size z.2
    have hc := parts_card s
    have hsmall : Small s := ⟨by omega, hg.le.trans hi⟩
    exact ⟨⟨s, generator_closed (G := Generator e) (Or.inl hsmall)⟩, hg, ha⟩
  refine Equiv.ofBijective make ⟨?_, ?_⟩
  · intro z w he
    have h := congrArg (fun a : Thin e i j => a.val.val) he
    change z.1.val.disjSum z.2.val = w.1.val.disjSum w.2.val at h
    exact Prod.ext
      (Subtype.ext (by simpa only [geomPart_sum] using congrArg geomPart h))
      (Subtype.ext (by simpa only [auxPart_sum] using congrArg auxPart h))
  · intro x
    exact ⟨(pick _ x.property.1, pick _ x.property.2),
      Subtype.ext (Subtype.ext (join_parts x.val.val))⟩

private theorem thin_info (e : (Fin 4 → F) ≃ₗ[F] K) {i j : ℕ} (hi : i ≤ 1)
    (hn : i + j ≤ 4) (x : Thin e i j) :
    x.val.val.card = i + j ∧ BooleanBelow x.val := by
  have hc := parts_card x.val.val
  rw [x.property.1, x.property.2] at hc
  have hs : Small x.val.val := ⟨hc.symm.le.trans hn, x.property.1.le.trans hi⟩
  exact ⟨hc.symm, fun t ht => generator_closed (G := Generator e) (Or.inl (small_mono ht hs))⟩

theorem thin_boolean_interval (e : (Fin 4 → F) ≃ₗ[F] K) {i j : ℕ} (hi : i ≤ 1)
    (hn : i + j ≤ 4) (x : Thin e i j) :
    x.val.val.card = i + j ∧ Nonempty (Set.Iic x.val ≃o Set.Iic x.val.val) :=
  ⟨(thin_info e hi hn x).1, ⟨intervalIso x.val (thin_info e hi hn x).2⟩⟩

theorem thin_count (e : (Fin 4 → F) ≃ₗ[F] K) (i j : ℕ) (hi : i ≤ 1)
    (hn : i + j ≤ 4) :
    Nat.card (Thin e i j) =
      gaussian (Fintype.card F) 8 i * (Fintype.card F ^ 4).choose j := by
  rw [Nat.card_congr (thinEquiv e i j hi hn).symm, Nat.card_prod,
    picks_card, picks_card, aux_card e]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp [gaussian]
  · apply congrArg (fun n : ℕ => n * (Fintype.card F ^ 4).choose j)
    calc
      (Fintype.card (Chart F)).choose 1 = Fintype.card (Chart F) := by simp
      _ = _ := geometric_point_count F

theorem thin_flag_count (e : (Fin 4 → F) ≃ₗ[F] K) (i j : ℕ) (hi : i ≤ 1)
    (hn : i + j ≤ 4) (ks : List ℕ) (hr : Descending (i + j) ks) :
    Nat.card (Σ H : Thin e i j, BelowFlags ks H.val) =
      gaussian (Fintype.card F) 8 i * (Fintype.card F ^ 4).choose j *
        verifierA (Fintype.card F) ks i j := by
  have tails (H : Thin e i j) : BelowFlags ks H.val ≃ Code (i + j) ks := by
    obtain ⟨hc, hall⟩ := thin_info e hi hn H
    have hd : Descending H.val.val.card ks := by simpa only [hc] using hr
    simpa only [hc] using flagCoding ks H.val hall hd
  calc
    Nat.card (Σ H : Thin e i j, BelowFlags ks H.val) =
        Nat.card (Thin e i j × Code (i + j) ks) := Nat.card_congr (constantFibers tails)
    _ = _ := by
      rw [Nat.card_prod, thin_count e i j hi hn, code_card, verifier_boolean _ i j hi ks]

private theorem small_of_many (e : (Fin 4 → F) ≃ₗ[F] K) (x : Family e)
    (hx : x ≠ ⊤) (hj : 3 ≤ (auxPart x.val).card) : Small x.val := by
  obtain ⟨Y, hY, hxy⟩ := generator_above x hx
  have hc := hj.trans (Finset.card_le_card (aux_mono hxy))
  rcases hY with hs | ⟨U, s, hd, rfl, hr⟩ | ⟨c, rfl⟩
  · exact small_mono hxy hs
  · rw [auxPart_sum] at hc
    rcases hr with h | ⟨h, _⟩ <;> omega
  · simp only [block, auxPart_sum, Finset.card_singleton] at hc
    omega

private theorem proper_of_small (e : (Fin 4 → F) ≃ₗ[F] K) (x : Family e)
    (hs : Small x.val) : x ≠ ⊤ := by
  intro he
  have hc := hs.1
  rw [he] at hc
  change (Finset.univ : Finset (Chart F ⊕ K)).card ≤ 4 at hc
  rw [Finset.card_univ, Fintype.card_sum] at hc
  have hb := aux_large e
  omega

private theorem coatom_of_four (e : (Fin 4 → F) ≃ₗ[F] K) (x : Family e)
    (hs : Small x.val) (hc : x.val.card = 4) (hj : 3 ≤ (auxPart x.val).card) :
    IsCoatom x := by
  refine ⟨proper_of_small e x hs, ?_⟩
  intro y hxy
  by_contra hn
  have hsub : x.val ⊆ y.val := hxy.le
  have hy := small_of_many e y hn (hj.trans (Finset.card_le_card (aux_mono hsub)))
  exact hxy.ne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (hy.1.trans hc.ge)))

private theorem many_coatom_card (e : (Fin 4 → F) ≃ₗ[F] K) (x : Family e)
    (hx : IsCoatom x) (hj : 3 ≤ (auxPart x.val).card) : x.val.card = 4 := by
  have hs := small_of_many e x hx.1 hj
  by_contra hn
  have hlt : x.val.card < 4 := lt_of_le_of_ne hs.1 hn
  obtain ⟨a, ha⟩ : ∃ a : K, Sum.inr a ∉ x.val := by
    by_contra! hall
    have ht : auxPart x.val = Finset.univ := by ext b; simp [auxPart, hall]
    have hc := parts_card x.val
    rw [ht, Finset.card_univ] at hc
    have hb := aux_large e
    omega
  let Y := insert (Sum.inr a) x.val
  have hc : Y.card = x.val.card + 1 := by simp [Y, ha]
  have hg : geomPart Y = geomPart x.val := by ext p; simp [geomPart, Y]
  have hY : Small Y := ⟨by omega, by simpa only [hg] using hs.2⟩
  let y : Family e := ⟨Y, generator_closed (G := Generator e) (Or.inl hY)⟩
  have hle : x ≤ y := Finset.subset_insert _ _
  have hne : x ≠ y := by
    intro he
    have h : x.val.card = Y.card := congrArg (fun z : Family e => z.val.card) he
    omega
  exact proper_of_small e y hY (hx.2 _ (lt_of_le_of_ne hle hne))

abbrev High (e : (Fin 4 → F) ≃ₗ[F] K) (j : ℕ) :=
  {x : Family e // IsCoatom x ∧ (auxPart x.val).card = j}

theorem boolean_hyperplane_classification (e : (Fin 4 → F) ≃ₗ[F] K)
    (i j : ℕ) (hi : i ≤ 1) (hn : i + j = 4) (x : Family e) :
    (IsCoatom x ∧ (auxPart x.val).card = j) ↔
      ((geomPart x.val).card = i ∧ (auxPart x.val).card = j) := by
  have hc := parts_card x.val
  constructor
  · rintro ⟨hx, ha⟩
    have h4 := many_coatom_card e x hx (by omega)
    exact ⟨by omega, ha⟩
  · rintro ⟨hg, ha⟩
    have h4 : x.val.card = 4 := by omega
    exact ⟨coatom_of_four e x ⟨h4.le, hg.le.trans hi⟩ h4 (by omega), ha⟩

/-- The `(0,4)` and `(1,3)` rows. The terminal flats on the left are selected
by the order-theoretic coatom predicate, not by their proposed parametrization. -/
theorem boolean_hyperplane_flag_count (e : (Fin 4 → F) ≃ₗ[F] K)
    (i j : ℕ) (hi : i ≤ 1) (hn : i + j = 4) (ks : List ℕ) (hr : Descending 4 ks) :
    Nat.card (Σ H : High e j, BelowFlags ks H.val) =
      gaussian (Fintype.card F) 8 i * (Fintype.card F ^ 4).choose j *
        verifierA (Fintype.card F) ks i j := by
  let f : (Σ H : High e j, BelowFlags ks H.val) ≃
      (Σ H : Thin e i j, BelowFlags ks H.val) := {
    toFun := fun z =>
      ⟨⟨z.1.val, (boolean_hyperplane_classification e i j hi hn z.1.val).mp z.1.property⟩, z.2⟩
    invFun := fun z =>
      ⟨⟨z.1.val, (boolean_hyperplane_classification e i j hi hn z.1.val).mpr z.1.property⟩, z.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr f]
  exact thin_flag_count e i j hi hn.le ks (by simpa only [hn] using hr)

instance [Fintype E] (G : Finset E → Prop) : Lattice (Flat G) where
  __ := (inferInstance : PartialOrder (Flat G))
  sup x y := ⟨hull G (x.val ∪ y.val), hull_closed _ _⟩
  le_sup_left _ _ := fun _ h => subset_hull G _ (Finset.mem_union_left _ h)
  le_sup_right _ _ := fun _ h => subset_hull G _ (Finset.mem_union_right _ h)
  sup_le _ _ z hx hy := hull_min z.property fun _ h =>
    (Finset.mem_union.mp h).elim (fun ha => hx ha) (fun ha => hy ha)
  inf x y := ⟨x.val ∩ y.val, inter_closed x.property y.property⟩
  inf_le_left _ _ := fun _ h => (Finset.mem_inter.mp h).1
  inf_le_right _ _ := fun _ h => (Finset.mem_inter.mp h).2
  le_inf _ _ _ hx hy := fun _ h => Finset.mem_inter.mpr ⟨hx h, hy h⟩

end CFHStageThree

end

#print axioms CFHStageThree.verifier_boolean
#print axioms CFHStageThree.geometric_point_count
#print axioms CFHStageThree.rank_one_flag_count
#print axioms CFHStageThree.rank_one_verifier_count
#print axioms CFHStageThree.thin_boolean_interval
#print axioms CFHStageThree.thin_count
#print axioms CFHStageThree.thin_flag_count
#print axioms CFHStageThree.boolean_hyperplane_classification
#print axioms CFHStageThree.boolean_hyperplane_flag_count
```

For the lattice generated by the published flat description, the rank-one count and every flag count in the \((0,4)\) and \((1,3)\) hyperplane rows match the verifier; the other four rows and the matroid axioms are not proved here.
