```lean
import Mathlib

noncomputable section

namespace CFHStageThree

open scoped Classical BigOperators

universe u

variable {E : Type u}

/-- The intersection closure of a family of subsets, including the empty
intersection (the whole ground set). -/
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
    ⟨hs p fun u hu hsu => hp u hu (fun _ h => hsu (Finset.mem_inter.mp h).1),
     ht p fun u hu htu => hp u hu (fun _ h => htu (Finset.mem_inter.mp h).2)⟩

section Hull

variable [Fintype E]

private def hull (G : Finset E → Prop) (s : Finset E) : Finset E :=
  Finset.univ.filter fun p => ∀ t, G t → s ⊆ t → p ∈ t

private theorem mem_hull {G : Finset E → Prop} {s : Finset E} {p : E} :
    p ∈ hull G s ↔ ∀ t, G t → s ⊆ t → p ∈ t := by
  simp [hull]

private theorem subset_hull (G : Finset E → Prop) (s : Finset E) :
    s ⊆ hull G s :=
  fun _ hp => mem_hull.mpr fun _ _ h => h hp

private theorem hull_closed (G : Finset E → Prop) (s : Finset E) :
    Closed G (hull G s) := by
  intro p hp
  apply mem_hull.mpr
  intro t ht hst
  exact hp t ht (fun _ h => mem_hull.mp h t ht hst)

private theorem hull_min {G : Finset E → Prop} {s t : Finset E}
    (ht : Closed G t) (hst : s ⊆ t) : hull G s ⊆ t :=
  fun p hp => ht p fun u hu htu =>
    mem_hull.mp hp u hu (fun _ h => htu (hst h))

instance (G : Finset E → Prop) : Lattice (Flat G) where
  __ := (inferInstance : PartialOrder (Flat G))
  sup x y := ⟨hull G (x.val ∪ y.val), hull_closed _ _⟩
  le_sup_left x y := fun _ h => subset_hull G _ (Finset.mem_union_left _ h)
  le_sup_right x y := fun _ h => subset_hull G _ (Finset.mem_union_right _ h)
  sup_le x y z hx hy := hull_min z.property fun _ h =>
    (Finset.mem_union.mp h).elim (fun ha => hx ha) (fun ha => hy ha)
  inf x y := ⟨x.val ∩ y.val, inter_closed x.property y.property⟩
  inf_le_left _ _ := fun _ h => (Finset.mem_inter.mp h).1
  inf_le_right _ _ := fun _ h => (Finset.mem_inter.mp h).2
  le_inf _ _ _ hx hy := fun _ h => Finset.mem_inter.mpr ⟨hx h, hy h⟩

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

private def incidentEquiv {G : Finset E → Prop} (h₀ : G ∅) (h₁ : ∀ p, G {p})
    (x : Flat G) (hn : x.val.card ≠ 1) :
    ↥x.val ≃ {a : {y : Flat G // IsAtom y} // a.val < x} := by
  let f := atomEquiv h₀ h₁
  have step (p : ↥x.val) : (f p.val).val < x := by
    apply lt_of_le_of_ne
    · exact Finset.singleton_subset_iff.mpr p.property
    · intro he
      have hc := congrArg (fun y : Flat G => y.val.card) he
      change ({p.val} : Finset E).card = x.val.card at hc
      exact hn (by simpa using hc.symm)
  refine Equiv.ofBijective (fun p => ⟨f p.val, step p⟩) ⟨?_, ?_⟩
  · intro p q h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))
  · rintro ⟨a, ha⟩
    obtain ⟨p, rfl⟩ := f.surjective a
    have hp : p ∈ x.val := Finset.singleton_subset_iff.mp ha.le
    exact ⟨⟨p, hp⟩, rfl⟩

end Hull

/- In a Boolean lower interval, the rank of a flat is the cardinality of
its underlying subset. The list of selected lower ranks is largest first. -/

private def AllSubsets {G : Finset E → Prop} (x : Flat G) : Prop :=
  ∀ t : Finset E, t ⊆ x.val → Closed G t

private def intervalIso {G : Finset E → Prop} (x : Flat G) (h : AllSubsets x) :
    Set.Iic x ≃o Set.Iic x.val where
  toFun y := ⟨y.val.val, y.property⟩
  invFun t := ⟨⟨t.val, h t.val t.property⟩, t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intros; rfl

abbrev Slice {G : Finset E → Prop} (x : Flat G) (k : ℕ) :=
  {y : Flat G // y < x ∧ y.val.card = k}

private def sliceEquiv {G : Finset E → Prop} (x : Flat G) (h : AllSubsets x)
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

private theorem slice_count {G : Finset E → Prop} (x : Flat G) (h : AllSubsets x)
    {k : ℕ} (hk : k < x.val.card) : Nat.card (Slice x k) = x.val.card.choose k := by
  rw [Nat.card_congr (sliceEquiv x h hk).symm, Nat.card_eq_fintype_card]
  simp [Finset.card_powersetCard]

def BelowFlags {G : Finset E → Prop} : List ℕ → Flat G → Type u
  | [], _ => PUnit
  | k :: ks, x => Σ y : Slice x k, BelowFlags ks y.val

def Descending : ℕ → List ℕ → Prop
  | _, [] => True
  | n, k :: ks => k < n ∧ Descending k ks

/-- The verifier's `A(0,n;S)`: the only possible geometric dimension is zero. -/
def booleanCount : ℕ → List ℕ → ℕ
  | _, [] => 1
  | n, k :: ks => n.choose k * booleanCount k ks

private instance instFiniteBelowFlags [Fintype E] {G : Finset E → Prop}
    (ks : List ℕ) (x : Flat G) : Finite (BelowFlags ks x) := by
  induction ks generalizing x with
  | nil =>
    change Finite PUnit
    infer_instance
  | cons k ks ih =>
    change Finite (Σ y : Slice x k, BelowFlags ks y.val)
    letI tails (y : Slice x k) : Finite (BelowFlags ks y.val) := ih y.val
    infer_instance

private theorem sigma_card_const {ι : Type*} [Finite ι] (P : ι → Type*)
    [∀ i, Finite (P i)] (n : ℕ) (h : ∀ i, Nat.card (P i) = n) :
    Nat.card (Σ i, P i) = Nat.card ι * n := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI fibers (i : ι) : Fintype (P i) := Fintype.ofFinite (P i)
  have hf (i : ι) : Fintype.card (P i) = n := by
    simpa only [Nat.card_eq_fintype_card] using h i
  calc
    Nat.card (Σ i, P i) = ∑ i, Fintype.card (P i) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = Nat.card ι * n := by simp [hf, Nat.card_eq_fintype_card, nsmul_eq_mul]

private theorem boolean_flag_count [Fintype E] {G : Finset E → Prop} (ks : List ℕ) :
    ∀ x : Flat G, AllSubsets x → Descending x.val.card ks →
      Nat.card (BelowFlags ks x) = booleanCount x.val.card ks := by
  induction ks with
  | nil =>
    intro x _ _
    change Nat.card PUnit = 1
    simp [Nat.card_eq_fintype_card]
  | cons k ks ih =>
    intro x hx hr
    change k < x.val.card ∧ Descending k ks at hr
    have fiber (y : Slice x k) : Nat.card (BelowFlags ks y.val) = booleanCount k ks := by
      have hy : AllSubsets y.val :=
        fun t ht => hx t (fun _ hp => y.property.1.le (ht hp))
      have hs : Descending y.val.val.card ks := by
        simpa only [y.property.2] using hr.2
      simpa only [y.property.2] using ih y.val hy hs
    change Nat.card (Σ y : Slice x k, BelowFlags ks y.val) =
      x.val.card.choose k * booleanCount k ks
    rw [sigma_card_const (fun y : Slice x k => BelowFlags ks y.val) _ fiber,
      slice_count x hx hr.1]

/- Projective points use the chart in which the last nonzero coordinate
is normalized to one. The second summand consists of the auxiliary points. -/

abbrev Chart (F : Type*) := Σ j : Fin 8, Fin j.val → F
abbrev Ground (F K : Type*) := Chart F ⊕ K

def coordinates {F : Type*} [Field F] (p : Chart F) (i : Fin 8) : F :=
  if h : i.val < p.1.val then p.2 ⟨i.val, h⟩ else if i = p.1 then 1 else 0

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian q n k + q ^ (k + 1) * gaussian q n (k + 1)

theorem geometric_point_count (F : Type*) [Fintype F] :
    Fintype.card (Chart F) = gaussian (Fintype.card F) 8 1 := by
  norm_num [Chart, Fintype.card_sigma, Fin.sum_univ_succ, Fin.val_succ, gaussian] <;> ring

def auxOnly (F : Type*) {K : Type*} (s : Finset K) : Finset (Ground F K) :=
  s.map ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

def auxPart {F K : Type*} [Fintype K] (X : Finset (Ground F K)) : Finset K :=
  Finset.univ.filter fun a => Sum.inr a ∈ X

private theorem mem_auxPart {F K : Type*} [Fintype K]
    {X : Finset (Ground F K)} {a : K} : a ∈ auxPart X ↔ Sum.inr a ∈ X := by
  simp [auxPart]

@[simp] private theorem auxPart_only {F K : Type*} [Fintype K] (s : Finset K) :
    auxPart (auxOnly F s) = s := by
  ext a
  rw [mem_auxPart]
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp h
    change (Sum.inr b : Ground F K) = Sum.inr a at he
    exact (Sum.inr.inj he) ▸ hb
  · intro ha
    exact Finset.mem_map.mpr ⟨a, ha, rfl⟩

private theorem auxPart_mono {F K : Type*} [Fintype K] {X Y : Finset (Ground F K)}
    (h : X ⊆ Y) : auxPart X ⊆ auxPart Y :=
  fun _ hp => mem_auxPart.mpr (h (mem_auxPart.mp hp))

private theorem only_subset {F K : Type*} [Fintype K] {s : Finset K}
    {X : Finset (Ground F K)} : auxOnly F s ⊆ X ↔ s ⊆ auxPart X := by
  constructor
  · intro h
    simpa only [auxPart_only] using auxPart_mono h
  · intro h p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
    exact mem_auxPart.mp (h ha)

private theorem eq_aux_of_subset {F K : Type*} [Fintype K] {s : Finset K}
    {X : Finset (Ground F K)} (h : X ⊆ auxOnly F s) : X = auxOnly F (auxPart X) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (h hp)
    exact Finset.mem_map.mpr ⟨a, mem_auxPart.mpr hp, rfl⟩
  · exact only_subset.mpr (fun _ hp => hp)

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/- `q` is the order of the base field; `e` is a choice of four coordinates
for the extension field. -/

def splitCoordinates (e : (Fin 4 → F) ≃ₗ[F] K) (p : Chart F) : K × K :=
  (e fun i => coordinates p ⟨i.val, by have := i.isLt; omega⟩,
   e fun i => coordinates p ⟨i.val + 4, by have := i.isLt; omega⟩)

def oldFlat (U : Submodule F (Fin 8 → F)) (s : Finset K) : Finset (Ground F K) :=
  Finset.univ.filter fun x => match x with
    | .inl p => coordinates p ∈ U
    | .inr a => a ∈ s

def block (e : (Fin 4 → F) ≃ₗ[F] K) (c : Fin 4 → K) : Finset (Ground F K) :=
  Finset.univ.filter fun x => match x with
    | .inl p =>
      let v := splitCoordinates e p
      let q := Fintype.card F
      v.2 = c 0 * v.1 + c 1 * v.1 ^ q + c 2 * v.1 ^ (q ^ 2) + c 3 * v.1 ^ (q ^ 3)
    | .inr a => a = c 3

@[simp] private theorem auxPart_old (U : Submodule F (Fin 8 → F)) (s : Finset K) :
    auxPart (oldFlat U s) = s := by
  ext a
  simp [auxPart, oldFlat]

@[simp] private theorem auxPart_block (e : (Fin 4 → F) ≃ₗ[F] K) (c : Fin 4 → K) :
    auxPart (block e c) = {c 3} := by
  ext a
  simp [auxPart, block]

/-- Generators from the published flat description: keep the lower ranks,
keep the old rank-four flats outside all blocks, and insert the blocks. -/
def Generator (e : (Fin 4 → F) ≃ₗ[F] K) (X : Finset (Ground F K)) : Prop :=
  (∃ s : Finset K, s.card ≤ 4 ∧ X = auxOnly F s) ∨
  (∃ p : Chart F, X = {Sum.inl p}) ∨
  (∃ (U : Submodule F (Fin 8 → F)) (s : Finset K),
    0 < Module.finrank F U ∧ X = oldFlat U s ∧
    (Module.finrank F U + s.card ≤ 3 ∨
      (Module.finrank F U + s.card = 4 ∧ ∀ c, ¬ X ⊆ block e c))) ∨
  ∃ c, X = block e c

abbrev Family (e : (Fin 4 → F) ≃ₗ[F] K) := Flat (Generator e)

private theorem gen_empty (e : (Fin 4 → F) ≃ₗ[F] K) : Generator e ∅ :=
  Or.inl ⟨∅, by simp, by simp [auxOnly]⟩

private theorem gen_point (e : (Fin 4 → F) ≃ₗ[F] K) (p : Ground F K) :
    Generator e {p} := by
  cases p with
  | inl v => exact Or.inr (Or.inl ⟨v, rfl⟩)
  | inr a => exact Or.inl ⟨{a}, by simp, by simp [auxOnly] <;> rfl⟩

private theorem aux_card (e : (Fin 4 → F) ≃ₗ[F] K) :
    Fintype.card K = Fintype.card F ^ 4 := by
  simpa using Fintype.card_congr e.symm.toEquiv

theorem rank_one_flag_count (e : (Fin 4 → F) ≃ₗ[F] K) :
    Nat.card {x : Family e // IsAtom x} =
      gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  rw [Nat.card_congr (atomEquiv (gen_empty e) (gen_point e)).symm,
    Nat.card_eq_fintype_card]
  change Fintype.card (Chart F ⊕ K) = _
  rw [Fintype.card_sum, geometric_point_count, aux_card e]

private theorem four_in_generator (e : (Fin 4 → F) ≃ₗ[F] K)
    {X : Finset (Ground F K)} (hg : Generator e X) (hc : 4 ≤ (auxPart X).card) :
    ∃ s : Finset K, s.card = 4 ∧ X = auxOnly F s := by
  rcases hg with ⟨s, hs, rfl⟩ | ⟨p, rfl⟩ | ⟨U, s, hu, rfl, hr⟩ | ⟨c, rfl⟩
  · simp only [auxPart_only] at hc
    exact ⟨s, le_antisymm hs hc, rfl⟩
  · have hz : auxPart ({Sum.inl p} : Finset (Ground F K)) = ∅ := by
      ext a
      simp [auxPart]
    simp [hz] at hc
  · simp only [auxPart_old] at hc
    rcases hr with h | ⟨h, _⟩ <;> omega
  · simp at hc

theorem four_aux_classification (e : (Fin 4 → F) ≃ₗ[F] K) (x : Family e)
    (hx : x ≠ ⊤) (hc : 4 ≤ (auxPart x.val).card) :
    ∃ s : Finset K, s.card = 4 ∧ x.val = auxOnly F s := by
  obtain ⟨Y, hY, hxy⟩ := generator_above x hx
  have hle := auxPart_mono hxy
  obtain ⟨s, hs, rfl⟩ := four_in_generator e hY (hc.trans (Finset.card_le_card hle))
  simp only [auxPart_only] at hle
  have he := Finset.eq_of_subset_of_card_le hle (by omega)
  exact ⟨s, hs, le_antisymm hxy (only_subset.mpr he.ge)⟩

private def fourFlat (e : (Fin 4 → F) ≃ₗ[F] K) (s : Finset K) (hs : s.card = 4) :
    Family e :=
  ⟨auxOnly F s, generator_closed (G := Generator e) (Or.inl ⟨s, hs.le, rfl⟩)⟩

private theorem four_coatom (e : (Fin 4 → F) ≃ₗ[F] K) (s : Finset K)
    (hs : s.card = 4) : IsCoatom (fourFlat e s hs) := by
  constructor
  · intro he
    have h := congrArg (fun x : Family e => (auxPart x.val).card) he
    change (auxPart (auxOnly F s)).card =
      (auxPart (Finset.univ : Finset (Ground F K))).card at h
    have htop : auxPart (Finset.univ : Finset (Ground F K)) = Finset.univ := by
      ext a
      simp [auxPart]
    rw [auxPart_only, htop, Finset.card_univ, aux_card e] at h
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hb : 2 ^ 4 ≤ Fintype.card F ^ 4 := Nat.pow_le_pow_left (by omega) _
    omega
  · intro y hy
    by_contra hn
    have hxy : auxOnly F s ⊆ y.val := hy.le
    have haux := only_subset.mp hxy
    have hc := Finset.card_le_card haux
    obtain ⟨t, ht, he⟩ := four_aux_classification e y hn (by omega)
    rw [he, auxPart_only] at haux
    have hst := Finset.eq_of_subset_of_card_le haux (by omega)
    exact hy.ne (Subtype.ext ((congrArg (auxOnly F) hst).trans he.symm))

abbrev FourHyp (e : (Fin 4 → F) ≃ₗ[F] K) :=
  {x : Family e // IsCoatom x ∧ (auxPart x.val).card = 4}

private abbrev FourSets (K : Type*) [Fintype K] :=
  ↥((Finset.univ : Finset K).powersetCard 4)

private def fourEquiv (e : (Fin 4 → F) ≃ₗ[F] K) : FourSets K ≃ FourHyp e := by
  have size (s : FourSets K) : s.val.card = 4 :=
    (Finset.mem_powersetCard.mp s.property).2
  refine Equiv.ofBijective (fun s => ⟨fourFlat e s.val (size s),
    four_coatom e s.val (size s), ?_⟩) ⟨?_, ?_⟩
  · change (auxPart (auxOnly F s.val)).card = 4
    simpa only [auxPart_only] using size s
  · intro s t h
    have he := congrArg (fun x : FourHyp e => auxPart x.val.val) h
    change auxPart (auxOnly F s.val) = auxPart (auxOnly F t.val) at he
    exact Subtype.ext (by simpa only [auxPart_only] using he)
  · rintro ⟨x, hx, hc⟩
    obtain ⟨s, hs, he⟩ := four_aux_classification e x hx.1 hc.ge
    exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩,
      Subtype.ext (Subtype.ext he.symm)⟩

theorem four_aux_hyperplane_count (e : (Fin 4 → F) ≃ₗ[F] K) :
    Nat.card (FourHyp e) = (Fintype.card F ^ 4).choose 4 := by
  rw [Nat.card_congr (fourEquiv e).symm, Nat.card_eq_fintype_card]
  simp [FourSets, aux_card e]

private theorem four_info (e : (Fin 4 → F) ≃ₗ[F] K) (H : FourHyp e) :
    H.val.val.card = 4 ∧ AllSubsets H.val := by
  obtain ⟨s, hs, he⟩ := four_aux_classification e H.val H.property.1.1 H.property.2.ge
  constructor
  · rw [he]
    simpa [auxOnly] using hs
  · intro t ht
    rw [he] at ht
    have ha := auxPart_mono ht
    rw [auxPart_only] at ha
    exact generator_closed (G := Generator e)
      (Or.inl ⟨auxPart t, (Finset.card_le_card ha).trans hs.le, eq_aux_of_subset ht⟩)

theorem four_aux_boolean_interval (e : (Fin 4 → F) ≃ₗ[F] K) (H : FourHyp e) :
    H.val.val.card = 4 ∧ Nonempty (Set.Iic H.val ≃o Set.Iic H.val.val) :=
  ⟨(four_info e H).1, ⟨intervalIso H.val (four_info e H).2⟩⟩

/-- The entire `(0,4)` row: count genuine strict chains by their chosen
lower ranks, then sum over the possible terminal hyperplanes. -/
theorem four_aux_flag_count (e : (Fin 4 → F) ≃ₗ[F] K)
    (ks : List ℕ) (hr : Descending 4 ks) :
    Nat.card (Σ H : FourHyp e, BelowFlags ks H.val) =
      (Fintype.card F ^ 4).choose 4 * booleanCount 4 ks := by
  letI : Fintype (FourHyp e) := Fintype.ofEquiv (FourSets K) (fourEquiv e)
  have fiber (H : FourHyp e) : Nat.card (BelowFlags ks H.val) = booleanCount 4 ks := by
    obtain ⟨hc, hall⟩ := four_info e H
    have hs : Descending H.val.val.card ks := by simpa only [hc] using hr
    simpa only [hc] using boolean_flag_count ks H.val hall hs
  rw [sigma_card_const (fun H : FourHyp e => BelowFlags ks H.val) _ fiber,
    four_aux_hyperplane_count e]

abbrev PointsBelow (e : (Fin 4 → F) ≃ₗ[F] K) (x : Family e) :=
  {a : {y : Family e // IsAtom y} // a.val < x}

theorem four_aux_point_hyperplane_flag_count (e : (Fin 4 → F) ≃ₗ[F] K) :
    Nat.card (Σ H : FourHyp e, PointsBelow e H.val) =
      (Fintype.card F ^ 4).choose 4 * 4 := by
  letI : Fintype (FourHyp e) := Fintype.ofEquiv (FourSets K) (fourEquiv e)
  let f (H : FourHyp e) : ↥(H.val.val) ≃ PointsBelow e H.val :=
    incidentEquiv (gen_empty e) (gen_point e) H.val (by have := (four_info e H).1; omega)
  have hc (H : FourHyp e) : Nat.card ↥(H.val.val) = 4 := by
    rw [Nat.card_eq_fintype_card]
    simpa using (four_info e H).1
  calc
    Nat.card (Σ H : FourHyp e, PointsBelow e H.val) =
        Nat.card (Σ H : FourHyp e, ↥(H.val.val)) :=
      Nat.card_congr (Equiv.sigmaCongrRight fun H : FourHyp e => (f H).symm)
    _ = Nat.card (FourHyp e) * 4 := sigma_card_const (fun H : FourHyp e => ↥(H.val.val)) 4 hc
    _ = _ := by rw [four_aux_hyperplane_count e]

end CFHStageThree

end

#print axioms CFHStageThree.geometric_point_count
#print axioms CFHStageThree.rank_one_flag_count
#print axioms CFHStageThree.four_aux_classification
#print axioms CFHStageThree.four_aux_hyperplane_count
#print axioms CFHStageThree.four_aux_boolean_interval
#print axioms CFHStageThree.four_aux_flag_count
#print axioms CFHStageThree.four_aux_point_hyperplane_flag_count
```

For the intersection lattice generated by the published flat description, this proves the rank-one count and every flag count in the \((0,4)\) hyperplane row; matroidality and the other hyperplane rows remain unproved.
