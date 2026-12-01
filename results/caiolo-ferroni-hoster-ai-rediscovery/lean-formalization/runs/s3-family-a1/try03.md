```lean
import Mathlib

noncomputable section

namespace CFHStageThree

section Closure

variable {P : Type*} [CompleteLattice P] (G : P → Prop)

def hull (x : P) : P := sInf {z | G z ∧ x ≤ z}

private theorem le_hull (x : P) : x ≤ hull G x :=
  le_sInf fun _ hz => hz.2

private theorem hull_mono {x y : P} (h : x ≤ y) : hull G x ≤ hull G y :=
  le_sInf fun z hz => sInf_le (show G z ∧ x ≤ z from ⟨hz.1, h.trans hz.2⟩)

private theorem hull_idem (x : P) : hull G (hull G x) = hull G x := by
  apply le_antisymm _ (le_hull G _)
  apply le_sInf
  intro z hz
  exact sInf_le (show G z ∧ hull G x ≤ z from ⟨hz.1, sInf_le hz⟩)

theorem hull_of_generator {x : P} (hx : G x) : hull G x = x :=
  le_antisymm (sInf_le (show G x ∧ x ≤ x from ⟨hx, le_rfl⟩)) (le_hull G x)

abbrev Closed := {x : P // hull G x = x}

private def closeUp (x : P) : Closed G := ⟨hull G x, hull_idem G x⟩

private def closedGI : GaloisInsertion (closeUp G) (fun x : Closed G => x.val) where
  choice x _ := closeUp G x
  gc x y := by
    change hull G x ≤ y.val ↔ x ≤ y.val
    exact ⟨fun h => (le_hull G x).trans h, fun h => (hull_mono G h).trans y.2.le⟩
  le_l_u y := le_hull G y.val
  choice_eq _ _ := rfl

instance closedCompleteLattice : CompleteLattice (Closed G) := by
  first
  | exact (closedGI G).liftCompleteLattice (inferInstance : CompleteLattice P)
  | exact (closedGI G).liftCompleteLattice

end Closure

def auxSize {T : Type*} (A : Set T) : ℕ := Nat.card A

abbrev Slice (T : Type*) (j : ℕ) := {A : Set T // auxSize A = j}

abbrev Spaces (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (i : ℕ) :=
  {U : Submodule F V // Module.finrank F U = i}

abbrev Box (F V T : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  Submodule F V × Set T

def wt (F : Type*) {V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    (x : Box F V T) : ℕ := Module.finrank F x.1 + auxSize x.2

abbrev Cell (F V T : Type*) [Field F] [AddCommGroup V] [Module F V] (i j : ℕ) :=
  {x : Box F V T // Module.finrank F x.1 = i ∧ auxSize x.2 = j}

abbrev Flags {P : Type*} [Preorder P] (rank : P → ℕ) {n : ℕ} (r : Fin n → ℕ) :=
  {c : Fin n → P // StrictMono c ∧ ∀ i, rank (c i) = r i}

section BooleanCount

variable {T : Type*} [Fintype T]

private def members (A : Set T) : Finset T := by
  classical
  exact Finset.univ.filter (· ∈ A)

@[simp] private theorem mem_members {A : Set T} {a : T} :
    a ∈ members A ↔ a ∈ A := by classical simp [members]

@[simp] private theorem coe_members (A : Set T) : (↑(members A) : Set T) = A := by
  ext
  exact mem_members

private theorem size_coe (B : Finset T) : auxSize (↑B : Set T) = B.card := by
  classical
  change Nat.card ↥B = B.card
  simp [Nat.card_eq_fintype_card]

private theorem members_card (A : Set T) : (members A).card = auxSize A := by
  calc
    _ = auxSize (↑(members A) : Set T) := (size_coe _).symm
    _ = _ := by rw [coe_members]

private theorem size_univ : auxSize (Set.univ : Set T) = Fintype.card T := by
  classical
  rw [← members_card]
  simp [members]

private theorem size_one (a : T) : auxSize ({a} : Set T) = 1 := by
  classical
  simpa only [Finset.coe_singleton, Finset.card_singleton] using size_coe ({a} : Finset T)

private theorem members_mono {A B : Set T} (h : A ⊆ B) : members A ⊆ members B :=
  fun _ ha => mem_members.mpr (h (mem_members.mp ha))

private theorem aux_mono {A B : Set T} (h : A ⊆ B) : auxSize A ≤ auxSize B := by
  simpa only [members_card] using Finset.card_le_card (members_mono h)

theorem slice_count (j : ℕ) : Nat.card (Slice T j) = (Fintype.card T).choose j := by
  classical
  let B := (Finset.univ : Finset T).powersetCard j
  let e : Slice T j ≃ ↥B :=
    { toFun := fun A => ⟨members A.val, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (members_card _).trans A.2⟩⟩
      invFun := fun b => ⟨(↑b.val : Set T),
        (size_coe _).trans (Finset.mem_powersetCard.mp b.2).2⟩
      left_inv := fun A => Subtype.ext (coe_members A.val)
      right_inv := by
        intro b
        apply Subtype.ext
        change members (↑b.val : Set T) = b.val
        ext
        exact mem_members }
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card, B]

end BooleanCount

theorem cell_count (F V T : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Fintype T] (i j : ℕ) :
    Nat.card (Cell F V T i j) = Nat.card (Spaces F V i) * (Fintype.card T).choose j := by
  let e : Cell F V T i j ≃ Spaces F V i × Slice T j :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, slice_count]

/- A chart identifies an entire lower interval, keeping both coordinates of
   the rank. It can therefore be used for cells and for flags of any length. -/
structure Chart (F V T : Type*) [Field F] [AddCommGroup V] [Module F V]
    {W Y : Type*} [AddCommGroup W] [Module F W] (z : Box F W Y) where
  iso : Box F V T ≃o Set.Iic z
  dim_map (x) : Module.finrank F (iso x).val.1 = Module.finrank F x.1
  size_map (x) : auxSize (iso x).val.2 = auxSize x.2

section Charts

variable {F V W T Y : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

private def push (f : V →ₗ[F] W) (g : T → Y) (x : Box F V T) : Box F W Y :=
  (x.1.map f, g '' x.2)

private def pull (f : V →ₗ[F] W) (g : T → Y) (x : Box F W Y) : Box F V T :=
  (x.1.comap f, g ⁻¹' x.2)

private theorem push_mono (f : V →ₗ[F] W) (g : T → Y) : Monotone (push f g) := by
  intro x y h
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, h.1 hv, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, h.2 ht, rfl⟩

private theorem pull_mono (f : V →ₗ[F] W) (g : T → Y) : Monotone (pull f g) :=
  fun _ _ h => ⟨fun _ hv => h.1 hv, fun _ ht => h.2 ht⟩

private theorem pull_push (f : V →ₗ[F] W) (g : T → Y)
    (hf : Function.Injective f) (hg : Function.Injective g) (x : Box F V T) :
    pull f g (push f g x) = x := by
  apply Prod.ext
  · apply le_antisymm
    · rintro v ⟨u, hu, he⟩
      exact hf he ▸ hu
    · intro v hv
      exact ⟨v, hv, rfl⟩
  · apply le_antisymm
    · rintro t ⟨u, hu, he⟩
      exact hg he ▸ hu
    · intro t ht
      exact ⟨t, ht, rfl⟩

private theorem push_pull (f : V →ₗ[F] W) (g : T → Y) (x : Box F W Y)
    (hx : x ≤ (f.range, Set.range g)) : push f g (pull f g x) = x := by
  apply Prod.ext
  · apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hv
    · intro w hw
      obtain ⟨v, rfl⟩ := hx.1 hw
      exact ⟨v, hw, rfl⟩
  · apply le_antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ht
    · intro y hy
      obtain ⟨t, rfl⟩ := hx.2 hy
      exact ⟨t, hy, rfl⟩

private theorem dim_image (f : V →ₗ[F] W) (hf : Function.Injective f) (U : Submodule F V) :
    Module.finrank F (U.map f) = Module.finrank F U := by
  let k : U →ₗ[F] U.map f :=
    (f.comp U.subtype).codRestrict (U.map f) (fun x => ⟨x.val, x.2, rfl⟩)
  have hk : Function.Bijective k := by
    constructor
    · intro x y h
      exact Subtype.ext (hf (congrArg Subtype.val h))
    · rintro ⟨w, v, hv, he⟩
      exact ⟨⟨v, hv⟩, Subtype.ext he⟩
  exact (LinearEquiv.ofBijective k hk).finrank_eq.symm

private theorem size_image (g : T → Y) (hg : Function.Injective g) (A : Set T) :
    auxSize (g '' A) = auxSize A := by
  let k : A → ↥(g '' A) := fun x => ⟨g x.val, x.val, x.property, rfl⟩
  have hk : Function.Bijective k := by
    constructor
    · intro x y h
      exact Subtype.ext (hg (congrArg Subtype.val h))
    · rintro ⟨y, t, ht, he⟩
      exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective k hk)).symm

private def imageChart (f : V →ₗ[F] W) (g : T → Y)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Chart F V T ((f.range, Set.range g) : Box F W Y) := by
  let e : Box F V T ≃o Set.Iic ((f.range, Set.range g) : Box F W Y) :=
    { toFun := fun x => ⟨push f g x, by
        constructor
        · rintro _ ⟨v, _, rfl⟩
          exact ⟨v, rfl⟩
        · rintro _ ⟨t, _, rfl⟩
          exact ⟨t, rfl⟩⟩
      invFun := fun x => pull f g x.val
      left_inv := pull_push f g hf hg
      right_inv := fun x => Subtype.ext (push_pull f g x.val x.2)
      map_rel_iff' := by
        intro x y
        change push f g x ≤ push f g y ↔ x ≤ y
        constructor
        · intro h
          simpa only [pull_push f g hf hg] using pull_mono f g h
        · exact fun h => push_mono f g h }
  exact ⟨e, fun x => dim_image f hf x.1, fun x => size_image g hg x.2⟩

private def standardChart [FiniteDimensional F W] [Fintype Y] (z : Box F W Y) :
    Chart F (Fin (Module.finrank F z.1) → F) (Fin (auxSize z.2)) z := by
  classical
  let L : (Fin (Module.finrank F z.1) → F) ≃ₗ[F] z.1 := (Module.finBasis F z.1).equivFun.symm
  let f := z.1.subtype.comp L.toLinearMap
  let E : Fin (auxSize z.2) ≃ z.2 := by
    change Fin (Nat.card z.2) ≃ z.2
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.equivFin _).symm
  let g := fun t => (E t).val
  have hr : f.range = z.1 := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact (L v).2
    · intro w hw
      obtain ⟨v, hv⟩ := L.surjective ⟨w, hw⟩
      exact ⟨v, congrArg Subtype.val hv⟩
  have hs : Set.range g = z.2 := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact (E t).2
    · intro hy
      obtain ⟨t, ht⟩ := E.surjective ⟨y, hy⟩
      exact ⟨t, congrArg Subtype.val ht⟩
  have he : ((f.range, Set.range g) : Box F W Y) = z := Prod.ext hr hs
  exact he ▸ imageChart f g (fun _ _ h => L.injective (Subtype.ext h))
    (fun _ _ h => E.injective (Subtype.ext h))

private def chartCells {z : Box F W Y} (C : Chart F V T z) (i j : ℕ) :
    Cell F V T i j ≃ {x : Cell F W Y i j // x.val ≤ z} where
  toFun x := ⟨⟨(C.iso x.val).val, (C.dim_map _).trans x.2.1,
    (C.size_map _).trans x.2.2⟩, (C.iso x.val).2⟩
  invFun y := by
    let x := C.iso.symm ⟨y.val.val, y.2⟩
    have he : (C.iso x).val = y.val.val := congrArg Subtype.val (C.iso.apply_symm_apply _)
    exact ⟨x, (C.dim_map x).symm.trans (by rw [he]; exact y.val.2.1),
      (C.size_map x).symm.trans (by rw [he]; exact y.val.2.2)⟩
  left_inv x := Subtype.ext (C.iso.symm_apply_apply _)
  right_inv y := Subtype.ext (Subtype.ext (congrArg Subtype.val (C.iso.apply_symm_apply _)))

private theorem chart_weight {z : Box F W Y} (C : Chart F V T z) (x : Box F V T) :
    wt F (C.iso x).val = wt F x := by simp only [wt, C.dim_map, C.size_map]

private def chartFlags {z : Box F W Y} (C : Chart F V T z) {n : ℕ} (r : Fin n → ℕ) :
    Flags (fun x : Box F V T => wt F x) r ≃
      {c : Flags (fun x : Box F W Y => wt F x) r // ∀ i, c.val i ≤ z} where
  toFun c := ⟨⟨fun i => (C.iso (c.val i)).val, fun _ _ h => C.iso.strictMono (c.2.1 h),
    fun i => (chart_weight C _).trans (c.2.2 i)⟩, fun i => (C.iso (c.val i)).2⟩
  invFun c :=
    let y : Fin n → Set.Iic z := fun i => ⟨c.val.val i, c.2 i⟩
    ⟨fun i => C.iso.symm (y i),
      fun i j h => C.iso.symm.strictMono (show y i < y j from c.val.2.1 h),
      fun i => (chart_weight C (C.iso.symm (y i))).symm.trans (by
        rw [C.iso.apply_symm_apply]; exact c.val.2.2 i)⟩
  left_inv c := Subtype.ext (funext fun _ => C.iso.symm_apply_apply _)
  right_inv c := Subtype.ext (Subtype.ext (funext fun _ =>
    congrArg Subtype.val (C.iso.apply_symm_apply _)))

end Charts

abbrev Params (K : Type*) := K × K × K × K

def value {K : Type*} [Field K] (q : ℕ) (c : Params K) (t : K) : K :=
  c.2.1 * t + c.2.2.1 * t ^ q + c.2.2.2 * t ^ (q ^ 2) + c.1 * t ^ (q ^ 3)

section Geometry

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]

abbrev Ambient := Box F (K × K) K

def block (c : Params K) : Ambient F K :=
  (Submodule.span F (Set.range fun t : K => (t, value (Fintype.card F) c t)), {c.1})

def generator (x : Ambient F K) : Prop :=
  wt F x < 4 ∨
    (wt F x = 4 ∧ ¬ ∃ c, x ≤ block F K c) ∨ ∃ c, x = block F K c

abbrev Flat := Closed (generator F K)

def flatRank (x : Flat F K) : ℕ := by
  classical
  exact if x.val = ⊤ then 5 else min 4 (wt F x.val)

private def lowFlat (x : Ambient F K) (h : wt F x < 4) : Flat F K :=
  ⟨x, hull_of_generator (generator F K) (Or.inl h)⟩

def blockFlat (c : Params K) : Flat F K :=
  ⟨block F K c, hull_of_generator (generator F K) (Or.inr (Or.inr ⟨c, rfl⟩))⟩

end Geometry

abbrev Quartic (F : Type*) [Field F] [Fintype F] :=
  (Polynomial.X ^ (Fintype.card F ^ 4) - Polynomial.X : Polynomial F).SplittingField

abbrev Family (F : Type*) [Field F] [Fintype F] := Flat F (Quartic F)

def A (F : Type*) [Field F] (d t : ℕ) {n : ℕ} (r : Fin n → ℕ) : ℕ :=
  Nat.card (Flags (fun x : Box F (Fin d → F) (Fin t) => wt F x) r)

section LowRanks

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] [Fintype K]

private theorem top_large (hm : 4 < Fintype.card K) : 4 < wt F (⊤ : Ambient F K) := by
  change 4 < Module.finrank F (⊤ : Submodule F (K × K)) + auxSize (Set.univ : Set K)
  rw [size_univ]
  omega

theorem low_rank_iff (hm : 4 < Fintype.card K) {s : ℕ} (hs : s < 4) (x : Flat F K) :
    flatRank F K x = s ↔ wt F x.val = s := by
  classical
  have ht := top_large F K hm
  by_cases hx : x.val = ⊤
  · rw [flatRank, if_pos hx, hx]
    omega
  · rw [flatRank, if_neg hx]
    omega

def lowFlagEquiv (hm : 4 < Fintype.card K) {n : ℕ} (r : Fin n → ℕ)
    (hr : ∀ i, r i < 4) :
    Flags (flatRank F K) r ≃ Flags (fun x : Ambient F K => wt F x) r where
  toFun c := ⟨fun i => (c.val i).val, fun _ _ h => c.2.1 h,
    fun i => (low_rank_iff F K hm (hr i) _).mp (c.2.2 i)⟩
  invFun c :=
    let f := fun i => lowFlat F K (c.val i) ((c.2.2 i) ▸ hr i)
    ⟨f, fun _ _ h => c.2.1 h,
      fun i => (low_rank_iff F K hm (hr i) (f i)).mpr (c.2.2 i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem low_flag_count (hm : 4 < Fintype.card K) {n : ℕ} (r : Fin n → ℕ)
    (hr : ∀ i, r i < 4) :
    Nat.card (Flags (flatRank F K) r) =
      Nat.card (Flags (fun x : Ambient F K => wt F x) r) :=
  Nat.card_congr (lowFlagEquiv F K hm r hr)

theorem prefix_count [FiniteDimensional F K] (hm : 4 < Fintype.card K)
    (H : Flat F K) {n : ℕ} (r : Fin n → ℕ) (hr : ∀ i, r i < 4) :
    Nat.card {c : Flags (flatRank F K) r // ∀ i, c.val i ≤ H} =
      A F (Module.finrank F H.val.1) (auxSize H.val.2) r := by
  let e : {c : Flags (flatRank F K) r // ∀ i, c.val i ≤ H} ≃
      {c : Flags (fun x : Ambient F K => wt F x) r // ∀ i, c.val i ≤ H.val} :=
    { toFun := fun c => ⟨lowFlagEquiv F K hm r hr c.val, c.2⟩
      invFun := fun c => ⟨(lowFlagEquiv F K hm r hr).symm c.val, c.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact Nat.card_congr (e.trans (chartFlags (standardChart H.val) r).symm)

private def splitLayer (hm : 4 < Fintype.card K) (s : ℕ) (hs : s < 4) :
    {x : Flat F K // flatRank F K x = s} ≃
      Σ i : Fin (s + 1), Spaces F (K × K) i.val × Slice K (s - i.val) where
  toFun x := by
    let U := x.val.val.1
    let B := x.val.val.2
    have hw : Module.finrank F U + auxSize B = s :=
      (low_rank_iff F K hm hs x.val).mp x.2
    exact ⟨⟨Module.finrank F U, by omega⟩, ⟨U, rfl⟩, ⟨B, by dsimp; omega⟩⟩
  invFun := by
    rintro ⟨i, ⟨U, hU⟩, ⟨B, hB⟩⟩
    have hw : wt F (U, B) = s := by
      change Module.finrank F U + auxSize B = s
      rw [hU, hB]
      have := i.isLt
      omega
    let x := lowFlat F K (U, B) (hw ▸ hs)
    exact ⟨x, (low_rank_iff F K hm hs x).mpr hw⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨U, hU⟩, ⟨B, hB⟩⟩
    change Module.finrank F U = i at hU
    subst i
    rfl

theorem low_singleton_count (hm : 4 < Fintype.card K) (s : ℕ) (hs : s < 4) :
    Nat.card {x : Flat F K // flatRank F K x = s} =
      ∑ i : Fin (s + 1), Nat.card (Spaces F (K × K) i.val) *
        (Fintype.card K).choose (s - i.val) := by
  classical
  letI : Finite (Submodule F (K × K)) :=
    Finite.of_injective (fun U : Submodule F (K × K) => (U : Set (K × K)))
      SetLike.coe_injective
  letI : Fintype (Submodule F (K × K)) := Fintype.ofFinite _
  letI : Fintype (Set K) := Fintype.ofFinite _
  have h (j : ℕ) : Fintype.card (Slice K j) = (Fintype.card K).choose j := by
    simpa only [Nat.card_eq_fintype_card] using (slice_count (T := K) j)
  rw [Nat.card_congr (splitLayer F K hm s hs)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod, h]

end LowRanks

section LineCount

variable (F V : Type*) [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V]

private theorem vector_card : Fintype.card V = Fintype.card F ^ Module.finrank F V :=
  Module.card_eq_pow_finrank

private theorem zero_spaces : Nat.card (Spaces F V 0) = 1 := by
  let e : Spaces F V 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⊥, by simp⟩
      left_inv := fun U => Subtype.ext (by
        apply Submodule.eq_of_le_of_finrank_le bot_le
        simp [U.2])
      right_inv := fun _ => rfl }
  simpa using Nat.card_congr e

private theorem line_dim {v : V} (hv : v ≠ 0) :
    Module.finrank F (Submodule.span F ({v} : Set V)) = 1 :=
  finrank_span_singleton hv

private def partitionNonzero :
    {v : V // v ≠ 0} ≃ Σ L : Spaces F V 1, {v : L.val // v ≠ 0} where
  toFun v :=
    ⟨⟨Submodule.span F {v.val}, line_dim F V v.2⟩,
      ⟨⟨v.val, Submodule.subset_span (by simp)⟩, fun h => v.2 (congrArg Subtype.val h)⟩⟩
  invFun := fun ⟨_, v⟩ => ⟨v.val.val, fun h => v.2 (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨U, hU⟩, ⟨⟨v, hv⟩, hn⟩⟩
    have hn' : v ≠ 0 := fun h => hn (Subtype.ext h)
    have hle : Submodule.span F ({v} : Set V) ≤ U :=
      Submodule.span_le.mpr (by simpa using hv)
    have he : Submodule.span F ({v} : Set V) = U :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [line_dim F V hn', hU])
    subst U
    rfl

private theorem nonzero_card (T : Type*) [Zero T] [Fintype T] [DecidableEq T] :
    Fintype.card {v : T // v ≠ 0} = Fintype.card T - 1 := by
  let e : {v : T // v ≠ 0} ≃ ↥((Finset.univ : Finset T).erase 0) :=
    { toFun := fun v => ⟨v.val, by simp [v.2]⟩
      invFun := fun v => ⟨v.val, (Finset.mem_erase.mp v.2).1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr e]
  simp

theorem one_spaces :
    Nat.card (Spaces F V 1) = (Fintype.card V - 1) / (Fintype.card F - 1) := by
  classical
  letI : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V => (U : Set V)) SetLike.coe_injective
  letI : Fintype (Submodule F V) := Fintype.ofFinite _
  have hf (L : Spaces F V 1) :
      Fintype.card {v : L.val // v ≠ 0} = Fintype.card F - 1 := by
    rw [nonzero_card, vector_card F L.val, L.2, pow_one]
  have hc : Fintype.card V - 1 = Nat.card (Spaces F V 1) * (Fintype.card F - 1) := by
    calc
      _ = Fintype.card {v : V // v ≠ 0} := (nonzero_card V).symm
      _ = Fintype.card (Σ L : Spaces F V 1, {v : L.val // v ≠ 0}) :=
        Fintype.card_congr (partitionNonzero F V)
      _ = _ := by simp [Fintype.card_sigma, hf, Nat.card_eq_fintype_card]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [hc, Nat.mul_div_cancel _ (by omega : 0 < Fintype.card F - 1)]

end LineCount

section QuarticCard

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [FiniteDimensional F K] (hd : Module.finrank F K = 4)

private theorem quartic_card : Fintype.card K = Fintype.card F ^ 4 := by
  simpa only [hd] using vector_card F K

private theorem quartic_large : 4 < Fintype.card K := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [quartic_card F K hd]
  calc
    4 < 2 ^ 4 := by decide
    _ ≤ Fintype.card F ^ 4 := by gcongr <;> omega

private theorem params_card : Nat.card (Params K) = Fintype.card F ^ 16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, quartic_card F K hd]
  ring

theorem quartic_rank_one :
    Nat.card {x : Flat F K // flatRank F K x = 1} =
      (Fintype.card F ^ 8 - 1) / (Fintype.card F - 1) + Fintype.card F ^ 4 := by
  have hv : Fintype.card (K × K) = Fintype.card F ^ 8 := by
    rw [Fintype.card_prod, quartic_card F K hd]
    ring
  have h1 := one_spaces F (K × K)
  rw [hv] at h1
  rw [low_singleton_count F K (quartic_large F K hd) 1 (by decide), Fin.sum_univ_two]
  change Nat.card (Spaces F (K × K) 0) * (Fintype.card K).choose 1 +
    Nat.card (Spaces F (K × K) 1) * (Fintype.card K).choose 0 = _
  rw [zero_spaces F (K × K), h1]
  simp [quartic_card F K hd, Nat.add_comm]

end QuarticCard

section Agreement

variable {K : Type*} [Field K]

private def poly2 (q : ℕ) (u v w : K) : Polynomial K :=
  Polynomial.monomial 1 u + Polynomial.monomial q v + Polynomial.monomial (q ^ 2) w

private def poly3 (q : ℕ) (a u v w : K) : Polynomial K :=
  poly2 q u v w + Polynomial.monomial (q ^ 3) a

private theorem pow_step {q : ℕ} (hq : 1 < q) (i : ℕ) : q ^ i < q ^ (i + 1) := by
  calc
    q ^ i = q ^ i * 1 := (mul_one _).symm
    _ < q ^ i * q := Nat.mul_lt_mul_of_pos_left hq (pow_pos (by omega : 0 < q) _)
    _ = _ := (pow_succ _ _).symm

private theorem degSum {f g : Polynomial K} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) : (f + g).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le hf hg)

private theorem rootBound {f : Polynomial K} (hf : f ≠ 0) {S : Finset K}
    (hs : ∀ t ∈ S, f.eval t = 0) : S.card ≤ f.natDegree := by
  classical
  have hsub : S ⊆ f.roots.toFinset := by
    intro t ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr (hs t ht))
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))

theorem agreement_bound [Fintype K] (q : ℕ) (hq : 1 < q)
    (c d : Params K) (hne : c ≠ d) :
    auxSize {t : K | value q c t = value q d t} ≤ q ^ 3 ∧
      (c.1 = d.1 → auxSize {t : K | value q c t = value q d t} ≤ q ^ 2) := by
  classical
  rcases c with ⟨a, u, v, w⟩
  rcases d with ⟨a', u', v', w'⟩
  have h2 : q < q ^ 2 := by simpa using pow_step hq 1
  have h3 : q ^ 2 < q ^ 3 := pow_step hq 2
  have h12 := hq.trans h2
  have h13 := h12.trans h3
  have h23 := h2.trans h3
  let f := poly3 q (a - a') (u - u') (v - v') (w - w')
  have hf : f ≠ 0 := by
    intro he
    have hc (i : ℕ) : f.coeff i = 0 := by simp [he]
    have ha := hc (q ^ 3)
    have hu := hc 1
    have hv := hc q
    have hw := hc (q ^ 2)
    simp only [f, poly3, poly2, Polynomial.coeff_add, Polynomial.coeff_monomial,
      if_pos rfl, if_neg hq.ne, if_neg hq.ne', if_neg h2.ne, if_neg h2.ne',
      if_neg h3.ne, if_neg h3.ne', if_neg h12.ne, if_neg h12.ne',
      if_neg h13.ne, if_neg h13.ne', if_neg h23.ne, if_neg h23.ne',
      add_zero, zero_add, sub_eq_zero] at ha hu hv hw
    exact hne (by rw [ha, hu, hv, hw])
  have hroot : auxSize {t : K | value q (a,u,v,w) t = value q (a',u',v',w') t} ≤
      f.natDegree := by
    rw [← members_card]
    apply rootBound hf
    intro t ht
    have he := mem_members.mp ht
    change u * t + v * t ^ q + w * t ^ (q ^ 2) + a * t ^ (q ^ 3) =
      u' * t + v' * t ^ q + w' * t ^ (q ^ 2) + a' * t ^ (q ^ 3) at he
    simp only [f, poly3, poly2, Polynomial.eval_add, Polynomial.eval_monomial, pow_one]
    linear_combination he
  have hterm (i : ℕ) (b : K) : (Polynomial.monomial i b).natDegree ≤ i :=
    Polynomial.natDegree_monomial_le b
  have hd : (poly2 q (u - u') (v - v') (w - w')).natDegree ≤ q ^ 2 :=
    degSum (degSum ((hterm 1 _).trans h12.le) ((hterm q _).trans h2.le)) (hterm _ _)
  constructor
  · exact hroot.trans (degSum (hd.trans h3.le) (hterm _ _))
  · intro he
    change a = a' at he
    apply hroot.trans
    simpa only [f, poly3, he, sub_self, map_zero, add_zero] using hd

end Agreement

section Graph

private theorem powCharAdd (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (e : ℕ) (x y : K) : (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [pow_succ p e, pow_mul, ih]
    exact (frobenius K p).map_add _ _

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]

private theorem scalar_fixed (e : ℕ) (c : F) :
    (algebraMap F K c) ^ (Fintype.card F ^ e) = algebraMap F K c := by
  have hc : (algebraMap F K c) ^ Fintype.card F = algebraMap F K c := by
    rw [← map_pow]
    exact congrArg (algebraMap F K) (FiniteField.pow_card c)
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ (Fintype.card F) e, pow_mul, ih, hc]

variable (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p ^ n)
include hq

private def linearPower (i : ℕ) : K →ₗ[F] K where
  toFun t := t ^ (Fintype.card F ^ i)
  map_add' x y := by
    rw [hq, ← pow_mul]
    exact powCharAdd K p (n * i) x y
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, scalar_fixed F K]

private def graphLinear (c : Params K) : K →ₗ[F] K × K :=
  (LinearMap.id : K →ₗ[F] K).prod
    (c.2.1 • (LinearMap.id : K →ₗ[F] K) + c.2.2.1 • linearPower F K p n hq 1 +
      c.2.2.2 • linearPower F K p n hq 2 + c.1 • linearPower F K p n hq 3)

private theorem graphLinear_apply (c : Params K) (t : K) :
    graphLinear F K p n hq c t = (t, value (Fintype.card F) c t) := by
  change (t, c.2.1 * t + c.2.2.1 * t ^ (Fintype.card F ^ 1) +
    c.2.2.2 * t ^ (Fintype.card F ^ 2) + c.1 * t ^ (Fintype.card F ^ 3)) = _
  rw [pow_one]
  rfl

private theorem graph_inj (c : Params K) : Function.Injective (graphLinear F K p n hq c) :=
  fun _ _ h => congrArg Prod.fst h

private theorem block_range (c : Params K) :
    (block F K c).1 = (graphLinear F K p n hq c).range := by
  let f := graphLinear F K p n hq c
  have he : (Set.range fun t : K => (t, value (Fintype.card F) c t)) =
      (f.range : Set (K × K)) := by
    change _ = Set.range (fun t : K => graphLinear F K p n hq c t)
    simp only [graphLinear_apply]
  change Submodule.span F _ = f.range
  rw [he]
  exact Submodule.span_eq f.range

theorem block_mem (c : Params K) (x y : K) :
    (x, y) ∈ (block F K c).1 ↔ y = value (Fintype.card F) c x := by
  rw [block_range F K p n hq]
  constructor
  · rintro ⟨t, ht⟩
    rw [graphLinear_apply] at ht
    have htx : t = x := congrArg Prod.fst ht
    subst x
    exact (congrArg Prod.snd ht).symm
  · intro h
    exact ⟨x, by rw [graphLinear_apply, h]⟩

theorem block_dimension (c : Params K) :
    Module.finrank F (block F K c).1 = Module.finrank F K := by
  rw [block_range F K p n hq]
  exact (LinearEquiv.ofInjective _ (graph_inj F K p n hq c)).finrank_eq.symm

private def blockChart (c : Params K) : Chart F K Unit (block F K c) := by
  let g := fun _ : Unit => c.1
  have he : (((graphLinear F K p n hq c).range, Set.range g) : Ambient F K) = block F K c := by
    apply Prod.ext (block_range F K p n hq c).symm
    change Set.range (fun _ : Unit => c.1) = {c.1}
    ext t
    simp
  exact he ▸ imageChart (graphLinear F K p n hq c) g (graph_inj F K p n hq c)
    (fun _ _ _ => Subsingleton.elim _ _)

variable [Fintype K] [FiniteDimensional F K]

private theorem block_weight (hd : Module.finrank F K = 4) (c : Params K) :
    wt F (block F K c) = 5 := by
  change Module.finrank F (block F K c).1 + auxSize ({c.1} : Set K) = 5
  rw [block_dimension F K p n hq, hd, size_one]

theorem block_rank (hd : Module.finrank F K = 4) (c : Params K) :
    flatRank F K (blockFlat F K c) = 4 := by
  classical
  have hne : (blockFlat F K c).val ≠ ⊤ := by
    intro he
    have hh := congrArg Prod.snd he
    change ({c.1} : Set K) = Set.univ at hh
    have hx : c.1 + 1 ∈ ({c.1} : Set K) := by
      simpa only [hh] using (Set.mem_univ (c.1 + 1))
    simpa using hx
  rw [flatRank, if_neg hne]
  change min 4 (wt F (block F K c)) = 4
  rw [block_weight F K p n hq hd]
  decide

/-- This bound includes the auxiliary coordinate; it is not just the
    polynomial root bound for the geometric coordinates. -/
theorem common_block_weight {c d : Params K} (hne : c ≠ d) {x : Ambient F K}
    (hc : x ≤ block F K c) (hd : x ≤ block F K d) : wt F x ≤ 3 := by
  classical
  let q := Fintype.card F
  have hq' : 1 < q := Fintype.one_lt_card
  let B := {t : K | value q c t = value q d t}
  have yc (z : x.1) : z.val.2 = value q c z.val.1 :=
    (block_mem F K p n hq c _ _).mp (hc.1 z.2)
  have yd (z : x.1) : z.val.2 = value q d z.val.1 :=
    (block_mem F K p n hq d _ _).mp (hd.1 z.2)
  let f : x.1 → B := fun z => ⟨z.val.1, (yc z).symm.trans (yd z)⟩
  have hf : Function.Injective f := by
    intro z w he
    have h1 : z.val.1 = w.val.1 := congrArg Subtype.val he
    exact Subtype.ext (Prod.ext h1 (by rw [yc z, yc w, h1]))
  have hcard : q ^ Module.finrank F x.1 ≤ auxSize B := by
    change Fintype.card F ^ Module.finrank F x.1 ≤ Nat.card B
    rw [← vector_card F x.1, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf
  have dim_le (k : ℕ) (h : auxSize B ≤ q ^ k) : Module.finrank F x.1 ≤ k := by
    by_contra! hn
    have hh : q ^ k < q ^ Module.finrank F x.1 := by
      first | exact (pow_right_strictMono₀ hq') hn | exact Nat.pow_lt_pow_right hq' hn | gcongr
    exact (not_lt_of_ge (hcard.trans h)) hh
  have hb := agreement_bound q hq' c d hne
  change Module.finrank F x.1 + auxSize x.2 ≤ 3
  by_cases ha : c.1 = d.1
  · have h2 := dim_le 2 (hb.2 ha)
    have h1 : auxSize x.2 ≤ 1 := (aux_mono hc.2).trans_eq (size_one c.1)
    omega
  · have h3 := dim_le 3 hb.1
    have he : x.2 = ∅ := by
      ext t
      constructor
      · intro ht
        have h1 : t = c.1 := hc.2 ht
        have h2 : t = d.1 := hd.2 ht
        exact (ha (h1.symm.trans h2)).elim
      · intro ht
        exact False.elim ht
    rw [he]
    simpa [auxSize] using h3

theorem block_injective (hd : Module.finrank F K = 4) : Function.Injective (blockFlat F K) := by
  intro c d h
  have he : block F K c = block F K d := congrArg Subtype.val h
  by_contra hn
  have hh := common_block_weight F K p n hq hn (le_refl (block F K c)) he.le
  rw [block_weight F K p n hq hd] at hh
  omega

theorem block_count (hd : Module.finrank F K = 4) :
    Nat.card (Set.range (blockFlat F K)) = Fintype.card F ^ 16 := by
  let e := Equiv.ofInjective (blockFlat F K) (block_injective F K p n hq hd)
  exact (Nat.card_congr e).symm.trans (params_card F K hd)

end Graph

section Classification

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]

private theorem weight_mono {x y : Ambient F K} (h : x ≤ y) : wt F x ≤ wt F y :=
  Nat.add_le_add (Submodule.finrank_mono h.1) (aux_mono h.2)

private theorem eq_of_weight {x y : Ambient F K} (h : x ≤ y) (hw : wt F y ≤ wt F x) :
    x = y := by
  have hd := Submodule.finrank_mono h.1
  have hs := aux_mono h.2
  change Module.finrank F y.1 + auxSize y.2 ≤ Module.finrank F x.1 + auxSize x.2 at hw
  apply Prod.ext (Submodule.eq_of_le_of_finrank_le h.1 (by omega))
  have he : members x.2 = members y.2 :=
    Finset.eq_of_subset_of_card_le (members_mono h.2) (by rw [members_card, members_card]; omega)
  simpa only [coe_members] using congrArg (fun b : Finset K => (b : Set K)) he

variable (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p ^ n)
include hq

/-- Taking arbitrary intersections in the lattice construction introduces no
    additional proper flats. -/
theorem flat_cases (x : Flat F K) : x.val = ⊤ ∨ generator F K x.val := by
  classical
  by_cases hg : generator F K x.val
  · exact Or.inr hg
  have hl : ¬ wt F x.val < 4 := fun h => hg (Or.inl h)
  have above (z : Ambient F K) (hz : generator F K z) (hle : x.val ≤ z) :
      ∃ c, z = block F K c := by
    rcases hz with h | h | h
    · have hm := weight_mono F K hle
      omega
    · have hz4 := h.1
      have he := eq_of_weight F K hle (by omega)
      exact (hg (he.symm ▸ (show generator F K z from Or.inr (Or.inl h)))).elim
    · exact h
  by_cases hex : ∃ c, x.val ≤ block F K c
  · obtain ⟨c, hc⟩ := hex
    have he : x.val = block F K c := by
      apply le_antisymm hc
      calc
        block F K c ≤ hull (generator F K) x.val := by
          apply le_sInf
          intro z hz
          obtain ⟨d, rfl⟩ := above z hz.1 hz.2
          have hcd : c = d := by
            by_contra hn
            have hh := common_block_weight F K p n hq hn hc hz.2
            omega
          rw [hcd]
        _ = x.val := x.2
    exact Or.inr (Or.inr (Or.inr ⟨c, he⟩))
  · left
    apply top_unique
    calc
      ⊤ ≤ hull (generator F K) x.val := by
        apply le_sInf
        intro z hz
        obtain ⟨c, rfl⟩ := above z hz.1 hz.2
        exact (hex ⟨c, hz.2⟩).elim
      _ = x.val := x.2

theorem rank_four_iff (hd : Module.finrank F K = 4) (x : Flat F K) :
    flatRank F K x = 4 ↔
      (wt F x.val = 4 ∧ ¬ ∃ c, x.val ≤ block F K c) ∨ ∃ c, x.val = block F K c := by
  classical
  constructor
  · intro hx
    rcases flat_cases F K p n hq x with he | hl | ho | hb
    · simp [flatRank, he] at hx
    · have hh := (low_rank_iff F K (quartic_large F K hd) hl x).mpr rfl
      omega
    · exact Or.inl ho
    · exact Or.inr hb
  · rintro (⟨hw, _⟩ | ⟨c, hc⟩)
    · have ht := top_large F K (quartic_large F K hd)
      have hn : x.val ≠ ⊤ := fun he => by rw [he] at hw; omega
      simp [flatRank, hn, hw]
    · have he : x = blockFlat F K c := Subtype.ext hc
      rw [he]
      exact block_rank F K p n hq hd c

private theorem old_not_captured (hd : Module.finrank F K = 4) (x : Flat F K)
    (hw : wt F x.val = 4) : ¬ ∃ c, x.val ≤ block F K c := by
  rcases flat_cases F K p n hq x with he | hl | ho | ⟨c, hc⟩
  · have ht := top_large F K (quartic_large F K hd)
    rw [he] at hw
    omega
  · omega
  · exact ho.2
  · rw [hc, block_weight F K p n hq hd] at hw
    omega

end Classification

/- Count the deleted cells by incidence with a block. The projection from
   incidences to deleted cells is bijective only in total weight four. -/
private def disjointUnionEquiv {X C : Type*} (P : X → C → Prop)
    (hu : ∀ x c d, P x c → P x d → c = d) :
    (Σ c, {x : X // P x c}) ≃ {x : X // ∃ c, P x c} := by
  let f : (Σ c, {x : X // P x c}) → {x : X // ∃ c, P x c} :=
    fun s => ⟨s.2.val, s.1, s.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c, x, hx⟩ ⟨d, y, hy⟩ he
    have ex : x = y := congrArg Subtype.val he
    subst y
    have ec := hu x c d hx hy
    subst d
    rfl
  · rintro ⟨x, c, hc⟩
    exact ⟨⟨c, x, hc⟩, rfl⟩

private theorem complement_count {X : Type*} [Finite X] (P : X → Prop) :
    Nat.card {x : X // ¬ P x} = Nat.card X - Nat.card {x : X // P x} := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum] at h
  omega

section Table

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]
  (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p ^ n)
include hq

private def capturedEquiv (i j : ℕ) (hij : i + j = 4) :
    Params K × Cell F K Unit i j ≃
      {x : Cell F (K × K) K i j // ∃ c, x.val ≤ block F K c} := by
  let e (c : Params K) := chartCells (blockChart F K p n hq c) i j
  let E : Params K × Cell F K Unit i j ≃
      Σ c : Params K, {x : Cell F (K × K) K i j // x.val ≤ block F K c} :=
    { toFun := fun z => ⟨z.1, e z.1 z.2⟩
      invFun := fun z => (z.1, (e z.1).symm z.2)
      left_inv := by rintro ⟨c, x⟩; simp
      right_inv := by rintro ⟨c, x⟩; simp }
  apply E.trans
  apply disjointUnionEquiv (fun x c => x.val ≤ block F K c)
  intro x c d hc hd
  by_contra hn
  have hh := common_block_weight F K p n hq hn hc hd
  rw [wt, x.2.1, x.2.2, hij] at hh
  omega

theorem captured_count (hd : Module.finrank F K = 4) (i j : ℕ) (hij : i + j = 4) :
    Nat.card {x : Cell F (K × K) K i j // ∃ c, x.val ≤ block F K c} =
      Fintype.card F ^ 16 * (Nat.card (Spaces F K i) * Nat.choose 1 j) := by
  rw [← Nat.card_congr (capturedEquiv F K p n hq i j hij), Nat.card_prod,
    params_card F K hd, cell_count]
  simp

/-- Uniform formula for all five old hyperplane rows. In particular the
    correction vanishes when there are two or more auxiliary points. -/
theorem old_hyperplane_count (hd : Module.finrank F K = 4) (i j : ℕ) (hij : i + j = 4) :
    Nat.card {x : Flat F K // Module.finrank F x.val.1 = i ∧ auxSize x.val.2 = j} =
      Nat.card (Spaces F (K × K) i) * (Fintype.card K).choose j -
        Fintype.card F ^ 16 * (Nat.card (Spaces F K i) * Nat.choose 1 j) := by
  classical
  letI : Finite (Submodule F (K × K)) :=
    Finite.of_injective (fun U : Submodule F (K × K) => (U : Set (K × K)))
      SetLike.coe_injective
  let P := fun x : Cell F (K × K) K i j => ∃ c, x.val ≤ block F K c
  let e : {x : Flat F K // Module.finrank F x.val.1 = i ∧ auxSize x.val.2 = j} ≃
      {x : Cell F (K × K) K i j // ¬ P x} :=
    { toFun := fun x => ⟨⟨x.val.val, x.2⟩, old_not_captured F K p n hq hd x.val (by
        change Module.finrank F x.val.val.1 + auxSize x.val.val.2 = 4
        rw [x.2.1, x.2.2, hij])⟩
      invFun := fun x => by
        have hg : generator F K x.val.val := by
          refine Or.inr (Or.inl ⟨?_, x.2⟩)
          rw [wt, x.val.2.1, x.val.2.2, hij]
        exact ⟨⟨x.val.val, hull_of_generator _ hg⟩, x.val.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, complement_count P, cell_count]
  change _ - Nat.card {x : Cell F (K × K) K i j // ∃ c, x.val ≤ block F K c} = _
  rw [captured_count F K p n hq hd i j hij]

theorem block_prefix_count (hd : Module.finrank F K = 4) (c : Params K)
    {k : ℕ} (r : Fin k → ℕ) (hr : ∀ i, r i < 4) :
    Nat.card {v : Flags (flatRank F K) r // ∀ i, v.val i ≤ blockFlat F K c} =
      A F 4 1 r := by
  rw [prefix_count F K (quartic_large F K hd) _ r hr]
  change A F (Module.finrank F (block F K c).1) (auxSize ({c.1} : Set K)) r = _
  rw [block_dimension F K p n hq, hd, size_one]

end Table

end CFHStageThree

#print axioms CFHStageThree.hull_of_generator
#print axioms CFHStageThree.slice_count
#print axioms CFHStageThree.cell_count
#print axioms CFHStageThree.low_rank_iff
#print axioms CFHStageThree.low_flag_count
#print axioms CFHStageThree.prefix_count
#print axioms CFHStageThree.low_singleton_count
#print axioms CFHStageThree.one_spaces
#print axioms CFHStageThree.quartic_rank_one
#print axioms CFHStageThree.agreement_bound
#print axioms CFHStageThree.block_mem
#print axioms CFHStageThree.block_dimension
#print axioms CFHStageThree.block_rank
#print axioms CFHStageThree.common_block_weight
#print axioms CFHStageThree.block_injective
#print axioms CFHStageThree.block_count
#print axioms CFHStageThree.flat_cases
#print axioms CFHStageThree.rank_four_iff
#print axioms CFHStageThree.captured_count
#print axioms CFHStageThree.old_hyperplane_count
#print axioms CFHStageThree.block_prefix_count
```

For a supplied quartic finite-field extension, the file derives the rank-one formula, classifies the constructed flat lattice, and reduces hyperplane multiplicities and flag-prefix counts to subspace and Boolean counts; it does not prove the verifier’s Gaussian recurrence.
