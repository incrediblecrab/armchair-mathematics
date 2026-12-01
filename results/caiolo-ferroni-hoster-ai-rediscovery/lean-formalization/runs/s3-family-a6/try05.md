```lean
import Mathlib

namespace CFHStageThree

noncomputable section

open Module

universe u

variable {P : Type u}

/- The closure system is specified on point sets, independently of any
   multiplicities or flag-count formulas. -/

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
  let j (X Y : Flats G) : Flats G :=
    ⟨hull G (X.1 ∪ Y.1), hullClosed G _⟩
  let m (X Y : Flats G) : Flats G :=
    ⟨X.1 ∩ Y.1, fun _ hz =>
      ⟨hull_le (Set.inter_subset_left : X.1 ∩ Y.1 ⊆ X.1) X.2 hz,
       hull_le (Set.inter_subset_right : X.1 ∩ Y.1 ⊆ Y.1) Y.2 hz⟩⟩
  let po : PartialOrder (Flats G) := inferInstance
  first
  | refine { po with
      max := j, min := m,
      le_sup_left := ?_, le_sup_right := ?_, sup_le := ?_,
      inf_le_left := ?_, inf_le_right := ?_, le_inf := ?_ }
  | refine { po with
      sup := j, inf := m,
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

/- In a Boolean interval, cardinality is rank. For decreasing selected
   ranks, `flags` enumerates strict flags, largest selected flat first. -/

def Tuple (P : Type u) : List ℕ → Type u
  | [] => PUnit
  | _ :: rs => Σ _ : Finset P, Tuple P rs

def choices (G : Set (Set P)) (s : Finset P) (r : ℕ) : Finset (Finset P) := by
  classical
  exact (s.powersetCard r).filter
    (fun t : Finset P => hull G (t : Set P) ⊆ (t : Set P))

def flags (G : Set (Set P)) : (rs : List ℕ) → Finset P → Finset (Tuple P rs)
  | [], _ => {PUnit.unit}
  | r :: rs, s => (choices G s r).sigma (fun t : Finset P => flags G rs t)

def chooseFlags : ℕ → List ℕ → ℕ
  | _, [] => 1
  | n, r :: rs => n.choose r * chooseFlags r rs

private theorem flags_card {G : Set (Set P)} (rs : List ℕ) (s : Finset P)
    (hs : ∀ T : Set P, T ⊆ (s : Set P) → hull G T ⊆ T) :
    (flags G rs s).card = chooseFlags s.card rs := by
  classical
  induction rs generalizing s with
  | nil =>
    rw [flags, chooseFlags] <;> exact Finset.card_singleton _
  | cons r rs ih =>
    have he : choices G s r = s.powersetCard r := by
      apply Finset.ext
      intro t
      simp only [choices, Finset.mem_filter]
      exact ⟨And.left, fun ht =>
        ⟨ht, hs (t : Set P) (Finset.mem_powersetCard.mp ht).1⟩⟩
    calc
      (flags G (r :: rs) s).card =
          ((choices G s r).sigma (fun t : Finset P => flags G rs t)).card := rfl
      _ = ∑ t ∈ choices G s r, (flags G rs t).card := by
        rw [Finset.card_sigma]
      _ = ∑ _t ∈ s.powersetCard r, chooseFlags r rs := by
        rw [he]
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
        have hsub : (t : Set P) ⊆ (s : Set P) := hts
        rw [ih t (fun T hT => hs T (hT.trans hsub)), htc]
      _ = chooseFlags s.card (r :: rs) := by
        simp [chooseFlags, nsmul_eq_mul]

def members [Fintype P] {G : Set (Set P)} (X : Flats G) : Finset P := by
  classical
  exact X.1.toFinset

private theorem coe_members [Fintype P] {G : Set (Set P)} (X : Flats G) :
    (↑(members X) : Set P) = X.1 := by
  classical
  simp [members]

theorem count_boolean_interval [Fintype P] {G : Set (Set P)}
    (X : Flats G) (hX : BooleanBelow X) (rs : List ℕ) :
    (flags G rs (members X)).card = chooseFlags (Nat.card X.1) rs := by
  classical
  have hn : (members X).card = Nat.card X.1 := by
    rw [← coe_members X]
    change (members X).card = Nat.card ↥(members X)
    simp [Nat.card_eq_fintype_card]
  rw [← hn]
  exact flags_card rs _ (fun T hT => hX T (by rwa [← coe_members X]))

/-- The verifier's `A(1,t;S)`, separating the two possible geometric dimensions. -/
def alphaOne : ℕ → List ℕ → ℕ
  | _, [] => 1
  | _, 0 :: rs => chooseFlags 0 rs
  | t, (r + 1) :: rs =>
      t.choose (r + 1) * chooseFlags (r + 1) rs + t.choose r * alphaOne r rs

theorem alphaOne_eq (t : ℕ) (rs : List ℕ) :
    alphaOne t rs = chooseFlags (t + 1) rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | zero => simp [alphaOne, chooseFlags]
    | succ r =>
      simp only [alphaOne, chooseFlags, ih, Nat.choose_succ_succ]
      ring

/- Projective points are normalized at their last nonzero coordinate. -/

abbrev Chart (F : Type*) := Σ i : Fin 8, Fin i.val → F
abbrev Point (F K : Type*) := Chart F ⊕ K
abbrev Subspace (F : Type*) [Field F] := Submodule F (Fin 8 → F)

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

private theorem chart_tests_le {U W : Subspace F}
    (h : ∀ p : Chart F, coord p ∈ U → coord p ∈ W) : U ≤ W := by
  classical
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]
    exact W.zero_mem
  let s := Finset.univ.filter (fun j : Fin 8 => x j ≠ 0)
  have hs : s.Nonempty := by
    by_contra hn
    apply h0
    funext j
    change x j = 0
    by_contra hj
    exact hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := s.max' hs
  have him : i ∈ s := Finset.max'_mem s hs
  have hi : x i ≠ 0 := (Finset.mem_filter.mp him).2
  let p : Chart F := ⟨i, fun j => (x i)⁻¹ * x ⟨j.val, j.isLt.trans i.isLt⟩⟩
  have hn : coord p = (x i)⁻¹ • x := by
    funext j
    by_cases hj : j.val < i.val
    · simp [coord, p, hj, Pi.smul_apply, smul_eq_mul]
    · by_cases he : j = i
      · subst j
        simp [coord, p, hi, Pi.smul_apply, smul_eq_mul]
      · have hz : x j = 0 := by
          by_contra hne
          have hm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hle : j ≤ i := Finset.le_max' s j hm
          have hlt : j < i := lt_of_le_of_ne hle he
          exact hj hlt
        simp [coord, p, hj, he, hz, Pi.smul_apply, smul_eq_mul]
  have hp : coord p ∈ U := by rw [hn]; exact U.smul_mem _ hx
  have hw := W.smul_mem (x i) (h p hp)
  simpa only [hn, smul_smul, mul_inv_cancel₀ hi, one_smul] using hw

def ordinary (U : Subspace F) (s : Finset K) : Set (Point F K)
  | .inl p => coord p ∈ U
  | .inr k => k ∈ s

private theorem ordinary_le_iff (U W : Subspace F) (s t : Finset K) :
    ordinary U s ⊆ ordinary W t ↔ U ≤ W ∧ s ⊆ t := by
  constructor
  · intro h
    constructor
    · apply chart_tests_le
      intro p hp
      exact h (show (Sum.inl p : Point F K) ∈ ordinary U s from hp)
    · intro k hk
      exact h (show (Sum.inr k : Point F K) ∈ ordinary U s from hk)
  · rintro ⟨hu, hs⟩ z hz
    cases z with
    | inl p => exact hu hz
    | inr k => exact hs hz

def freeSet (F : Type*) (s : Finset K) : Set (Point F K)
  | .inl _ => False
  | .inr k => k ∈ s

def mixedSet (p : Chart F) (s : Finset K) : Set (Point F K)
  | .inl r => r = p
  | .inr k => k ∈ s

private def line (p : Chart F) : Subspace F := Submodule.span F {coord p}

private theorem line_dim (p : Chart F) : finrank F (line p) = 1 :=
  finrank_span_singleton (coord_ne_zero p)

private theorem ordinary_bot (s : Finset K) :
    ordinary (⊥ : Subspace F) s = freeSet F s := by
  ext z
  cases z with
  | inl p =>
    change coord p ∈ (⊥ : Subspace F) ↔ False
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

private theorem free_sub_ordinary (U : Subspace F) (s : Finset K) :
    freeSet F s ⊆ ordinary U s := by
  intro z hz
  cases z with
  | inl p => exact (show False from hz).elim
  | inr k => exact hz

/- The field parameters are F of order q and K/F with the displayed
   four-element basis. Two copies of that basis coordinatize K × K. -/

def block (b : Basis (Fin 4) F K) (a u v w : K) : Set (Point F K)
  | .inr k => k = a
  | .inl p =>
    let x := b.equivFun.symm (fun j : Fin 4 =>
      coord p ⟨j.val, j.isLt.trans (by decide : 4 < 8)⟩)
    let y := b.equivFun.symm (fun j : Fin 4 =>
      coord p ⟨j.val + 4, by have := j.isLt; omega⟩)
    let q := Fintype.card F
    y = u * x + v * x ^ q + w * x ^ (q ^ 2) + a * x ^ (q ^ 3)

def Survives (b : Basis (Fin 4) F K) (U : Subspace F) (s : Finset K) : Prop :=
  ∀ a u v w : K, ¬ (ordinary U s ⊆ block b a u v w)

def generators (b : Basis (Fin 4) F K) : Set (Set (Point F K)) :=
  {H | (∃ (U : Subspace F) (s : Finset K), H = ordinary U s ∧
          (finrank F U + s.card ≤ 3 ∨
            (finrank F U + s.card = 4 ∧ Survives b U s))) ∨
       ∃ a u v w : K, H = block b a u v w}

abbrev Geometry (b : Basis (Fin 4) F K) := Flats (generators b)

variable (b : Basis (Fin 4) F K)
variable [Fintype K]

private theorem extension_card (basis : Basis (Fin 4) F K) :
    Fintype.card K = Fintype.card F ^ 4 := by
  simpa [Fintype.card_fun] using Fintype.card_congr basis.equivFun.toEquiv

private theorem aux_outside (basis : Basis (Fin 4) F K) (s : Finset K)
    (hs : s.card ≤ 4) : ∃ k : K, k ∉ s := by
  classical
  have hq : 2 ≤ Fintype.card F := by
    simpa [zero_ne_one] using
      (Finset.card_le_card (Finset.subset_univ ({(0 : F), 1} : Finset F)))
  have h16 : 16 ≤ Fintype.card K := by
    rw [extension_card basis]
    exact Nat.pow_le_pow_left hq 4
  by_contra hn
  have hsub : (Finset.univ : Finset K) ⊆ s := by
    intro k _
    by_contra hk
    exact hn ⟨k, hk⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ] at hc
  omega

private theorem generator_ne_univ {H : Set (Point F K)} (hg : H ∈ generators b) :
    H ≠ Set.univ := by
  classical
  rcases hg with ⟨U, s, rfl, hr⟩ | ⟨a, u, v, w, rfl⟩
  · have hs : s.card ≤ 4 := by
      rcases hr with h | ⟨h, _⟩ <;> omega
    obtain ⟨k, hk⟩ := aux_outside b s hs
    intro he
    have hz : (Sum.inr k : Point F K) ∈ ordinary U s :=
      (Set.ext_iff.mp he _).mpr (Set.mem_univ _)
    exact hk hz
  · obtain ⟨k, hk⟩ := aux_outside b ({a} : Finset K) (by simp)
    intro he
    have hz : (Sum.inr k : Point F K) ∈ block b a u v w :=
      (Set.ext_iff.mp he _).mpr (Set.mem_univ _)
    exact hk (Finset.mem_singleton.mpr hz)

private theorem coatom_generator {X : Geometry b} (hx : IsCoatom X)
    {H : Set (Point F K)} (hg : H ∈ generators b) (hsub : X.1 ⊆ H) :
    X.1 = H := by
  let Y : Geometry b := ofGenerator hg
  have hle : X ≤ Y := hsub
  by_contra hn
  have hne : X ≠ Y := fun e => hn (congrArg (fun Z : Geometry b => Z.1) e)
  have e : Y = ⊤ := hx.2 Y (lt_of_le_of_ne hle hne)
  exact generator_ne_univ b hg (congrArg (fun Z : Geometry b => Z.1) e)

private theorem ordinary_supported (U : Subspace F) (s : Finset K)
    (hr : finrank F U + s.card ≤ 4) :
    ∃ H ∈ generators b, ordinary U s ⊆ H := by
  classical
  by_contra hn
  apply hn
  refine ⟨ordinary U s, Or.inl ⟨U, s, rfl, ?_⟩, fun _ hz => hz⟩
  by_cases h : finrank F U + s.card ≤ 3
  · exact Or.inl h
  · exact Or.inr ⟨by omega, fun a u v w hab =>
      hn ⟨block b a u v w, Or.inr ⟨a, u, v, w, rfl⟩, hab⟩⟩

/-- Intersections introduce no additional kinds of coatoms. -/
theorem coatom_cases (X : Geometry b) (hx : IsCoatom X) :
    (∃ (U : Subspace F) (s : Finset K),
      X.1 = ordinary U s ∧ finrank F U + s.card = 4 ∧ Survives b U s) ∨
    ∃ a u v w : K, X.1 = block b a u v w := by
  classical
  obtain ⟨H, hg, hX⟩ := supporting_generator X hx.1
  have he := coatom_generator b hx hg hX
  rcases hg with ⟨U, s, rfl, hr⟩ | ⟨a, u, v, w, rfl⟩
  · rcases hr with h | ⟨h, hsur⟩
    · exfalso
      obtain ⟨k, hk⟩ := aux_outside b s (by omega)
      have hc : (insert k s).card = s.card + 1 := by simp [hk]
      obtain ⟨J, hJ, hsub⟩ := ordinary_supported b U (insert k s) (by omega)
      have hl : ordinary U s ⊆ ordinary U (insert k s) :=
        (ordinary_le_iff _ _ _ _).2 ⟨le_rfl, Finset.subset_insert _ _⟩
      have e := coatom_generator b hx hJ (he.le.trans (hl.trans hsub))
      have hz : (Sum.inr k : Point F K) ∈ ordinary U (insert k s) :=
        Finset.mem_insert_self _ _
      exact hk (he.le (e.ge (hsub hz)))
    · exact Or.inl ⟨U, s, he, h, hsur⟩
  · exact Or.inr ⟨a, u, v, w, he⟩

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

private theorem survives_of_two (U : Subspace F) (s : Finset K) (hs : 2 ≤ s.card) :
    Survives b U s :=
  fun a u v w h => not_in_block b hs a u v w ((free_sub_ordinary U s).trans h)

private theorem survivor_gen (U : Subspace F) (s : Finset K)
    (hr : finrank F U + s.card = 4) (h : Survives b U s) :
    ordinary U s ∈ generators b :=
  Or.inl ⟨U, s, rfl, Or.inr ⟨hr, h⟩⟩

def survivingFour (U : Subspace F) (s : Finset K)
    (hr : finrank F U + s.card = 4) (h : Survives b U s) : Geometry b :=
  ofGenerator (survivor_gen b U s hr h)

private theorem rigid_survivor (U : Subspace F) (s : Finset K)
    (hr : finrank F U + s.card = 4) (hsur : Survives b U s) {X : Geometry b}
    (hx : X ≠ ⊤) (hsub : ordinary U s ⊆ X.1) : X.1 = ordinary U s := by
  obtain ⟨H, hg, hXH⟩ := supporting_generator X hx
  have hH := hsub.trans hXH
  rcases hg with ⟨W, t, rfl, hwt⟩ | ⟨a, u, v, w, rfl⟩
  · obtain ⟨hUW, hst⟩ := (ordinary_le_iff U W s t).mp hH
    have hd := Submodule.finrank_mono hUW
    have hc := Finset.card_le_card hst
    have hb : finrank F W + t.card ≤ 4 := by
      rcases hwt with h | ⟨h, _⟩ <;> omega
    have eU : U = W := Submodule.eq_of_le_of_finrank_eq hUW (by omega)
    have es : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
    rw [← eU, ← es] at hXH
    exact Set.Subset.antisymm hXH hsub
  · exact (hsur a u v w hH).elim

theorem survivingFour_isCoatom (U : Subspace F) (s : Finset K)
    (hr : finrank F U + s.card = 4) (h : Survives b U s) :
    IsCoatom (survivingFour b U s hr h) := by
  constructor
  · intro he
    exact generator_ne_univ b (survivor_gen b U s hr h)
      (congrArg (fun X : Geometry b => X.1) he)
  · intro Y hY
    by_contra hy
    exact hY.ne (Subtype.ext (rigid_survivor b U s hr h hy hY.le).symm)

abbrev ordinaryFour (U : Subspace F) (s : Finset K)
    (hr : finrank F U + s.card = 4) (hs : 2 ≤ s.card) : Geometry b :=
  survivingFour b U s hr (survives_of_two b U s hs)

theorem ordinaryFour_isCoatom (U : Subspace F) (s : Finset K)
    (hr : finrank F U + s.card = 4) (hs : 2 ≤ s.card) :
    IsCoatom (ordinaryFour b U s hr hs) :=
  survivingFour_isCoatom b U s hr (survives_of_two b U s hs)

private theorem rigid_ordinary (U : Subspace F) (s : Finset K)
    (hr : finrank F U + s.card = 4) (hs : 2 ≤ s.card) {X : Geometry b}
    (hx : X ≠ ⊤) (hsub : ordinary U s ⊆ X.1) : X.1 = ordinary U s :=
  rigid_survivor b U s hr (survives_of_two b U s hs) hx hsub

private theorem ordinary_four_gen (U : Subspace F) (s : Finset K)
    (hr : finrank F U + s.card = 4) (hs : 2 ≤ s.card) :
    ordinary U s ∈ generators b :=
  survivor_gen b U s hr (survives_of_two b U s hs)

private theorem free_gen (s : Finset K) (hs : s.card ≤ 4) :
    freeSet F s ∈ generators b := by
  rw [← ordinary_bot]
  by_cases h : s.card ≤ 3
  · exact Or.inl ⟨⊥, s, rfl, Or.inl (by simpa using h)⟩
  · exact ordinary_four_gen b _ s (by simpa using (show s.card = 4 by omega)) (by omega)

private theorem mixed_gen (p : Chart F) (s : Finset K) (hs : s.card ≤ 3) :
    mixedSet p s ∈ generators b := by
  rw [← ordinary_line]
  by_cases h : s.card ≤ 2
  · exact Or.inl ⟨line p, s, rfl, Or.inl (by rw [line_dim]; omega)⟩
  · exact ordinary_four_gen b _ s (by rw [line_dim]; omega) (by omega)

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

private theorem chart_card :
    Fintype.card (Chart F) = gaussian (Fintype.card F) 8 1 := by
  classical
  calc
    _ = ∑ i : Fin 8, Fintype.card F ^ i.val := by simp [Chart, Fintype.card_sigma]
    _ = _ := by norm_num [Fin.sum_univ_succ, gaussian] <;> ring

theorem flag_one_count :
    Nat.card (Atoms b) = gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  classical
  calc
    _ = Nat.card (Point F K) := Nat.card_congr (pointEquiv b).symm
    _ = Fintype.card (Chart F) + Fintype.card K := by
      simp [Point, Nat.card_eq_fintype_card]
    _ = _ := by rw [chart_card, extension_card b]

private theorem rigid_four {s : Finset K} (hs : s.card = 4) {X : Geometry b}
    (hx : X ≠ ⊤) (hsub : freeSet F s ⊆ X.1) : X.1 = freeSet F s := by
  have hr : finrank F (⊥ : Subspace F) + s.card = 4 := by simp [hs]
  simpa only [ordinary_bot] using
    rigid_ordinary b (⊥ : Subspace F) s hr (by omega) hx (by rwa [ordinary_bot])

private theorem rigid_three {s : Finset K} (p : Chart F) (hs : s.card = 3)
    {X : Geometry b} (hx : X ≠ ⊤) (hsub : mixedSet p s ⊆ X.1) :
    X.1 = mixedSet p s := by
  have hr : finrank F (line p) + s.card = 4 := by simp [line_dim, hs]
  simpa only [ordinary_line] using
    rigid_ordinary b (line p) s hr (by omega) hx (by rwa [ordinary_line])

theorem free_four_isCoatom (s : Finset K) (hs : s.card = 4) :
    IsCoatom (freeFlat b s hs.le) := by
  have hr : finrank F (⊥ : Subspace F) + s.card = 4 := by simp [hs]
  have h2 : 2 ≤ s.card := by omega
  have he : freeFlat b s hs.le = ordinaryFour b ⊥ s hr h2 :=
    Subtype.ext (ordinary_bot s).symm
  rw [he]
  exact ordinaryFour_isCoatom b _ _ hr h2

theorem mixed_three_isCoatom (p : Chart F) (s : Finset K) (hs : s.card = 3) :
    IsCoatom (mixedFlat b p s hs.le) := by
  have hr : finrank F (line p) + s.card = 4 := by simp [line_dim, hs]
  have h2 : 2 ≤ s.card := by omega
  have he : mixedFlat b p s hs.le = ordinaryFour b (line p) s hr h2 :=
    Subtype.ext (ordinary_line p s).symm
  rw [he]
  exact ordinaryFour_isCoatom b _ _ hr h2

theorem free_boolean (s : Finset K) (hs : s.card ≤ 4) :
    BooleanBelow (freeFlat b s hs) := by
  classical
  intro T hT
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

theorem mixed_boolean (p : Chart F) (s : Finset K) (hs : s.card ≤ 3) :
    BooleanBelow (mixedFlat b p s hs) := by
  classical
  intro T hT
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
  · apply free_boolean b s (by omega) T
    intro z hz
    cases z with
    | inr k => exact hT hz
    | inl r =>
      have hr : r = p := hT hz
      exact (hp (hr ▸ hz)).elim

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

abbrev SizedSets (K : Type*) [Fintype K] (n : ℕ) :=
  ↥((Finset.univ : Finset K).powersetCard n)

private theorem sized {n : ℕ} (s : SizedSets K n) : s.1.card = n :=
  (Finset.mem_powersetCard.mp s.2).2

abbrev Planes (F : Type*) [Field F] :=
  {U : Subspace F // finrank F U = 2}

abbrev TwoMixed (b : Basis (Fin 4) F K) :=
  {X : Geometry b // IsCoatom X ∧
    ∃ (U : Planes F) (s : SizedSets K 2), ordinary U.1 s.1 ⊆ X.1}

abbrev ThreeMixed (b : Basis (Fin 4) F K) :=
  {X : Geometry b // IsCoatom X ∧
    ∃ (p : Chart F) (s : SizedSets K 3), mixedSet p s.1 ⊆ X.1}

abbrev FourAux (b : Basis (Fin 4) F K) :=
  {X : Geometry b // IsCoatom X ∧ ∃ s : SizedSets K 4, freeSet F s.1 ⊆ X.1}

def twoEquiv : (Planes F × SizedSets K 2) ≃ TwoMixed b := by
  have hr (U : Planes F) (s : SizedSets K 2) :
      finrank F U.1 + s.1.card = 4 := by rw [U.2, sized s]
  let f : (Planes F × SizedSets K 2) → TwoMixed b := fun x =>
    ⟨ordinaryFour b x.1.1 x.2.1 (hr x.1 x.2) (sized x.2).ge,
      ordinaryFour_isCoatom b _ _ (hr x.1 x.2) (sized x.2).ge,
      x.1, x.2, fun _ hz => hz⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have he : ordinary x.1.1 x.2.1 = ordinary y.1.1 y.2.1 :=
      congrArg (fun H : TwoMixed b => H.1.1) h
    obtain ⟨hu, hs⟩ := (ordinary_le_iff _ _ _ _).mp he.le
    obtain ⟨hv, ht⟩ := (ordinary_le_iff _ _ _ _).mp he.symm.le
    exact Prod.ext (Subtype.ext (le_antisymm hu hv)) (Subtype.ext (le_antisymm hs ht))
  · intro H
    obtain ⟨U, s, hs⟩ := H.2.2
    exact ⟨(U, s), Subtype.ext (Subtype.ext
      (rigid_ordinary b U.1 s.1 (hr U s) (sized s).ge H.2.1.1 hs).symm)⟩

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

theorem two_mixed_hyperplane_count :
    Nat.card (TwoMixed b) = Nat.card (Planes F) * (Fintype.card F ^ 4).choose 2 := by
  classical
  have ht : Nat.card (SizedSets K 2) = (Fintype.card F ^ 4).choose 2 := by
    rw [Nat.card_eq_fintype_card]
    simp [SizedSets, extension_card b]
  rw [Nat.card_congr (twoEquiv b).symm, Nat.card_prod, ht]

theorem three_mixed_hyperplane_count :
    Nat.card (ThreeMixed b) =
      gaussian (Fintype.card F) 8 1 * (Fintype.card F ^ 4).choose 3 := by
  classical
  rw [Nat.card_congr (threeEquiv b).symm, Nat.card_eq_fintype_card,
    Fintype.card_prod, chart_card]
  simp [SizedSets, extension_card b]

theorem four_aux_hyperplane_count :
    Nat.card (FourAux b) = (Fintype.card F ^ 4).choose 4 := by
  classical
  rw [Nat.card_congr (fourEquiv b).symm, Nat.card_eq_fintype_card]
  simp [SizedSets, extension_card b]

private theorem row_card {A : Type*} [Fintype A] [Fintype P] {G : Set (Set P)}
    (f : A → Flats G) (rs : List ℕ) (h : ∀ a, BooleanBelow (f a))
    (hc : ∀ a, Nat.card (f a).1 = 4) :
    Nat.card (Σ a : A, ↥(flags G rs (members (f a)))) =
      Nat.card A * chooseFlags 4 rs := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  calc
    _ = ∑ _a : A, chooseFlags 4 rs := by
      apply Finset.sum_congr rfl
      intro a _
      have e := count_boolean_interval (f a) (h a) rs
      rw [hc a] at e
      simpa using e
    _ = _ := by simp

theorem four_aux_flag_count (rs : List ℕ) :
    Nat.card (Σ H : FourAux b, ↥(flags (generators b) rs (members H.1))) =
      (Fintype.card F ^ 4).choose 4 * chooseFlags 4 rs := by
  classical
  letI : Fintype (FourAux b) := Fintype.ofEquiv (SizedSets K 4) (fourEquiv b)
  rw [← four_aux_hyperplane_count b]
  apply row_card (fun H : FourAux b => H.1) rs
  · intro H T hT
    obtain ⟨s, hs⟩ := H.2.2
    have he := rigid_four b (sized s) H.2.1.1 hs
    rw [he] at hT
    exact free_boolean b s.1 (sized s).le T hT
  · intro H
    obtain ⟨s, hs⟩ := H.2.2
    rw [rigid_four b (sized s) H.2.1.1 hs, free_card, sized s]

theorem three_mixed_flag_count (rs : List ℕ) :
    Nat.card (Σ H : ThreeMixed b, ↥(flags (generators b) rs (members H.1))) =
      (gaussian (Fintype.card F) 8 1 * (Fintype.card F ^ 4).choose 3) *
        alphaOne 3 rs := by
  classical
  letI : Fintype (ThreeMixed b) :=
    Fintype.ofEquiv (Chart F × SizedSets K 3) (threeEquiv b)
  rw [← three_mixed_hyperplane_count b, alphaOne_eq]
  apply row_card (fun H : ThreeMixed b => H.1) rs
  · intro H T hT
    obtain ⟨p, s, hs⟩ := H.2.2
    have he := rigid_three b p (sized s) H.2.1.1 hs
    rw [he] at hT
    exact mixed_boolean b p s.1 (sized s).le T hT
  · intro H
    obtain ⟨p, s, hs⟩ := H.2.2
    rw [rigid_three b p (sized s) H.2.1.1 hs, mixed_card, sized s]

end

end CFHStageThree

#print axioms CFHStageThree.booleanInterval
#print axioms CFHStageThree.count_boolean_interval
#print axioms CFHStageThree.alphaOne_eq
#print axioms CFHStageThree.coatom_cases
#print axioms CFHStageThree.survivingFour_isCoatom
#print axioms CFHStageThree.ordinaryFour_isCoatom
#print axioms CFHStageThree.pointEquiv
#print axioms CFHStageThree.flag_one_count
#print axioms CFHStageThree.free_four_isCoatom
#print axioms CFHStageThree.mixed_three_isCoatom
#print axioms CFHStageThree.free_boolean
#print axioms CFHStageThree.mixed_boolean
#print axioms CFHStageThree.twoEquiv
#print axioms CFHStageThree.threeEquiv
#print axioms CFHStageThree.fourEquiv
#print axioms CFHStageThree.two_mixed_hyperplane_count
#print axioms CFHStageThree.three_mixed_hyperplane_count
#print axioms CFHStageThree.four_aux_hyperplane_count
#print axioms CFHStageThree.four_aux_flag_count
#print axioms CFHStageThree.three_mixed_flag_count
```

For the lattice generated by the published flats, this proves the atom count, all flag counts in the `(0,4)` and `(1,3)` rows, and a parametrization of the `(2,2)` coatoms; the remaining flag formulas and the matroid axioms are not established here.
