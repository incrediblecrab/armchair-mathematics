```lean
import Mathlib

namespace CFHStageThree

noncomputable section

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian q n k + q ^ (k + 1) * gaussian q n (k + 1)

/-- A projective direction in `F⁴`, normalized at its last nonzero coordinate. -/
abbrev Dir (F : Type*) := Σ i : Fin 4, Fin i.val → F

private def normal {F : Type*} [Field F] (z : Dir F) (j : Fin 4) : F :=
  if h : j.val < z.1.val then z.2 ⟨j.val, h⟩ else if j = z.1 then 1 else 0

private theorem index_le {F : Type*} [Field F] {z w : Dir F}
    (h : normal z = normal w) : z.1 ≤ w.1 := by
  by_contra! hn
  have hnot : ¬ z.1.val < w.1.val := Nat.not_lt_of_ge hn.le
  have hc := congrFun h z.1
  simp [normal, hnot, ne_of_gt hn] at hc

private theorem normal_injective {F : Type*} [Field F] :
    Function.Injective (normal (F := F)) := by
  rintro ⟨i, f⟩ ⟨j, g⟩ h
  have hij : i = j := le_antisymm (index_le h) (index_le h.symm)
  subst j
  have hfg : f = g := by
    funext k
    have hc := congrFun h (⟨k.val, k.isLt.trans i.isLt⟩ : Fin 4)
    simpa [normal, k.isLt] using hc
  cases hfg
  rfl

private theorem card_dir (F : Type*) [Fintype F] :
    Fintype.card (Dir F) = gaussian (Fintype.card F) 4 1 := by
  classical
  simp [Dir, Fintype.card_sigma, Fin.sum_univ_succ, gaussian] <;> ring

private theorem cube_lt_card_dir (F : Type*) [Fintype F] :
    Fintype.card F ^ 3 < Fintype.card (Dir F) := by
  let q := Fintype.card F
  calc
    q ^ 3 < q ^ 3 + (1 + q + q ^ 2) := by omega
    _ = Fintype.card (Dir F) := by
      rw [card_dir]
      simp [q, gaussian] <;> ring

abbrev Geo (F K : Type*) := (Dir F × K) ⊕ Dir F
abbrev Ground (F K : Type*) := Geo F K ⊕ K
abbrev Code (K : Type*) := K × K × K × K

open Polynomial

def codePoly {K : Type*} [Field K] (q : ℕ) (c : Code K) : Polynomial K :=
  monomial 1 c.2.1 + monomial q c.2.2.1 +
    monomial (q ^ 2) c.2.2.2 + monomial (q ^ 3) c.1

private theorem powers {q : ℕ} (hq : 1 < q) :
    q < q ^ 2 ∧ q ^ 2 < q ^ 3 := by
  have h (n : ℕ) : q ^ n < q ^ (n + 1) := by
    rw [pow_succ]
    have hp : 0 < q ^ n := pow_pos (by omega) _
    simpa using Nat.mul_lt_mul_of_pos_left hq hp
  exact ⟨by simpa using h 1, h 2⟩

private theorem poly_injective {K : Type*} [Field K] {q : ℕ} (hq : 1 < q) :
    Function.Injective (codePoly (K := K) q) := by
  obtain ⟨h₂, h₃⟩ := powers hq
  have h₁₂ := hq.trans h₂
  have h₁₃ := h₁₂.trans h₃
  have hq₃ := h₂.trans h₃
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have ha := congrArg (fun p : Polynomial K => p.coeff (q ^ 3)) h
  have hu := congrArg (fun p : Polynomial K => p.coeff 1) h
  have hv := congrArg (fun p : Polynomial K => p.coeff q) h
  have hw := congrArg (fun p : Polynomial K => p.coeff (q ^ 2)) h
  simp [codePoly, Polynomial.coeff_monomial, hq.ne, hq.ne',
    h₂.ne, h₂.ne', h₃.ne, h₃.ne', h₁₂.ne, h₁₃.ne, hq₃.ne, hq₃.ne']
    at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {K : Type*} [Field K] {q D : ℕ} {c d : Code K}
    (h₁ : 1 ≤ D) (h₂ : q ≤ D) (h₃ : q ^ 2 ≤ D)
    (h₄ : q ^ 3 ≤ D ∨ c.1 = d.1) :
    (codePoly q c - codePoly q d).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h1n := (lt_of_le_of_lt h₁ hn).ne
  have hqn := (lt_of_le_of_lt h₂ hn).ne
  have h2n := (lt_of_le_of_lt h₃ hn).ne
  rcases h₄ with h | h
  · have h3n := (lt_of_le_of_lt h hn).ne
    simp [codePoly, Polynomial.coeff_monomial, h1n, hqn, h2n, h3n]
  · simp [codePoly, Polynomial.coeff_monomial, h1n, hqn, h2n, h]

private theorem root_bound {K I : Type*} [Field K] [Fintype I]
    {p : Polynomial K} (hp : p ≠ 0) (f : I → K) (hf : Function.Injective f)
    (hz : ∀ i, p.eval (f i) = 0) : Fintype.card I ≤ p.natDegree := by
  classical
  let s := (Finset.univ : Finset I).map ⟨f, hf⟩
  have hs : s ⊆ p.roots.toFinset := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hz i))
  calc
    Fintype.card I = s.card := by simp [s]
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' _

theorem same_aux_agreement {K : Type*} [Field K] {q : ℕ} (hq : 1 < q)
    {c d : Code K} (hne : c ≠ d) (ha : c.1 = d.1) (s : Finset K)
    (hs : ∀ x ∈ s, (codePoly q c).eval x = (codePoly q d).eval x) :
    s.card ≤ q ^ 2 := by
  have hp : codePoly q c - codePoly q d ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (poly_injective hq he))
  have h := root_bound hp (fun x : ↥s => x.val) Subtype.val_injective
    (fun x => by simpa using sub_eq_zero.mpr (hs x x.property))
  obtain ⟨h₂, _⟩ := powers hq
  have hd := diff_degree (c := c) (d := d) (q := q) (D := q ^ 2)
    (by omega) h₂.le le_rfl (Or.inr ha)
  simpa using h.trans hd

private theorem card_space (F U : Type*) [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Fintype U] :
    Fintype.card U = Fintype.card F ^ Module.finrank F U := by
  simpa [Fintype.card_fun] using
    Fintype.card_congr (Module.finBasis F U).equivFun.toEquiv

theorem agreement_finrank {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [Fintype K]
    {c d : Code K} (hne : c ≠ d) (U : Submodule F K)
    (hU : ∀ x : U, (codePoly (Fintype.card F) c).eval x.val =
      (codePoly (Fintype.card F) d).eval x.val) :
    Module.finrank F U ≤ 3 ∧ (c.1 = d.1 → Module.finrank F U ≤ 2) := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨h₂,h₃⟩ := powers hq
  letI := Fintype.ofFinite U
  have hp : codePoly q c - codePoly q d ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (poly_injective hq he))
  have h := root_bound hp (fun x : U => x.val) Subtype.val_injective
    (fun x => by simpa [q] using sub_eq_zero.mpr (hU x))
  have hc : Fintype.card U = q ^ Module.finrank F U := card_space F U
  rw [hc] at h
  have bound (k : ℕ) (hd : (codePoly q c - codePoly q d).natDegree ≤ q ^ k) :
      Module.finrank F U ≤ k := by
    by_contra! hlt
    exact (not_lt_of_ge (h.trans hd)) (Nat.pow_lt_pow_right hq hlt)
  exact ⟨bound 3 (diff_degree (by omega) (by omega) h₃.le (Or.inl le_rfl)),
    fun ha => bound 2 (diff_degree (by omega) h₂.le le_rfl (Or.inr ha))⟩

/-- The order on the presented lattice is inclusion of actual point sets. -/
def hull {A : Type*} (G : Set (Set A)) (X : Set A) : Set A :=
  {x | ∀ H ∈ G, X ⊆ H → x ∈ H}

abbrev Closed {A : Type*} (G : Set (Set A)) := {X : Set A // hull G X = X}

private theorem le_hull {A : Type*} (G : Set (Set A)) (X : Set A) :
    X ⊆ hull G X := fun _ hx _ _ h => h hx

private theorem hull_min {A : Type*} {G : Set (Set A)} {X Y : Set A}
    (hy : hull G Y = Y) (h : X ⊆ Y) : hull G X ⊆ Y := by
  intro x hx
  rw [← hy]
  exact fun H hH hY => hx H hH (h.trans hY)

private theorem hull_idem {A : Type*} (G : Set (Set A)) (X : Set A) :
    hull G (hull G X) = hull G X :=
  le_antisymm (fun _ hx H hH hX => hx H hH (fun _ ht => ht H hH hX))
    (le_hull G _)

private def genFlat {A : Type*} {G : Set (Set A)} {X : Set A} (h : X ∈ G) :
    Closed G :=
  ⟨X, le_antisymm (fun _ hx => hx X h (fun _ ht => ht)) (le_hull G X)⟩

instance {A : Type*} (G : Set (Set A)) : Lattice (Closed G) := by
  let join (x y : Closed G) : Closed G :=
    ⟨hull G (x.val ∪ y.val), hull_idem G _⟩
  let meet (x y : Closed G) : Closed G :=
    ⟨x.val ∩ y.val, le_antisymm
      (fun _ hx => ⟨hull_min x.property (show x.val ∩ y.val ⊆ x.val from fun _ h => h.1) hx,
        hull_min y.property (show x.val ∩ y.val ⊆ y.val from fun _ h => h.2) hx⟩)
      (le_hull G _)⟩
  have jl (x y : Closed G) : x ≤ join x y :=
    fun _ hx => le_hull G (x.val ∪ y.val) (Or.inl hx)
  have jr (x y : Closed G) : y ≤ join x y :=
    fun _ hy => le_hull G (x.val ∪ y.val) (Or.inr hy)
  have ju (x y z : Closed G) (hx : x ≤ z) (hy : y ≤ z) : join x y ≤ z :=
    hull_min z.property (Set.union_subset hx hy)
  have ml (x y : Closed G) : meet x y ≤ x := fun _ h => h.1
  have mr (x y : Closed G) : meet x y ≤ y := fun _ h => h.2
  have md (x y z : Closed G) (hy : x ≤ y) (hz : x ≤ z) : x ≤ meet y z :=
    fun _ hx => ⟨hy hx, hz hx⟩
  first
  | exact { (inferInstance : PartialOrder (Closed G)) with
      max := join, min := meet, le_sup_left := jl, le_sup_right := jr, sup_le := ju,
      inf_le_left := ml, inf_le_right := mr, le_inf := md }
  | exact { (inferInstance : PartialOrder (Closed G)) with
      sup := join, inf := meet, le_sup_left := jl, le_sup_right := jr, sup_le := ju,
      inf_le_left := ml, inf_le_right := mr, le_inf := md }

instance {A : Type*} (G : Set (Set A)) : OrderTop (Closed G) where
  top := ⟨Set.univ, le_antisymm (Set.subset_univ _) (le_hull G _)⟩
  le_top _ := Set.subset_univ _

private theorem maximal_gen {A : Type*} {G : Set (Set A)} {B : Set A}
    (hB : B ∈ G) (hp : B ≠ Set.univ) (hm : ∀ H ∈ G, B ⊆ H → H = B) :
    IsCoatom (genFlat hB) := by
  constructor
  · intro he
    exact hp (congrArg Subtype.val he)
  · intro Y h
    apply Subtype.ext
    change Y.val = Set.univ
    apply Set.eq_univ_of_forall
    intro x
    rw [← Y.property]
    intro H hH hY
    have he := hm H hH ((show B ⊆ Y.val from h.le).trans hY)
    have hb : Y ≤ genFlat hB := show Y.val ⊆ B from he ▸ hY
    exact (h.not_ge hb).elim

private theorem coatom_listed {A : Type*} {G : Set (Set A)} {Y : Closed G}
    (hy : IsCoatom Y) : Y.val ∈ G := by
  by_contra hn
  apply hy.1
  apply Subtype.ext
  change Y.val = Set.univ
  apply Set.eq_univ_of_forall
  intro x
  rw [← Y.property]
  intro H hH hY
  have hle : Y ≤ genFlat hH := hY
  have hne : Y ≠ genFlat hH := by
    intro he
    have hh : Y.val = H := congrArg Subtype.val he
    exact hn (hh.symm ▸ hH)
  have ht := hy.2 (genFlat hH) (lt_of_le_of_ne hle hne)
  have hh : H = Set.univ := congrArg Subtype.val ht
  rw [hh]
  exact Set.mem_univ _

def rect {P T : Type*} (g : Finset P) (s : Finset T) : Set (P ⊕ T)
  | .inl p => p ∈ g
  | .inr a => a ∈ s

private theorem rect_carrier {P T : Type*} (g : Finset P) (s : Finset T) :
    (↑(g.disjSum s) : Set (P ⊕ T)) = rect g s := by
  ext z
  cases z with
  | inl p =>
    change Sum.inl p ∈ g.disjSum s ↔ p ∈ g
    simp
  | inr a =>
    change Sum.inr a ∈ g.disjSum s ↔ a ∈ s
    simp

section Family

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
variable (e : (Fin 4 → F) ≃ₗ[F] K)

private def vector : Geo F K → K × K
  | .inl (i,y) => (e (normal i), y)
  | .inr i => (0, e (normal i))

private def old (U : Submodule F (K × K)) (s : Finset K) : Set (Ground F K)
  | .inl p => vector e p ∈ U
  | .inr a => a ∈ s

def block (c : Code K) : Set (Ground F K)
  | .inl (.inl (i,y)) => y = (codePoly (Fintype.card F) c).eval (e (normal i))
  | .inl (.inr _) => False
  | .inr a => a = c.1

private def graphPoint (c : Code K) (i : Dir F) : Ground F K :=
  .inl (.inl (i, (codePoly (Fintype.card F) c).eval (e (normal i))))

/-- In geometric dimensions zero and one the geometric part is respectively
empty or a single projective point. In dimensions at least two use subspaces.
Only unabsorbed old hyperplanes are retained. -/
def generators : Set (Set (Ground F K)) :=
  {H | (∃ (g : Finset (Geo F K)) (s : Finset K),
          H = rect g s ∧ g.card ≤ 1 ∧ g.card + s.card ≤ 4) ∨
    (∃ c, H = block e c) ∨
    ∃ (U : Submodule F (K × K)) (s : Finset K), H = old e U s ∧
      2 ≤ Module.finrank F U ∧
      (Module.finrank F U + s.card ≤ 3 ∨
       Module.finrank F U + s.card = 4 ∧ ∀ c, ¬ old e U s ⊆ block e c)}

abbrev Flats := Closed (generators e)

private theorem empty_gen : (∅ : Set (Ground F K)) ∈ generators e := by
  refine Or.inl ⟨∅,∅,?_,by simp,by simp⟩
  ext z
  cases z with
  | inl p => change False ↔ p ∈ (∅ : Finset (Geo F K)); simp
  | inr a => change False ↔ a ∈ (∅ : Finset K); simp

private theorem singleton_gen (x : Ground F K) : ({x} : Set _) ∈ generators e := by
  cases x with
  | inl p =>
    refine Or.inl ⟨{p},∅,?_,by simp,by simp⟩
    ext z
    cases z with
    | inl r => change (Sum.inl r : Ground F K) = .inl p ↔ r ∈ ({p} : Finset _); simp
    | inr a => change (Sum.inr a : Ground F K) = .inl p ↔ a ∈ (∅ : Finset K); simp
  | inr a =>
    refine Or.inl ⟨∅,{a},?_,by simp,by simp⟩
    ext z
    cases z with
    | inl r => change (Sum.inl r : Ground F K) = .inr a ↔ r ∈ (∅ : Finset _); simp
    | inr b => change (Sum.inr b : Ground F K) = .inr a ↔ b ∈ ({a} : Finset _); simp

instance : OrderBot (Flats e) where
  bot := genFlat (empty_gen e)
  bot_le _ := Set.empty_subset _

private def pointFlat (x : Ground F K) : Flats e := genFlat (singleton_gen e x)

def newFlat (c : Code K) : Flats e :=
  genFlat (G := generators e) (X := block e c) (Or.inr (Or.inl ⟨c,rfl⟩))

private theorem point_injective : Function.Injective (pointFlat e) := by
  intro x y he
  have hh : ({x} : Set (Ground F K)) = {y} := congrArg Subtype.val he
  exact (show ({x} : Set _) ⊆ {y} from le_of_eq hh) (Set.mem_singleton _)

private theorem point_atom (x : Ground F K) : IsAtom (pointFlat e x) := by
  constructor
  · intro he
    have hh : ({x} : Set (Ground F K)) ⊆ ∅ := he.le
    exact hh (Set.mem_singleton _)
  · intro Y h
    apply Subtype.ext
    change Y.val = ∅
    apply le_antisymm _ (Set.empty_subset _)
    intro y hy
    have hyx : y = x := (show Y.val ⊆ {x} from h.le) hy
    subst y
    exact (h.not_ge (show ({x} : Set _) ⊆ Y.val from
      Set.singleton_subset_iff.mpr hy)).elim

private theorem atom_point {Y : Flats e} (h : IsAtom Y) :
    ∃ x, pointFlat e x = Y := by
  have hn : Y.val ≠ ∅ := fun he => h.1 (Subtype.ext he)
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
  refine ⟨x, ?_⟩
  by_contra he
  have hle : pointFlat e x ≤ Y := Set.singleton_subset_iff.mpr hx
  exact (point_atom e x).1 (h.2 (pointFlat e x) (lt_of_le_of_ne hle he))

private def atomEquiv : Ground F K ≃ {Y : Flats e // IsAtom Y} :=
  Equiv.ofBijective (fun x => ⟨pointFlat e x, point_atom e x⟩) (by
    constructor
    · intro x y h
      exact point_injective e (congrArg Subtype.val h)
    · rintro ⟨Y,hY⟩
      obtain ⟨x,hx⟩ := atom_point e hY
      exact ⟨x, Subtype.ext hx⟩)

include e in
private theorem ext_card [Fintype K] : Fintype.card K = Fintype.card F ^ 4 := by
  simpa [Fintype.card_fun] using (Fintype.card_congr e.toEquiv).symm

include e in
private theorem geo_card [Fintype K] :
    Fintype.card (Geo F K) = gaussian (Fintype.card F) 8 1 := by
  simp [Geo, Dir, ext_card e, Fin.sum_univ_succ, gaussian] <;> ring

theorem alpha_one [Fintype K] :
    Nat.card {Y : Flats e // IsAtom Y} =
      gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  rw [← Nat.card_congr (atomEquiv e), Nat.card_eq_fintype_card]
  change Fintype.card (Geo F K ⊕ K) = _
  rw [Fintype.card_sum, geo_card e, ext_card e]

private theorem block_le_injective {c d : Code K} (h : block e c ⊆ block e d) :
    c = d := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨h₂,h₃⟩ := powers hq
  by_contra hn
  have hp : codePoly q c - codePoly q d ≠ 0 :=
    sub_ne_zero.mpr (fun he => hn (poly_injective hq he))
  have he (i : Dir F) : (codePoly q c).eval (e (normal i)) =
      (codePoly q d).eval (e (normal i)) :=
    h (show graphPoint e c i ∈ block e c from rfl)
  have hr := root_bound hp (fun i : Dir F => e (normal i))
    (e.injective.comp normal_injective)
    (fun i => by simpa using sub_eq_zero.mpr (he i))
  have hd := diff_degree (c := c) (d := d) (q := q) (D := q ^ 3)
    (by omega) (by omega) h₃.le (Or.inl le_rfl)
  exact (not_lt_of_ge (hr.trans hd)) (cube_lt_card_dir F)

private theorem newFlat_injective : Function.Injective (newFlat e) := by
  intro c d h
  exact block_le_injective e (show block e c ⊆ block e d from h.le)

theorem newFlat_isCoatom [Fintype K] [FiniteDimensional F K] (c : Code K) :
    IsCoatom (newFlat e c) := by
  classical
  refine maximal_gen (G := generators e) (B := block e c)
    (Or.inr (Or.inl ⟨c,rfl⟩)) ?_ ?_
  · intro he
    let i : Dir F := ⟨0, fun _ => 0⟩
    have h : (Sum.inl (Sum.inr i) : Ground F K) ∈ block e c := by
      rw [he]
      exact Set.mem_univ _
    exact h
  · intro H hH h
    rcases hH with ⟨g,s,rfl,hg,_⟩ | ⟨d,rfl⟩ | ⟨U,s,rfl,_,hs⟩
    · let f (i : Dir F) : ↥g :=
        ⟨.inl (i, (codePoly (Fintype.card F) c).eval (e (normal i))),
          h (show graphPoint e c i ∈ block e c from rfl)⟩
      have hf : Function.Injective f := by
        intro i j he
        exact congrArg Prod.fst (Sum.inl.inj (congrArg (fun z : ↥g => z.val) he))
      have hc : Fintype.card (Dir F) ≤ g.card := by
        simpa using Fintype.card_le_of_injective f hf
      have hpos : 0 < Fintype.card F ^ 3 := pow_pos Fintype.card_pos _
      have hdir := cube_lt_card_dir F
      omega
    · exact congrArg (block e) (block_le_injective e h).symm
    · have ha : c.1 ∈ s := h (show Sum.inr c.1 ∈ block e c from rfl)
      have hpos := Finset.card_pos.mpr ⟨_,ha⟩
      have hd : Module.finrank F U ≤ 3 := by
        rcases hs with hs | ⟨hs,_⟩ <;> omega
      let f (i : Dir F) : U :=
        ⟨(e (normal i), (codePoly (Fintype.card F) c).eval (e (normal i))),
          h (show graphPoint e c i ∈ block e c from rfl)⟩
      have hf : Function.Injective f := by
        intro i j hij
        exact normal_injective (e.injective (congrArg (fun u : U => u.val.1) hij))
      letI := Fintype.ofFinite U
      have hc := Fintype.card_le_of_injective f hf
      have hb : 1 ≤ Fintype.card F := Fintype.card_pos
      have hpow : Fintype.card F ^ Module.finrank F U ≤ Fintype.card F ^ 3 := by
        gcongr
      rw [card_space F U] at hc
      exact ((not_lt_of_ge (hc.trans hpow)) (cube_lt_card_dir F)).elim

theorem newFlat_count [Fintype K] :
    Nat.card (Set.range (newFlat e)) = Fintype.card F ^ 16 := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (newFlat_injective e)),
    Nat.card_eq_fintype_card]
  simp [Code, ext_card e] <;> ring

abbrev NewThrough (a : K) :=
  {Y : Flats e // Y ∈ Set.range (newFlat e) ∧ (Sum.inr a : Ground F K) ∈ Y.val}

theorem newFlat_through_aux [Fintype K] (a : K) :
    Nat.card (NewThrough e a) = Fintype.card F ^ 12 := by
  let f (z : K × K × K) : NewThrough e a :=
    ⟨newFlat e (a,z), ⟨(a,z), rfl⟩, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro z w h
      have he : newFlat e (a,z) = newFlat e (a,w) := congrArg Subtype.val h
      exact congrArg Prod.snd (newFlat_injective e he)
    · intro Y
      obtain ⟨c,hc⟩ := Y.property.1
      have ha : a = c.1 := by
        change (Sum.inr a : Ground F K) ∈ (newFlat e c).val
        rw [hc]
        exact Y.property.2
      have he : (a,c.2) = c := Prod.ext ha rfl
      exact ⟨c.2, Subtype.ext ((congrArg (newFlat e) he).trans hc)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
  simp [ext_card e] <;> ring

private def members (c : Code K) : Option (Dir F) ≃ ↥(block e c) where
  toFun
    | none => ⟨.inr c.1, rfl⟩
    | some i => ⟨graphPoint e c i, rfl⟩
  invFun x := match x.val with
    | .inl (.inl (i,_)) => some i
    | _ => none
  left_inv x := by cases x <;> rfl
  right_inv := by
    rintro ⟨x,hx⟩
    rcases x with (⟨i,y⟩ | i) | a
    · change y = (codePoly (Fintype.card F) c).eval (e (normal i)) at hx
      subst y
      rfl
    · exact False.elim hx
    · change a = c.1 at hx
      subst a
      rfl

private theorem point_lt (x : Ground F K) (c : Code K) :
    pointFlat e x < newFlat e c ↔ x ∈ block e c := by
  constructor
  · intro h
    exact (show ({x} : Set _) ⊆ block e c from h.le) (Set.mem_singleton _)
  · intro hx
    refine lt_of_le_of_ne (show pointFlat e x ≤ newFlat e c from
      Set.singleton_subset_iff.mpr hx) ?_
    intro he
    have h : block e c ⊆ {x} := he.ge
    let i : Dir F := ⟨0, fun _ => 0⟩
    have ha : (Sum.inr c.1 : Ground F K) = x :=
      h (show Sum.inr c.1 ∈ block e c from rfl)
    have hg : graphPoint e c i = x := h (show graphPoint e c i ∈ block e c from rfl)
    cases hg.trans ha.symm

abbrev BlockFlags :=
  {t : Flats e × Flats e //
    IsAtom t.1 ∧ t.2 ∈ Set.range (newFlat e) ∧ t.1 < t.2}

private def mkFlag (z : Code K × Option (Dir F)) : BlockFlags e :=
  let m := members e z.1 z.2
  ⟨(pointFlat e m.val, newFlat e z.1), point_atom e m.val, ⟨_,rfl⟩,
    (point_lt e m.val z.1).mpr m.property⟩

private def flagEquiv : Code K × Option (Dir F) ≃ BlockFlags e :=
  Equiv.ofBijective (mkFlag e) (by
    constructor
    · rintro ⟨c,i⟩ ⟨d,j⟩ h
      have hcd : c = d :=
        newFlat_injective e (congrArg (fun t : BlockFlags e => t.val.2) h)
      subst d
      have hx : (members e c i).val = (members e c j).val :=
        point_injective e (congrArg (fun t : BlockFlags e => t.val.1) h)
      exact Prod.ext rfl ((members e c).injective (Subtype.ext hx))
    · intro t
      obtain ⟨c,hc⟩ := t.property.2.1
      obtain ⟨x,hx⟩ := atom_point e t.property.1
      have hlt : pointFlat e x < newFlat e c := by
        rw [hx, hc]
        exact t.property.2.2
      let m : ↥(block e c) := ⟨x,(point_lt e x c).mp hlt⟩
      obtain ⟨i,hi⟩ := (members e c).surjective m
      have hm : (members e c i).val = x := congrArg Subtype.val hi
      refine ⟨(c,i), Subtype.ext ?_⟩
      exact Prod.ext ((congrArg (pointFlat e) hm).trans hx) hc)

theorem block_flag_count [Fintype K] :
    Nat.card (BlockFlags e) =
      Fintype.card F ^ 16 * (gaussian (Fintype.card F) 4 1 + 1) := by
  rw [← Nat.card_congr (flagEquiv e), Nat.card_eq_fintype_card]
  simp [Code, Dir, ext_card e, Fin.sum_univ_succ, gaussian] <;> ring

private theorem rect_gen (g : Finset (Geo F K)) (s : Finset K)
    (hg : g.card ≤ 1) (hr : g.card + s.card ≤ 4) :
    rect g s ∈ generators e := Or.inl ⟨g,s,rfl,hg,hr⟩

def rectFlat (g : Finset (Geo F K)) (s : Finset K)
    (hg : g.card ≤ 1) (hr : g.card + s.card ≤ 4) : Flats e :=
  genFlat (rect_gen e g s hg hr)

include e in
private theorem fresh_aux [Fintype K] (s : Finset K) (hs : s.card ≤ 4) :
    ∃ a : K, a ∉ s := by
  classical
  by_contra! hall
  have hsub : (Finset.univ : Finset K) ⊆ s := fun a _ => hall a
  have hc : Fintype.card K ≤ s.card := by simpa using Finset.card_le_card hsub
  rw [ext_card e] at hc
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hp : (2 : ℕ) ^ 4 ≤ Fintype.card F ^ 4 := by gcongr
  omega

theorem rect_isCoatom [Fintype K] (g : Finset (Geo F K)) (s : Finset K)
    (hg : g.card ≤ 1) (hr : g.card + s.card = 4) :
    IsCoatom (rectFlat e g s hg hr.le) := by
  classical
  refine maximal_gen (rect_gen e g s hg hr.le) ?_ ?_
  · obtain ⟨a,ha⟩ := fresh_aux e s (by omega)
    intro he
    apply ha
    change (Sum.inr a : Ground F K) ∈ rect g s
    rw [he]
    exact Set.mem_univ _
  · intro H hH h
    rcases hH with ⟨g',t,rfl,_,ht⟩ | ⟨c,rfl⟩ | ⟨U,t,rfl,hd,ht⟩
    · have hgg : g ⊆ g' := fun p hp => h (show Sum.inl p ∈ rect g s from hp)
      have hst : s ⊆ t := fun a ha => h (show Sum.inr a ∈ rect g s from ha)
      have h₁ := Finset.card_le_card hgg
      have h₂ := Finset.card_le_card hst
      have hge := Finset.eq_of_subset_of_card_le hgg (by omega)
      have hse := Finset.eq_of_subset_of_card_le hst (by omega)
      rw [← hge, ← hse]
    · have hst : s ⊆ ({c.1} : Finset K) := fun a ha =>
        Finset.mem_singleton.mpr (show a = c.1 from h (show Sum.inr a ∈ rect g s from ha))
      have hc : s.card ≤ 1 := by simpa using Finset.card_le_card hst
      omega
    · have hst : s ⊆ t := fun a ha => h (show Sum.inr a ∈ rect g s from ha)
      have hc := Finset.card_le_card hst
      rcases ht with ht | ⟨ht,_⟩ <;> omega

/-- Exhaustiveness does not assume that a coatom came with a generator label. -/
theorem coatom_with_three_aux [Fintype K] (Y : Flats e) (hy : IsCoatom Y)
    (u : Finset K) (hu : 3 ≤ u.card)
    (hmem : ∀ a ∈ u, (Sum.inr a : Ground F K) ∈ Y.val) :
    ∃ (g : Finset (Geo F K)) (s : Finset K),
      Y.val = rect g s ∧ g.card ≤ 1 ∧ g.card + s.card = 4 := by
  classical
  rcases coatom_listed hy with ⟨g,s,he,hg,hr⟩ | ⟨c,he⟩ | ⟨U,s,he,hd,hr⟩
  · have hus : u ⊆ s := by
      intro a ha
      have hx := hmem a ha
      rw [he] at hx
      exact hx
    have hc := Finset.card_le_card hus
    refine ⟨g,s,he,hg,?_⟩
    by_contra hn
    obtain ⟨a,ha⟩ := fresh_aux e s (by omega)
    have hins : (insert a s).card = s.card + 1 := by simp [ha]
    have hr' : g.card + (insert a s).card = 4 := by omega
    let Z := rectFlat e g (insert a s) hg hr'.le
    have hle : Y ≤ Z := by
      change Y.val ⊆ rect g (insert a s)
      rw [he]
      intro z hz
      cases z with
      | inl p => exact hz
      | inr b => exact Finset.mem_insert_of_mem hz
    have hne : Y ≠ Z := by
      intro hh
      apply ha
      change (Sum.inr a : Ground F K) ∈ rect g s
      rw [← he, hh]
      exact (show a ∈ insert a s from Finset.mem_insert_self _ _)
    exact (rect_isCoatom e g (insert a s) hg hr').1
      (hy.2 Z (lt_of_le_of_ne hle hne))
  · have hsub : u ⊆ ({c.1} : Finset K) := by
      intro a ha
      have hx := hmem a ha
      rw [he] at hx
      exact Finset.mem_singleton.mpr hx
    have hc : u.card ≤ 1 := by simpa using Finset.card_le_card hsub
    omega
  · have hsub : u ⊆ s := by
      intro a ha
      have hx := hmem a ha
      rw [he] at hx
      exact hx
    have hc := Finset.card_le_card hsub
    rcases hr with hr | ⟨hr,_⟩ <;> omega

theorem rect_lower (g : Finset (Geo F K)) (s : Finset K)
    (hg : g.card ≤ 1) (hr : g.card + s.card ≤ 4) {X : Set (Ground F K)}
    (hx : X ⊆ rect g s) : hull (generators e) X = X := by
  classical
  let v := g.filter (fun p => (Sum.inl p : Ground F K) ∈ X)
  let t := s.filter (fun a => (Sum.inr a : Ground F K) ∈ X)
  have heq : X = rect v t := by
    ext z
    cases z with
    | inl p =>
      change (Sum.inl p : Ground F K) ∈ X ↔ p ∈ v
      exact ⟨fun h => Finset.mem_filter.mpr ⟨hx h,h⟩,
        fun h => (Finset.mem_filter.mp h).2⟩
    | inr a =>
      change (Sum.inr a : Ground F K) ∈ X ↔ a ∈ t
      exact ⟨fun h => Finset.mem_filter.mpr ⟨hx h,h⟩,
        fun h => (Finset.mem_filter.mp h).2⟩
  have hv : v.card ≤ g.card := Finset.card_le_card (Finset.filter_subset _ _)
  have ht : t.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [heq]
  exact (genFlat (rect_gen e v t (hv.trans hg) ((add_le_add hv ht).trans hr))).property

def rectInterval (g : Finset (Geo F K)) (s : Finset K)
    (hg : g.card ≤ 1) (hr : g.card + s.card ≤ 4) :
    Set.Iic (rectFlat e g s hg hr) ≃o Set.Iic (rect g s) where
  toFun Y := ⟨Y.val.val, Y.property⟩
  invFun X := ⟨⟨X.val, rect_lower e g s hg hr X.property⟩, X.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Family

private def children {A : Type*} (G : Set (Set A)) (s : Finset A) (k : ℕ) :
    Finset (Finset A) := by
  classical
  exact (s.powersetCard k).filter (fun t => hull G (t : Set A) = (t : Set A))

/-- Select nested closed subsets in descending order of size. In a Boolean
interval size is rank, so decreasing selected ranks give strict flags. -/
def SizeFlags {A : Type*} (G : Set (Set A)) : List ℕ → Finset A → Type _
  | [], _ => PUnit
  | k :: ks, s => Σ t : ↥(children G s k), SizeFlags G ks t.val

def booleanWays : List ℕ → ℕ → ℕ
  | [], _ => 1
  | k :: ks, n => n.choose k * booleanWays ks k

private theorem flags_finite {A : Type*} (G : Set (Set A)) (ks : List ℕ) (s : Finset A) :
    Finite (SizeFlags G ks s) := by
  induction ks generalizing s with
  | nil => exact inferInstanceAs (Finite PUnit)
  | cons k ks ih =>
    letI : ∀ t : ↥(children G s k), Finite (SizeFlags G ks t.val) := fun t => ih t.val
    exact inferInstanceAs (Finite (Σ t : ↥(children G s k), SizeFlags G ks t.val))

private theorem sigma_count {I : Type*} [Fintype I] (P : I → Type*)
    (hf : ∀ i, Finite (P i)) (n : ℕ) (h : ∀ i, Nat.card (P i) = n) :
    Nat.card (Σ i, P i) = Fintype.card I * n := by
  classical
  letI : ∀ i, Fintype (P i) := fun i => @Fintype.ofFinite _ (hf i)
  have hc (i : I) : Fintype.card (P i) = n := by
    simpa only [Nat.card_eq_fintype_card] using h i
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [hc]

theorem boolean_flag_count {A : Type*} (G : Set (Set A)) (ks : List ℕ) (s : Finset A)
    (h : ∀ t : Finset A, t ⊆ s → hull G (t : Set A) = (t : Set A)) :
    Nat.card (SizeFlags G ks s) = booleanWays ks s.card := by
  classical
  induction ks generalizing s with
  | nil => simp [SizeFlags, booleanWays]
  | cons k ks ih =>
    have hC : children G s k = s.powersetCard k := by
      ext t
      constructor
      · intro ht
        exact (Finset.mem_filter.mp ht).1
      · intro ht
        exact Finset.mem_filter.mpr ⟨ht,h t (Finset.mem_powersetCard.mp ht).1⟩
    have hc (t : ↥(children G s k)) : Nat.card (SizeFlags G ks t.val) = booleanWays ks k := by
      have ht : t.val ∈ s.powersetCard k := (Finset.mem_filter.mp t.property).1
      obtain ⟨hts,htk⟩ := Finset.mem_powersetCard.mp ht
      simpa only [htk] using ih (s := t.val) (fun u hu => h u (hu.trans hts))
    change Nat.card (Σ t : ↥(children G s k), SizeFlags G ks t.val) = _
    rw [sigma_count (fun t : ↥(children G s k) => SizeFlags G ks t.val)
      (fun t => flags_finite G ks t.val) (booleanWays ks k) hc]
    simp [hC, booleanWays, Finset.card_powersetCard]

abbrev Choice (A : Type*) [Fintype A] (k : ℕ) :=
  ↥((Finset.univ : Finset A).powersetCard k)

private theorem choice_size {A : Type*} [Fintype A] {k : ℕ} (s : Choice A k) :
    s.val.card = k := (Finset.mem_powersetCard.mp s.property).2

abbrev RowIndex (F K : Type*) [Fintype F] [Fintype K] (i j : ℕ) :=
  Choice (Geo F K) i × Choice K j

section Rows

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [Fintype K]
variable (e : (Fin 4 → F) ≃ₗ[F] K)

def rowFlat {i j : ℕ} (hi : i ≤ 1) (hr : i + j ≤ 4) (z : RowIndex F K i j) :
    Flats e :=
  rectFlat e z.1.val z.2.val ((choice_size z.1).le.trans hi)
    ((add_le_add (choice_size z.1).le (choice_size z.2).le).trans hr)

private theorem row_injective {i j : ℕ} (hi : i ≤ 1) (hr : i + j ≤ 4) :
    Function.Injective (rowFlat e hi hr) := by
  intro z w he
  have hh : rect z.1.val z.2.val = rect w.1.val w.2.val := congrArg Subtype.val he
  apply Prod.ext
  · apply Subtype.ext
    apply Finset.ext
    intro p
    exact Iff.of_eq (congrArg (fun X : Set (Ground F K) => Sum.inl p ∈ X) hh)
  · apply Subtype.ext
    apply Finset.ext
    intro a
    exact Iff.of_eq (congrArg (fun X : Set (Ground F K) => Sum.inr a ∈ X) hh)

include e in
private theorem index_card (i j : ℕ) :
    Fintype.card (RowIndex F K i j) =
      (gaussian (Fintype.card F) 8 1).choose i * (Fintype.card F ^ 4).choose j := by
  calc
    _ = (Fintype.card (Geo F K)).choose i * (Fintype.card K).choose j := by
      simp [RowIndex, Choice]
    _ = _ := by rw [geo_card e, ext_card e]

theorem row_multiplicity {i j : ℕ} (hi : i ≤ 1) (hr : i + j ≤ 4) :
    Nat.card (Set.range (rowFlat e hi hr)) =
      (gaussian (Fintype.card F) 8 1).choose i * (Fintype.card F ^ 4).choose j := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (row_injective e hi hr)),
    Nat.card_eq_fintype_card]
  exact index_card e i j

abbrev RowFlags (i j : ℕ) (ks : List ℕ) :=
  Σ z : RowIndex F K i j, SizeFlags (generators e) ks (z.1.val.disjSum z.2.val)

theorem row_flag_count (i j : ℕ) (hi : i ≤ 1) (hr : i + j ≤ 4) (ks : List ℕ) :
    Nat.card (RowFlags e i j ks) =
      (gaussian (Fintype.card F) 8 1).choose i * (Fintype.card F ^ 4).choose j *
        booleanWays ks (i + j) := by
  classical
  have hc (z : RowIndex F K i j) :
      Nat.card (SizeFlags (generators e) ks (z.1.val.disjSum z.2.val)) =
        booleanWays ks (i + j) := by
    have hclosed (t : Finset (Ground F K)) (ht : t ⊆ z.1.val.disjSum z.2.val) :
        hull (generators e) (t : Set (Ground F K)) = (t : Set (Ground F K)) := by
      apply rect_lower e z.1.val z.2.val ((choice_size z.1).le.trans hi)
        ((add_le_add (choice_size z.1).le (choice_size z.2).le).trans hr)
      rw [← rect_carrier]
      exact fun _ hx => ht hx
    simpa only [Finset.card_disjSum, choice_size] using
      boolean_flag_count (generators e) ks (z.1.val.disjSum z.2.val) hclosed
  change Nat.card (Σ z : RowIndex F K i j,
    SizeFlags (generators e) ks (z.1.val.disjSum z.2.val)) = _
  rw [sigma_count (fun z : RowIndex F K i j =>
      SizeFlags (generators e) ks (z.1.val.disjSum z.2.val))
    (fun z => flags_finite _ _ _) (booleanWays ks (i + j)) hc, index_card e]

theorem last_two_rows (ks : List ℕ) :
    Nat.card (RowFlags e 1 3 ks) =
      gaussian (Fintype.card F) 8 1 * (Fintype.card F ^ 4).choose 3 * booleanWays ks 4 ∧
    Nat.card (RowFlags e 0 4 ks) =
      (Fintype.card F ^ 4).choose 4 * booleanWays ks 4 := by
  constructor
  · simpa using row_flag_count e 1 3 (by decide) (by decide) ks
  · simpa using row_flag_count e 0 4 (by decide) (by decide) ks

end Rows
end
end CFHStageThree

#print axioms CFHStageThree.same_aux_agreement
#print axioms CFHStageThree.agreement_finrank
#print axioms CFHStageThree.alpha_one
#print axioms CFHStageThree.newFlat_isCoatom
#print axioms CFHStageThree.newFlat_count
#print axioms CFHStageThree.newFlat_through_aux
#print axioms CFHStageThree.block_flag_count
#print axioms CFHStageThree.rect_isCoatom
#print axioms CFHStageThree.coatom_with_three_aux
#print axioms CFHStageThree.rect_lower
#print axioms CFHStageThree.rectInterval
#print axioms CFHStageThree.boolean_flag_count
#print axioms CFHStageThree.row_multiplicity
#print axioms CFHStageThree.row_flag_count
#print axioms CFHStageThree.last_two_rows
```

For the presented lattice, the file proves the atom count, graph-block multiplicities and point incidences, and every flag contribution from the `(1,3)` and `(0,4)` hyperplane rows; the full flag table and matroid exchange are not proved.
