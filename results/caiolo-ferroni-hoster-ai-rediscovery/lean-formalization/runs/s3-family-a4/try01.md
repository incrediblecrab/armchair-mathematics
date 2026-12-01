```lean
import Mathlib

namespace CFHStageThree

noncomputable section

/-- Gaussian coefficients, with the recurrence oriented as in the verifier. -/
def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian q n k + q ^ (k + 1) * gaussian q n (k + 1)

/- A direction in a four-dimensional space is represented by its last
   nonzero coordinate (normalized to one) and the coordinates before it. -/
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
  simp [Dir, Fintype.card_sigma, Fintype.card_fun, Fin.sum_univ_succ, gaussian] <;> ring

private theorem cube_lt_card_dir (F : Type*) [Fintype F] :
    Fintype.card F ^ 3 < Fintype.card (Dir F) := by
  let q := Fintype.card F
  calc
    q ^ 3 < q ^ 3 + (1 + q + q ^ 2) := by omega
    _ = Fintype.card (Dir F) := by rw [card_dir]; simp [q, gaussian] <;> ring

/- Projective points in K ⊕ K: either the first K-coordinate is
   normalized and the second is arbitrary, or the first vanishes and
   the second is normalized. The outer right summand consists of free points. -/
abbrev Ground (F K : Type*) := ((Dir F × K) ⊕ Dir F) ⊕ K
abbrev Code (K : Type*) := K × K × K × K

open Polynomial

private def poly {K : Type*} [Field K] (q : ℕ) (c : Code K) : Polynomial K :=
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
    Function.Injective (poly (K := K) q) := by
  obtain ⟨h₂, h₃⟩ := powers hq
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have ha := congrArg (fun p : Polynomial K => p.coeff (q ^ 3)) h
  have hu := congrArg (fun p : Polynomial K => p.coeff 1) h
  have hv := congrArg (fun p : Polynomial K => p.coeff q) h
  have hw := congrArg (fun p : Polynomial K => p.coeff (q ^ 2)) h
  simp (disch := omega) [poly, Polynomial.coeff_monomial] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {K : Type*} [Field K] {q D : ℕ} {c d : Code K}
    (h₁ : 1 ≤ D) (h₂ : q ≤ D) (h₃ : q ^ 2 ≤ D)
    (h₄ : q ^ 3 ≤ D ∨ c.1 = d.1) :
    (poly q c - poly q d).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rcases h₄ with h | h
  · simp (disch := omega) [poly, Polynomial.coeff_monomial]
  · simp (disch := omega) [poly, Polynomial.coeff_monomial, h]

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
    _ ≤ p.roots.card := by exact?
    _ ≤ p.natDegree := Polynomial.card_roots' _

/-- For distinct labels at the same auxiliary point, even in affine
    coordinates the two maps agree on at most q² inputs. -/
theorem same_aux_agreement {K : Type*} [Field K] {q : ℕ} (hq : 1 < q)
    {c d : Code K} (hne : c ≠ d) (ha : c.1 = d.1) (s : Finset K)
    (hs : ∀ x ∈ s, (poly q c).eval x = (poly q d).eval x) :
    s.card ≤ q ^ 2 := by
  have hp : poly q c - poly q d ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (poly_injective hq he))
  have h := root_bound hp (fun x : ↥s => x.val) Subtype.val_injective
    (fun x => by simpa using sub_eq_zero.mpr (hs x x.property))
  obtain ⟨h₂, _⟩ := powers hq
  have hd := diff_degree (c := c) (d := d) (q := q) (D := q ^ 2)
    (by omega) h₂.le le_rfl (Or.inr ha)
  simpa using h.trans hd

/- The lattice generated under intersections by a collection of flats.
   Its order is actual inclusion of subsets of the ground set. -/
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
  ⟨X, le_antisymm (fun _ hx => hx X h Subset.rfl) (le_hull G X)⟩

instance {A : Type*} (G : Set (Set A)) : Lattice (Closed G) where
  __ := inferInstanceAs (PartialOrder {X : Set A // hull G X = X})
  sup x y := ⟨hull G (x.val ∪ y.val), hull_idem G _⟩
  le_sup_left x y := fun _ hx => le_hull G (x.val ∪ y.val) (Or.inl hx)
  le_sup_right x y := fun _ hy => le_hull G (x.val ∪ y.val) (Or.inr hy)
  sup_le x y z hx hy := hull_min z.property (Set.union_subset hx hy)
  inf x y := ⟨x.val ∩ y.val, le_antisymm
    (fun _ h => ⟨hull_min x.property Set.inter_subset_left h,
      hull_min y.property Set.inter_subset_right h⟩) (le_hull G _)⟩
  inf_le_left _ _ := fun _ h => h.1
  inf_le_right _ _ := fun _ h => h.2
  le_inf _ _ _ h k := fun _ hx => ⟨h hx, k hx⟩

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

section Family

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
variable (e : (Fin 4 → F) ≃ₗ[F] K)

private def vector : (Dir F × K) ⊕ Dir F → K × K
  | .inl (i,y) => (e (normal i), y)
  | .inr i => (0, e (normal i))

private def old (U : Submodule F (K × K)) (s : Finset K) : Set (Ground F K)
  | .inl P => vector e P ∈ U
  | .inr a => a ∈ s

def block (c : Code K) : Set (Ground F K)
  | .inl (.inl (i,y)) => y = (poly (Fintype.card F) c).eval (e (normal i))
  | .inl (.inr _) => False
  | .inr a => a = c.1

private def graphPoint (c : Code K) (i : Dir F) : Ground F K :=
  .inl (.inl (i, (poly (Fintype.card F) c).eval (e (normal i))))

/-- The published flat presentation: retain the lower product flats,
    discard absorbed old hyperplanes, and insert the graph blocks.
    Empty and singleton flats are listed explicitly as redundant generators. -/
def generators : Set (Set (Ground F K)) :=
  {H | H = ∅ ∨ (∃ x, H = {x}) ∨ (∃ c, H = block e c) ∨
    ∃ (U : Submodule F (K × K)) (s : Finset K), H = old e U s ∧
      (Module.finrank F U + s.card ≤ 3 ∨
       Module.finrank F U + s.card = 4 ∧ ∀ c, ¬ old e U s ⊆ block e c)}

abbrev Flats := Closed (generators e)

instance : OrderBot (Flats e) where
  bot := genFlat (G := generators e) (X := ∅) (Or.inl rfl)
  bot_le _ := Set.empty_subset _

private def pointFlat (x : Ground F K) : Flats e :=
  genFlat (X := {x}) (Or.inr (Or.inl ⟨x, rfl⟩))

def newFlat (c : Code K) : Flats e :=
  genFlat (X := block e c) (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))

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
  have hb : pointFlat e x = ⊥ := by
    apply h.2
    exact lt_of_le_of_ne hle he
  exact (point_atom e x).1 hb

private def atomEquiv : Ground F K ≃ {Y : Flats e // IsAtom Y} :=
  Equiv.ofBijective (fun x => ⟨pointFlat e x, point_atom e x⟩) (by
    constructor
    · intro x y h
      exact point_injective e (congrArg Subtype.val h)
    · rintro ⟨Y,hY⟩
      obtain ⟨x,hx⟩ := atom_point e hY
      exact ⟨x, Subtype.ext hx⟩)

private theorem ext_card [Fintype K] (b : (Fin 4 → F) ≃ₗ[F] K) :
    Fintype.card K = Fintype.card F ^ 4 := by
  simpa [Fintype.card_fun] using (Fintype.card_congr b.toEquiv).symm

/-- The entire flag count for S = {1}, not just the geometric contribution. -/
theorem alpha_one [Fintype K] :
    Nat.card {Y : Flats e // IsAtom Y} =
      gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  rw [← Nat.card_congr (atomEquiv e), Nat.card_eq_fintype_card]
  simp [Ground, card_dir, ext_card e, gaussian] <;> ring

private theorem block_le_injective {c d : Code K} (h : block e c ⊆ block e d) :
    c = d := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := by
    change 1 < Fintype.card F
    first | exact Fintype.one_lt_card | exact?
  obtain ⟨h₂,h₃⟩ := powers hq
  by_contra hn
  have hp : poly q c - poly q d ≠ 0 :=
    sub_ne_zero.mpr (fun he => hn (poly_injective hq he))
  have he (i : Dir F) : (poly q c).eval (e (normal i)) =
      (poly q d).eval (e (normal i)) :=
    h (show graphPoint e c i ∈ block e c from rfl)
  have hr := root_bound hp (fun i : Dir F => e (normal i))
    (e.injective.comp normal_injective)
    (fun i => by simpa using sub_eq_zero.mpr (he i))
  have hd := diff_degree (c := c) (d := d) (q := q) (D := q ^ 3)
    (by omega) (by omega) h₃.le (Or.inl le_rfl)
  have hg : q ^ 3 < Fintype.card (Dir F) := cube_lt_card_dir F
  omega

private theorem newFlat_injective : Function.Injective (newFlat e) := by
  intro c d h
  exact block_le_injective e (show block e c ⊆ block e d from h.le)

private theorem not_singleton (c : Code K) (x : Ground F K) :
    ¬ block e c ⊆ {x} := by
  intro h
  let i : Dir F := ⟨0, fun _ => 0⟩
  have ha : (Sum.inr c.1 : Ground F K) = x :=
    h (show Sum.inr c.1 ∈ block e c from rfl)
  have hg : graphPoint e c i = x := h (show graphPoint e c i ∈ block e c from rfl)
  cases hg.trans ha.symm

/-- A new block is intrinsically a coatom of the constructed lattice. -/
theorem newFlat_isCoatom [Fintype K] [FiniteDimensional F K] (c : Code K) :
    IsCoatom (newFlat e c) := by
  classical
  apply maximal_gen
  · intro he
    let i : Dir F := ⟨0, fun _ => 0⟩
    have h : (Sum.inl (Sum.inr i) : Ground F K) ∈ block e c := by
      rw [he]
      exact Set.mem_univ _
    exact h
  · intro H hH h
    rcases hH with rfl | ⟨x,rfl⟩ | ⟨d,rfl⟩ | ⟨U,s,rfl,hs⟩
    · exact False.elim (h (show Sum.inr c.1 ∈ block e c from rfl))
    · exact (not_singleton e c x h).elim
    · exact congrArg (block e) (block_le_injective e h).symm
    · have ha : c.1 ∈ s := h (show Sum.inr c.1 ∈ block e c from rfl)
      have hpos := Finset.card_pos.mpr ⟨_,ha⟩
      have hd : Module.finrank F U ≤ 3 := by
        rcases hs with hs | ⟨hs,_⟩ <;> omega
      let f (i : Dir F) : U :=
        ⟨(e (normal i), (poly (Fintype.card F) c).eval (e (normal i))),
          h (show graphPoint e c i ∈ block e c from rfl)⟩
      have hf : Function.Injective f := by
        intro i j hij
        exact normal_injective (e.injective (congrArg (fun u : U => u.val.1) hij))
      letI := Fintype.ofFinite U
      have hc := Fintype.card_le_of_injective f hf
      have hU : Fintype.card U = Fintype.card F ^ Module.finrank F U := by
        simpa [Fintype.card_fun] using
          Fintype.card_congr (Module.finBasis F U).equivFun.toEquiv
      have hb : 1 ≤ Fintype.card F := Fintype.card_pos
      have hpow : Fintype.card F ^ Module.finrank F U ≤ Fintype.card F ^ 3 := by
        gcongr
      have := cube_lt_card_dir F
      omega

/-- The multiplicity b in the truncated (4,1) row counts distinct flats. -/
theorem newFlat_count [Fintype K] :
    Nat.card (Set.range (newFlat e)) = Fintype.card F ^ 16 := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (newFlat_injective e)),
    Nat.card_eq_fintype_card]
  simp [Code, ext_card e] <;> ring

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
    · change y = (poly (Fintype.card F) c).eval (e (normal i)) at hx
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
    have hle : pointFlat e x ≤ newFlat e c := Set.singleton_subset_iff.mpr hx
    exact lt_of_le_of_ne hle (fun he => not_singleton e c x he.ge)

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
    · rintro ⟨⟨L,H⟩,hL,⟨c,rfl⟩,hlt⟩
      obtain ⟨x,hx⟩ := atom_point e hL
      subst L
      let m : ↥(block e c) := ⟨x,(point_lt e x c).mp hlt⟩
      obtain ⟨i,hi⟩ := (members e c).surjective m
      refine ⟨(c,i), Subtype.ext ?_⟩
      exact Prod.ext (congrArg (pointFlat e) (congrArg Subtype.val hi)) rfl)

/-- The entire new-hyperplane contribution to the verifier's {1,4} entry. -/
theorem block_flag_count [Fintype K] :
    Nat.card (BlockFlags e) =
      Fintype.card F ^ 16 * (gaussian (Fintype.card F) 4 1 + 1) := by
  rw [← Nat.card_congr (flagEquiv e), Nat.card_eq_fintype_card]
  simp [Code, card_dir, ext_card e] <;> ring

end Family
end
end CFHStageThree

#print axioms CFHStageThree.same_aux_agreement
#print axioms CFHStageThree.alpha_one
#print axioms CFHStageThree.newFlat_isCoatom
#print axioms CFHStageThree.newFlat_count
#print axioms CFHStageThree.block_flag_count
```

For the flat-lattice presentation, the file proves the full rank-one count, the same-auxiliary agreement bound, and the graph-block contributions to the `{4}` and `{1,4}` flag counts; the other hyperplane classes and flag counts remain open here.
