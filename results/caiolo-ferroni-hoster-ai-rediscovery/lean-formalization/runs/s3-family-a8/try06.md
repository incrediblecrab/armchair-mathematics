```lean
import Mathlib

noncomputable section

namespace CFHStage3

set_option maxHeartbeats 1600000

namespace Intersections

variable {D : Type*} [CompleteLattice D]

def hull (G : Set D) (x : D) : D :=
  sInf {z : D | z ∈ G ∧ x ≤ z}

private theorem extensive (G : Set D) (x : D) : x ≤ hull G x :=
  le_sInf fun _ hz => hz.2

theorem hull_le {G : Set D} {x z : D} (hz : z ∈ G) (h : x ≤ z) :
    hull G x ≤ z :=
  sInf_le (show z ∈ {v : D | v ∈ G ∧ x ≤ v} from ⟨hz, h⟩)

private theorem mono (G : Set D) {x y : D} (h : x ≤ y) :
    hull G x ≤ hull G y :=
  le_sInf fun _ hz => hull_le hz.1 (h.trans hz.2)

private theorem idem (G : Set D) (x : D) : hull G (hull G x) = hull G x :=
  le_antisymm (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (extensive G _)

abbrev Fixed (G : Set D) := {x : D // hull G x = x}

theorem fixed_of_mem {G : Set D} {x : D} (hx : x ∈ G) : hull G x = x :=
  le_antisymm (hull_le hx le_rfl) (extensive G x)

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

abbrev Grass (F V : Type) [Field F] [AddCommGroup V] [Module F V] (i : ℕ) :=
  {U : Submodule F V // Module.finrank F U = i}

private theorem finiteGrass (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    [Finite V] (i : ℕ) : Finite (Grass F V i) :=
  Finite.of_injective (fun U : Grass F V i => (U.1 : Set V))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

private theorem spaceCard (F : Type) [Field F] [Fintype F] {V : Type}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V] :
    Fintype.card V = (Fintype.card F) ^ Module.finrank F V := by
  classical
  simpa using Fintype.card_congr (Module.finBasis F V).equivFun.toEquiv

abbrev Ambient (F K : Type) [Field F] [Field K] [Algebra F K] :=
  Submodule F (K × K) × Set K

abbrev Params (K : Type) := K × K × K × K

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- Ambient rank; a coalesced hyperplane has ambient weight five. -/
def weight (x : Ambient F K) : ℕ :=
  Module.finrank F x.1 + x.2.ncard

variable (F K) [Fintype F]

def block (a u v w : K) : Ambient F K :=
  let q := Fintype.card F
  (Submodule.span F {z : K × K |
    z.2 = u * z.1 + v * z.1 ^ q + w * z.1 ^ (q ^ 2) + a * z.1 ^ (q ^ 3)}, {a})

def blockAt (c : Params K) : Ambient F K :=
  block F K c.1 c.2.1 c.2.2.1 c.2.2.2

def Ordinary (x : Ambient F K) : Prop :=
  weight x < 4 ∨ (weight x = 4 ∧ ∀ c : Params K, ¬ x ≤ blockAt F K c)

def generators : Set (Ambient F K) :=
  {x | Ordinary F K x ∨ ∃ c : Params K, blockAt F K c = x}

abbrev Flat := Fixed (generators F K)

variable {F K}

private theorem ordinary_fixed {x : Ambient F K} (hx : Ordinary F K x) :
    hull (generators F K) x = x :=
  fixed_of_mem (show x ∈ generators F K from Or.inl hx)

private theorem ordinary_size {x : Ambient F K} (hx : Ordinary F K x) :
    weight x ≤ 4 := by
  rcases hx with h | ⟨h, _⟩ <;> omega

def blockFlat (c : Params K) : Flat F K :=
  ⟨blockAt F K c, fixed_of_mem
    (show blockAt F K c ∈ generators F K from Or.inr ⟨c, rfl⟩)⟩

variable [Fintype K]

theorem field_card_four (coord : K ≃ₗ[F] (Fin 4 → F)) :
    Fintype.card K = (Fintype.card F) ^ 4 := by
  simpa using Fintype.card_congr coord.toEquiv

private theorem params_card (coord : K ≃ₗ[F] (Fin 4 → F)) :
    Nat.card (Params K) = (Fintype.card F) ^ 16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, field_card_four coord]
  ring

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
    (hp : x.1 ≠ ⊤) (hr : weight x.1 = 4)
    (hn : ∀ c : Params K, ¬ x.1 ≤ blockAt F K c) : IsCoatom x := by
  refine ⟨fun h => hp (congrArg Subtype.val h), ?_⟩
  intro y hxy
  by_contra hy
  have hy' : y.1 ≠ ⊤ := fun e => hy (Subtype.ext e)
  obtain ⟨g, hg, hyg⟩ := boundedByGenerator y hy'
  have hxg := lt_of_lt_of_le (show x.1 < y.1 from hxy) hyg
  rcases hg with ho | ⟨c, rfl⟩
  · have hlt := weight_strict hxg
    have hs := ordinary_size ho
    omega
  · exact hn c hxg.le

private theorem not_below_block {x : Ambient F K} (ht : 2 ≤ x.2.ncard)
    (c : Params K) : ¬ x ≤ blockAt F K c := by
  intro hb
  have hs : x.2 ⊆ ({c.1} : Set K) := hb.2
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_singleton] at hc
  omega

private theorem ordinary_of_two_aux {x : Ambient F K}
    (hs : weight x ≤ 4) (ht : 2 ≤ x.2.ncard) : Ordinary F K x := by
  rcases lt_or_eq_of_le hs with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, not_below_block ht⟩

section Graphs

private theorem add_p_power (p : ℕ) [ExpChar K p] (n : ℕ) (x y : K) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p n]
    simp only [pow_mul, ih]
    exact map_add (frobenius K p) _ _

private def wordMap (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e)
    (a u v w : K) : K →ₗ[F] K := by
  let q := Fintype.card F
  have ha (x y : K) (n : ℕ) :
      (x + y) ^ (q ^ n) = x ^ (q ^ n) + y ^ (q ^ n) := by
    rw [show q = p ^ e from hq, ← pow_mul]
    exact add_p_power p (e * n) x y
  refine
    { toFun := fun x => u * x + v * x ^ q + w * x ^ (q ^ 2) + a * x ^ (q ^ 3)
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    have h₁ : (x + y) ^ q = x ^ q + y ^ q := by
      simpa only [pow_one] using ha x y 1
    rw [h₁, ha x y 2, ha x y 3]
    ring
  · intro c x
    have hc (n : ℕ) : c ^ (q ^ n) = c := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ q n, pow_mul, ih]
        exact FiniteField.pow_card c
    have hk (n : ℕ) :
        (algebraMap F K c) ^ (q ^ n) = algebraMap F K c := by
      simpa only [map_pow] using congrArg (algebraMap F K) (hc n)
    have h₁ : (algebraMap F K c) ^ q = algebraMap F K c := by
      simpa only [pow_one] using hk 1
    change u * (c • x) + v * (c • x) ^ q + w * (c • x) ^ (q ^ 2) +
      a * (c • x) ^ (q ^ 3) =
      c • (u * x + v * x ^ q + w * x ^ (q ^ 2) + a * x ^ (q ^ 3))
    simp only [Algebra.smul_def, mul_pow, h₁, hk 2, hk 3]
    ring

private def graphSpace (f : K →ₗ[F] K) : Submodule F (K × K) where
  carrier := {z | z.2 = f z.1}
  zero_mem' := (map_zero f).symm
  add_mem' := by
    rintro ⟨x, s⟩ ⟨y, t⟩ hs ht
    change s = f x at hs
    change t = f y at ht
    change s + t = f (x + y)
    rw [hs, ht, map_add]
  smul_mem' := by
    rintro c ⟨x, s⟩ hs
    change s = f x at hs
    change c • s = f (c • x)
    rw [hs, map_smul]

private def graphDom (f : K →ₗ[F] K) : graphSpace f ≃ₗ[F] K where
  toFun z := z.1.1
  invFun t := ⟨(t, f t), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.2.symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem block_graph (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e)
    (a u v w : K) :
    (block F K a u v w).1 = graphSpace (wordMap p e hq a u v w) := by
  let f := wordMap p e hq a u v w
  change Submodule.span F {z : K × K | z.2 = f z.1} = graphSpace f
  exact le_antisymm (Submodule.span_le.mpr fun _ hz => hz)
    (fun _ hz => Submodule.subset_span hz)

theorem block_finrank (coord : K ≃ₗ[F] (Fin 4 → F))
    (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e) (c : Params K) :
    Module.finrank F (blockAt F K c).1 = 4 := by
  change Module.finrank F (block F K c.1 c.2.1 c.2.2.1 c.2.2.2).1 = 4
  rw [block_graph p e hq]
  calc
    _ = Module.finrank F (Fin 4 → F) := ((graphDom _).trans coord).finrank_eq
    _ = 4 := by simp

private theorem block_weight (coord : K ≃ₗ[F] (Fin 4 → F))
    (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e) (c : Params K) :
    weight (blockAt F K c) = 5 := by
  change Module.finrank F (blockAt F K c).1 + ({c.1} : Set K).ncard = 5
  rw [block_finrank coord p e hq, Set.ncard_singleton]

theorem block_coatom [FiniteDimensional F K] (coord : K ≃ₗ[F] (Fin 4 → F))
    (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e) (c : Params K) :
    IsCoatom (blockFlat (F := F) c) := by
  constructor
  · intro h
    have he : ({c.1} : Set K) = Set.univ :=
      congrArg (fun z : Flat F K => z.1.2) h
    obtain ⟨t, ht⟩ := exists_ne c.1
    exact ht (Set.mem_singleton_iff.mp (he.symm ▸ Set.mem_univ t))
  · intro y hxy
    by_contra hy
    have hp : y.1 ≠ ⊤ := fun h => hy (Subtype.ext h)
    obtain ⟨g, hg, hyg⟩ := boundedByGenerator y hp
    have hlt := weight_strict (lt_of_lt_of_le
      (show blockAt F K c < y.1 from hxy) hyg)
    have hle : weight g ≤ 5 := by
      rcases hg with ho | ⟨d, rfl⟩
      · have hs := ordinary_size ho
        omega
      · exact (block_weight coord p e hq d).le
    rw [block_weight coord p e hq] at hlt
    omega

end Graphs

section Separation

open Polynomial

private def wordPoly (q : ℕ) (a u v w : K) : Polynomial K :=
  monomial 1 u + monomial q v + monomial (q ^ 2) w + monomial (q ^ 3) a

private theorem eval_word (q : ℕ) (a u v w t : K) :
    (wordPoly q a u v w).eval t =
      u * t + v * t ^ q + w * t ^ (q ^ 2) + a * t ^ (q ^ 3) := by
  simp only [wordPoly, eval_add, eval_monomial, pow_one]

private theorem pow_strict {q i j : ℕ} (hq : 1 < q) (h : i < j) : q ^ i < q ^ j :=
  Nat.pow_lt_pow_right hq h

private theorem coefficients_zero {q : ℕ} (hq : 1 < q) {a u v w : K}
    (h : wordPoly q a u v w = 0) : a = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 := by
  have h₂ : q < q ^ 2 := by
    simpa only [pow_one] using pow_strict hq (by decide : 1 < 2)
  have h₃ : q ^ 2 < q ^ 3 := pow_strict hq (by decide)
  have h₁₂ := hq.trans h₂
  have h₂₃ := h₂.trans h₃
  have h₁₃ := h₁₂.trans h₃
  have hc (n : ℕ) := congrArg (fun P : Polynomial K => P.coeff n) h
  have H := And.intro (hc (q ^ 3)) (And.intro (hc 1) (And.intro (hc q) (hc (q ^ 2))))
  simp only [wordPoly, coeff_add, coeff_monomial, coeff_zero,
    if_neg hq.ne, if_neg hq.ne', if_neg h₂.ne, if_neg h₂.ne',
    if_neg h₃.ne, if_neg h₃.ne', if_neg h₁₂.ne, if_neg h₁₂.ne',
    if_neg h₂₃.ne, if_neg h₂₃.ne', if_neg h₁₃.ne, if_neg h₁₃.ne',
    add_zero, zero_add] at H
  simpa using H

private theorem monomial_bound (n : ℕ) (c : K) :
    (monomial n c).natDegree ≤ n := by
  calc
    (monomial n c).natDegree = (C c * X ^ n : Polynomial K).natDegree := by
      rw [C_mul_X_pow_eq_monomial]
    _ ≤ (C c : Polynomial K).natDegree + (X ^ n : Polynomial K).natDegree :=
      natDegree_mul_le
    _ = n := by simp

private theorem word_bounds {q : ℕ} (hq : 1 < q) (a u v w : K) :
    (wordPoly q a u v w).natDegree ≤ q ^ 3 ∧
      (a = 0 → (wordPoly q a u v w).natDegree ≤ q ^ 2) := by
  have h₂ : q < q ^ 2 := by
    simpa only [pow_one] using pow_strict hq (by decide : 1 < 2)
  have h₃ : q ^ 2 < q ^ 3 := pow_strict hq (by decide)
  have addBound {P Q : Polynomial K} {n : ℕ} (hP : P.natDegree ≤ n)
      (hQ : Q.natDegree ≤ n) : (P + Q).natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le hP hQ)
  let T : Polynomial K := monomial 1 u + monomial q v + monomial (q ^ 2) w
  have ht : T.natDegree ≤ q ^ 2 :=
    addBound (addBound ((monomial_bound 1 u).trans (hq.trans h₂).le)
      ((monomial_bound q v).trans h₂.le)) (monomial_bound _ w)
  constructor
  · exact addBound (ht.trans h₃.le) (monomial_bound _ a)
  · rintro rfl
    change (T + monomial (q ^ 3) (0 : K)).natDegree ≤ q ^ 2
    simpa only [map_zero, add_zero] using ht

private theorem root_bound (P : Polynomial K) (hn : P ≠ 0) (s : Finset K)
    (h : ∀ t ∈ s, P.eval t = 0) : s.card ≤ P.natDegree := by
  classical
  have hsub : s ⊆ P.roots.toFinset := fun t ht =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (h t ht))
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))

theorem block_unique_over_four [FiniteDimensional F K] (p e : ℕ) [ExpChar K p]
    (hq : Fintype.card F = p ^ e) (x : Ambient F K) (hx : 4 ≤ weight x)
    (c d : Params K) (h₁ : x ≤ blockAt F K c) (h₂ : x ≤ blockAt F K d) : c = d := by
  classical
  rcases c with ⟨a, u, v, w⟩
  rcases d with ⟨a', u', v', w'⟩
  let q := Fintype.card F
  have hQ : 1 < q := Fintype.one_lt_card
  let f := wordMap p e hq a u v w
  let g := wordMap p e hq a' u' v' w'
  have hu : x.1 ≤ graphSpace f :=
    (show x.1 ≤ (block F K a u v w).1 from h₁.1).trans_eq (block_graph p e hq ..)
  have hv : x.1 ≤ graphSpace g :=
    (show x.1 ≤ (block F K a' u' v' w').1 from h₂.1).trans_eq (block_graph p e hq ..)
  let proj : x.1 → K := fun z => z.1.1
  have hinj : Function.Injective proj := by
    intro z t ht
    apply Subtype.ext
    refine Prod.ext ht ?_
    have hz : z.1.2 = f z.1.1 := hu z.2
    have hy : t.1.2 = f t.1.1 := hu t.2
    exact hz.trans ((congrArg f ht).trans hy.symm)
  let s := Finset.univ.image proj
  have hsc : s.card = q ^ Module.finrank F x.1 := by
    change (Finset.univ.image proj).card = _
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact spaceCard F
  let P := wordPoly q (a - a') (u - u') (v - v') (w - w')
  have van (t : K) (ht : t ∈ s) : P.eval t = 0 := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ht
    have hz : z.1.2 = f (proj z) := hu z.2
    have hz' : z.1.2 = g (proj z) := hv z.2
    have eqw := hz.symm.trans hz'
    change u * proj z + v * proj z ^ q + w * proj z ^ (q ^ 2) + a * proj z ^ (q ^ 3) =
      u' * proj z + v' * proj z ^ q + w' * proj z ^ (q ^ 2) + a' * proj z ^ (q ^ 3) at eqw
    dsimp only [P]
    rw [eval_word]
    linear_combination eqw
  have hP : P = 0 := by
    by_contra hn
    have hc := root_bound P hn s van
    rw [hsc] at hc
    have bounds := word_bounds hQ (a - a') (u - u') (v - v') (w - w')
    have hdim : 4 ≤ Module.finrank F x.1 + x.2.ncard := hx
    have ha₁ : x.2 ⊆ ({a} : Set K) := h₁.2
    have ha₂ : x.2 ⊆ ({a'} : Set K) := h₂.2
    by_cases ha : a = a'
    · have hcard := Set.ncard_le_ncard ha₁
      rw [Set.ncard_singleton] at hcard
      have hlt : 2 < Module.finrank F x.1 := by omega
      exact (not_lt_of_ge (hc.trans (bounds.2 (sub_eq_zero.mpr ha)))) (pow_strict hQ hlt)
    · have hEmpty : x.2 = ∅ := by
        ext t
        constructor
        · intro ht
          exact (ha ((Set.mem_singleton_iff.mp (ha₁ ht)).symm.trans
            (Set.mem_singleton_iff.mp (ha₂ ht)))).elim
        · exact fun ht => False.elim ht
      rw [hEmpty, Set.ncard_empty, Nat.add_zero] at hdim
      have hlt : 3 < Module.finrank F x.1 := by omega
      exact (not_lt_of_ge (hc.trans bounds.1)) (pow_strict hQ hlt)
  obtain ⟨ha, hu', hv', hw⟩ := coefficients_zero hQ
    (show wordPoly q (a - a') (u - u') (v - v') (w - w') = 0 from hP)
  exact Prod.ext (sub_eq_zero.mp ha)
    (Prod.ext (sub_eq_zero.mp hu') (Prod.ext (sub_eq_zero.mp hv') (sub_eq_zero.mp hw)))

end Separation

variable [FiniteDimensional F K]

private theorem eq_of_above_ordinary {x g : Ambient F K}
    (hx : 4 ≤ weight x) (ho : Ordinary F K g) (hle : x ≤ g) : x = g := by
  by_contra hn
  have hlt := weight_strict (lt_of_le_of_ne hle hn)
  have hsize := ordinary_size ho
  omega

theorem hull_of_large_in_block (p e : ℕ) [ExpChar K p]
    (hq : Fintype.card F = p ^ e) (x : Ambient F K) (hx : 4 ≤ weight x)
    (c : Params K) (hc : x ≤ blockAt F K c) :
    hull (generators F K) x = blockAt F K c := by
  apply le_antisymm
  · exact hull_le (show blockAt F K c ∈ generators F K from Or.inr ⟨c, rfl⟩) hc
  · apply le_sInf
    rintro g ⟨hg, hxg⟩
    rcases hg with ho | ⟨d, rfl⟩
    · have he := eq_of_above_ordinary hx ho hxg
      subst g
      rcases ho with hlo | ⟨_, hn⟩
      · omega
      · exact (hn c hc).elim
    · have he : c = d := block_unique_over_four p e hq x hx c d hc hxg
      exact he ▸ le_rfl

theorem flat_iff (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e)
    (x : Ambient F K) :
    hull (generators F K) x = x ↔ x = ⊤ ∨ x ∈ generators F K := by
  constructor
  · intro h
    by_cases ht : x = ⊤
    · exact Or.inl ht
    right
    by_cases hlo : weight x < 4
    · exact Or.inl (Or.inl hlo)
    have hx : 4 ≤ weight x := by omega
    obtain ⟨g, hg, hxg⟩ := boundedByGenerator (⟨x, h⟩ : Flat F K) ht
    rcases hg with ho | ⟨c, rfl⟩
    · have he := eq_of_above_ordinary hx ho hxg
      subst g
      exact Or.inl ho
    · exact Or.inr ⟨c, (hull_of_large_in_block p e hq x hx c hxg).symm.trans h⟩
  · rintro (rfl | hg)
    · exact (⊤ : Flat F K).2
    · exact fixed_of_mem hg

theorem fixed_four_iff (coord : K ≃ₗ[F] (Fin 4 → F)) (p e : ℕ) [ExpChar K p]
    (hq : Fintype.card F = p ^ e) (x : Ambient F K) (hx : weight x = 4) :
    hull (generators F K) x = x ↔ ¬ ∃ c : Params K, x ≤ blockAt F K c := by
  constructor
  · rintro h ⟨c, hc⟩
    have he := congrArg weight (h.symm.trans (hull_of_large_in_block p e hq x hx.ge c hc))
    rw [hx, block_weight coord p e hq] at he
    omega
  · intro hn
    exact ordinary_fixed (Or.inr ⟨hx, fun c hc => hn ⟨c, hc⟩⟩)

theorem below_block_iff (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e)
    (x : Ambient F K) (c : Params K) (hc : x ≤ blockAt F K c) :
    hull (generators F K) x = x ↔ weight x < 4 ∨ x = blockAt F K c := by
  constructor
  · intro h
    by_cases hlo : weight x < 4
    · exact Or.inl hlo
    · exact Or.inr (h.symm.trans (hull_of_large_in_block p e hq x (by omega) c hc))
  · rintro (hlo | rfl)
    · exact ordinary_fixed (Or.inl hlo)
    · exact (blockFlat (F := F) c).2

theorem block_count (coord : K ≃ₗ[F] (Fin 4 → F)) (p e : ℕ) [ExpChar K p]
    (hq : Fintype.card F = p ^ e) :
    Nat.card (Set.range (blockFlat (F := F) (K := K))) = (Fintype.card F) ^ 16 := by
  have hi : Function.Injective (blockFlat (F := F) (K := K)) := by
    intro c d he
    have hw := block_weight coord p e hq c
    have hcd : blockAt F K c = blockAt F K d := congrArg Subtype.val he
    exact block_unique_over_four p e hq (blockAt F K c) (by omega) c d le_rfl hcd.le
  exact (Nat.card_congr (Equiv.ofInjective _ hi).symm).trans (params_card coord)

abbrev FixedAt {A : Type} (v : A → Ambient F K) :=
  {i : A // hull (generators F K) (v i) = v i}

private def partitionEquiv {A : Type} (P : A → Prop) :
    ({a // P a} ⊕ {a // ¬ P a}) ≃ A := by
  classical
  exact
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun a => if h : P a then .inl ⟨a, h⟩ else .inr ⟨a, h⟩
      left_inv := by rintro (⟨a, h⟩ | ⟨a, h⟩) <;> simp [h]
      right_inv := by intro a; by_cases h : P a <;> simp [h] }

private theorem survivor_count {A B : Type} [Finite A] (v : A → Ambient F K)
    (bad : B → A) (hi : Function.Injective bad)
    (h : ∀ i, hull (generators F K) (v i) = v i ↔ i ∉ Set.range bad) :
    Nat.card (FixedAt v) = Nat.card A - Nat.card B := by
  let e : FixedAt v ≃ {i : A // i ∉ Set.range bad} :=
    { toFun := fun i => ⟨i.1, (h i.1).mp i.2⟩
      invFun := fun i => ⟨i.1, (h i.1).mpr i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs := Nat.card_congr (partitionEquiv (fun i : A => i ∈ Set.range bad))
  rw [Nat.card_sum] at hs
  have hb : Nat.card {i : A // i ∈ Set.range bad} = Nat.card B :=
    Nat.card_congr (Equiv.ofInjective bad hi).symm
  rw [Nat.card_congr e]
  omega

def geoVal (U : Grass F (K × K) 4) : Ambient F K := (U.1, ∅)

def mixedVal (i : Grass F (K × K) 3 × K) : Ambient F K := (i.1.1, {i.2})

private theorem geoWeight (U : Grass F (K × K) 4) : weight (geoVal U) = 4 := by
  change Module.finrank F U.1 + (∅ : Set K).ncard = 4
  rw [U.2, Set.ncard_empty]

private theorem mixedWeight (i : Grass F (K × K) 3 × K) : weight (mixedVal i) = 4 := by
  change Module.finrank F i.1.1 + ({i.2} : Set K).ncard = 4
  rw [i.1.2, Set.ncard_singleton]

theorem geometric_four_count (coord : K ≃ₗ[F] (Fin 4 → F)) (p e : ℕ) [ExpChar K p]
    (hq : Fintype.card F = p ^ e) :
    Nat.card (FixedAt (geoVal (F := F) (K := K))) =
      Nat.card (Grass F (K × K) 4) - (Fintype.card F) ^ 16 := by
  letI : Finite (Grass F (K × K) 4) := finiteGrass F (K × K) 4
  let bad (c : Params K) : Grass F (K × K) 4 :=
    ⟨(blockAt F K c).1, block_finrank coord p e hq c⟩
  have inside (c : Params K) : geoVal (bad c) ≤ blockAt F K c :=
    ⟨le_rfl, Set.empty_subset _⟩
  have hi : Function.Injective bad := by
    intro c d he
    exact block_unique_over_four p e hq (geoVal (bad c)) (geoWeight _).ge c d
      (inside c) (by rw [he]; exact inside d)
  rw [← params_card coord]
  apply survivor_count geoVal bad hi
  intro U
  rw [fixed_four_iff coord p e hq _ (geoWeight U)]
  apply not_congr
  constructor
  · rintro ⟨c, hc⟩
    have hle : U.1 ≤ (bad c).1 := hc.1
    have he : U.1 = (bad c).1 := by
      by_contra hn
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hn)
      rw [U.2, (bad c).2] at hlt
      omega
    exact ⟨c, Subtype.ext he.symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, inside c⟩

private def slice (f : K →ₗ[F] K) (T : Submodule F K) : Submodule F (K × K) :=
  T.comap (LinearMap.fst F K K) ⊓ graphSpace f

private def project (U : Submodule F (K × K)) : Submodule F K :=
  U.map (LinearMap.fst F K K)

private def sliceDom (f : K →ₗ[F] K) (T : Submodule F K) : slice f T ≃ₗ[F] T where
  toFun z := ⟨z.1.1, z.2.1⟩
  invFun t := ⟨(t.1, f t.1), t.2, rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.2.2.symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem project_slice (f : K →ₗ[F] K) (T : Submodule F K) :
    project (slice f T) = T := by
  apply le_antisymm
  · rintro x ⟨z, hz, rfl⟩
    exact hz.1
  · intro x hx
    exact ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩

private theorem slice_project {f : K →ₗ[F] K} {U : Submodule F (K × K)}
    (h : U ≤ graphSpace f) : slice f (project U) = U := by
  apply le_antisymm
  · rintro ⟨x, y⟩ hz
    have hy : y = f x := hz.2
    obtain ⟨⟨t, s⟩, hm, ht⟩ := (show x ∈ project U from hz.1)
    change t = x at ht
    subst t
    have hm' : (x, s) ∈ U := hm
    have hs : s = f x := h hm'
    rw [hy, ← hs]
    exact hm'
  · intro z hz
    exact ⟨⟨z, hz, rfl⟩, h hz⟩

theorem three_one_count (coord : K ≃ₗ[F] (Fin 4 → F)) (p e : ℕ) [ExpChar K p]
    (hq : Fintype.card F = p ^ e) :
    Nat.card (FixedAt (mixedVal (F := F) (K := K))) =
      Nat.card (Grass F (K × K) 3) * (Fintype.card F) ^ 4 -
        (Fintype.card F) ^ 16 * Nat.card (Grass F K 3) := by
  letI : Finite (Grass F (K × K) 3) := finiteGrass F (K × K) 3
  let f (c : Params K) := wordMap p e hq c.1 c.2.1 c.2.2.1 c.2.2.2
  have hg (c : Params K) : (blockAt F K c).1 = graphSpace (f c) :=
    block_graph p e hq ..
  let bad (z : Params K × Grass F K 3) : Grass F (K × K) 3 × K :=
    (⟨slice (f z.1) z.2.1, (sliceDom (f z.1) z.2.1).finrank_eq.trans z.2.2⟩, z.1.1)
  have inside (z : Params K × Grass F K 3) : mixedVal (bad z) ≤ blockAt F K z.1 := by
    constructor
    · change slice (f z.1) z.2.1 ≤ (blockAt F K z.1).1
      rw [hg]
      exact inf_le_right
    · exact le_rfl
  have hi : Function.Injective bad := by
    intro z t he
    have hc := block_unique_over_four p e hq (mixedVal (bad z)) (mixedWeight _).ge
      z.1 t.1 (inside z) (by rw [he]; exact inside t)
    refine Prod.ext hc (Subtype.ext ?_)
    have H := congrArg (fun i : Grass F (K × K) 3 × K => project i.1.1) he
    change project (slice (f z.1) z.2.1) = project (slice (f t.1) t.2.1) at H
    simpa only [project_slice] using H
  have hex (i : Grass F (K × K) 3 × K) :
      (∃ c : Params K, mixedVal i ≤ blockAt F K c) ↔ i ∈ Set.range bad := by
    constructor
    · rintro ⟨c, h⟩
      have hin : i.1.1 ≤ graphSpace (f c) :=
        (show i.1.1 ≤ (blockAt F K c).1 from h.1).trans_eq (hg c)
      let T := project i.1.1
      have he : slice (f c) T = i.1.1 := slice_project hin
      have hd : Module.finrank F T = 3 := calc
        _ = Module.finrank F (slice (f c) T) := (sliceDom (f c) T).finrank_eq.symm
        _ = Module.finrank F i.1.1 := by rw [he]
        _ = 3 := i.1.2
      have ha : i.2 ∈ ({c.1} : Set K) := h.2 (Set.mem_singleton i.2)
      exact ⟨(c, ⟨T, hd⟩), Prod.ext (Subtype.ext he) (Set.mem_singleton_iff.mp ha).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.1, inside z⟩
  calc
    _ = Nat.card (Grass F (K × K) 3 × K) - Nat.card (Params K × Grass F K 3) := by
      apply survivor_count mixedVal bad hi
      intro i
      exact (fixed_four_iff coord p e hq _ (mixedWeight i)).trans (not_congr (hex i))
    _ = _ := by
      have hA : Nat.card (Grass F (K × K) 3 × K) =
          Nat.card (Grass F (K × K) 3) * Nat.card K := by rw [Nat.card_prod]
      have hB : Nat.card (Params K × Grass F K 3) =
          Nat.card (Params K) * Nat.card (Grass F K 3) := by rw [Nat.card_prod]
      have hK : Nat.card K = (Fintype.card F) ^ 4 :=
        Nat.card_eq_fintype_card.trans (field_card_four coord)
      rw [hA, hB, params_card coord, hK]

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
    Cell F K d j ≃ Grass F (K × K) d × ↥((Finset.univ : Finset K).powersetCard j) := by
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
    have hj : x.2.ncard = j := by simpa [x] using (Finset.mem_powersetCard.mp s.2).2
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

theorem cell_count (coord : K ≃ₗ[F] (Fin 4 → F)) (d j : ℕ)
    (h : d + j < 4 ∨ (d + j = 4 ∧ 2 ≤ j)) :
    Nat.card (Cell F K d j) =
      Nat.card (Grass F (K × K) d) * ((Fintype.card F) ^ 4).choose j := by
  classical
  rw [Nat.card_congr (cellEquiv (F := F) (K := K) d j h), Nat.card_prod]
  have hc : Nat.card ↥((Finset.univ : Finset K).powersetCard j) =
      (Fintype.card K).choose j := by simp [Nat.card_eq_fintype_card]
  rw [hc, field_card_four coord]

abbrev Choice (b : Ambient F K) (r : ℕ) :=
  {y : Flat F K // y.1 ≤ b ∧ weight y.1 = r}

/-- Ranks are supplied largest first. For strictly decreasing ranks the
inequalities are strict. A coalesced hyperplane is a bound, not a
weight-four choice. -/
def FlagsBelow : List ℕ → Ambient F K → Type
  | [], _ => Unit
  | r :: rs, b => Σ y : Choice b r, FlagsBelow rs y.1.1

def ProductFlags : List ℕ → Ambient F K → Type
  | [], _ => Unit
  | r :: rs, b =>
    Σ y : {x : Ambient F K // x ≤ b ∧ weight x = r}, ProductFlags rs y.1

def lowFlagEquiv (rs : List ℕ) (b : Ambient F K) (small : ∀ i ∈ rs, i < 4) :
    FlagsBelow rs b ≃ ProductFlags rs b := by
  induction rs generalizing b with
  | nil => exact Equiv.refl _
  | cons r rs ih =>
    have hr := small r (List.mem_cons_self ..)
    have hs : ∀ i ∈ rs, i < 4 := fun i hi => small i (List.mem_cons_of_mem _ hi)
    let lift (y : {x : Ambient F K // x ≤ b ∧ weight x = r}) : Choice b r :=
      ⟨⟨y.1, ordinary_fixed (Or.inl (by rw [y.2.2]; exact hr))⟩, y.2⟩
    refine
      { toFun := fun z => ⟨⟨z.1.1.1, z.1.2⟩, (ih z.1.1.1 hs) z.2⟩
        invFun := fun z => ⟨lift z.1, (ih z.1.1 hs).symm z.2⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨y, t⟩
      exact congrArg (fun u : FlagsBelow rs y.1.1 => (⟨y, u⟩ : FlagsBelow (r :: rs) b))
        ((ih y.1.1 hs).symm_apply_apply t)
    · rintro ⟨y, t⟩
      exact congrArg (fun u : ProductFlags rs y.1 => (⟨y, u⟩ : ProductFlags (r :: rs) b))
        ((ih y.1 hs).apply_symm_apply t)

theorem low_flag_count (rs : List ℕ) (b : Ambient F K) (small : ∀ i ∈ rs, i < 4) :
    Nat.card (FlagsBelow rs b) = Nat.card (ProductFlags rs b) :=
  Nat.card_congr (lowFlagEquiv rs b small)

private def uniformSigma {A B C : Type} {T : A → Type} (e : A ≃ B)
    (f : ∀ a, T a ≃ C) : (Σ a, T a) ≃ B × C := by
  let split : (Σ a, T a) ≃ A × C :=
    { toFun := fun x => (x.1, f x.1 x.2)
      invFun := fun x => ⟨x.1, (f x.1).symm x.2⟩
      left_inv := by rintro ⟨a, t⟩; simp
      right_inv := by rintro ⟨a, c⟩; simp }
  exact split.trans (e.prodCongr (Equiv.refl C))

/-- The geometric coefficient here is the cardinality of an actual
Grassmannian, rather than a postulated counting formula. -/
def grassNumber (F : Type) [Field F] (d i : ℕ) : ℕ :=
  Nat.card (Grass F (Fin d → F) i)

def productWays (F : Type) [Field F] : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | r :: rs, d, t =>
    ∑ i : Fin (r + 1), grassNumber F d i.val * t.choose (r - i.val) *
      productWays F rs i.val (r - i.val)

private def subChart (B : Submodule F (K × K)) (i : ℕ) :
    {U : Submodule F (K × K) // U ≤ B ∧ Module.finrank F U = i} ≃
      Grass F (Fin (Module.finrank F B) → F) i := by
  let e := (Module.finBasis F B).equivFun
  let f := B.subtype.comp e.symm.toLinearMap
  have hf : Function.Injective f := fun _ _ h => e.symm.injective (Subtype.ext h)
  have dim (T : Submodule F (Fin (Module.finrank F B) → F)) :
      Module.finrank F (T.map f) = Module.finrank F T := by
    let m : T →ₗ[F] T.map f :=
      { toFun := fun x => ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (f.map_add x.1 y.1)
        map_smul' := fun c x => Subtype.ext (f.map_smul c x.1) }
    have hm : Function.Bijective m := by
      constructor
      · exact fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
      · intro z
        obtain ⟨v, hv, he⟩ := z.2
        exact ⟨⟨v, hv⟩, Subtype.ext he⟩
    exact (LinearEquiv.ofBijective m hm).finrank_eq.symm
  let g (T : Grass F (Fin (Module.finrank F B) → F) i) :
      {U : Submodule F (K × K) // U ≤ B ∧ Module.finrank F U = i} :=
    ⟨T.1.map f, by rintro _ ⟨v, _, rfl⟩; exact (e.symm v).2, (dim _).trans T.2⟩
  refine (Equiv.ofBijective g ⟨?_, ?_⟩).symm
  · intro S T he
    have H : S.1.map f = T.1.map f := congrArg Subtype.val he
    apply Subtype.ext
    apply le_antisymm
    · intro v hv
      have hm : f v ∈ T.1.map f := H ▸ (show f v ∈ S.1.map f from ⟨v, hv, rfl⟩)
      obtain ⟨w, hw, hwv⟩ := hm
      exact hf hwv ▸ hw
    · intro v hv
      have hm : f v ∈ S.1.map f := H.symm ▸ (show f v ∈ T.1.map f from ⟨v, hv, rfl⟩)
      obtain ⟨w, hw, hwv⟩ := hm
      exact hf hwv ▸ hw
  · rintro ⟨U, hU, hi⟩
    have he : (U.comap f).map f = U := by
      apply le_antisymm
      · rintro _ ⟨v, hv, rfl⟩
        exact hv
      · intro y hy
        let z : B := ⟨y, hU hy⟩
        have hz : f (e z) = y := congrArg Subtype.val (e.symm_apply_apply z)
        exact ⟨e z, (show f (e z) ∈ U from hz.symm ▸ hy), hz⟩
    have hd : Module.finrank F (U.comap f) = i := calc
      _ = Module.finrank F ((U.comap f).map f) := (dim _).symm
      _ = Module.finrank F U := by rw [he]
      _ = i := hi
    exact ⟨⟨U.comap f, hd⟩, Subtype.ext he⟩

private def dimTag {r : ℕ} {b : Ambient F K} (y : Choice b r) : Fin (r + 1) :=
  ⟨Module.finrank F y.1.1.1, by
    have h : Module.finrank F y.1.1.1 + y.1.1.2.ncard = r := y.2.2
    omega⟩

private def splitHead (b : Ambient F K) (r : ℕ) (hr : r < 4) (i : Fin (r + 1)) :
    {y : Choice b r // dimTag y = i} ≃
      {U : Submodule F (K × K) // U ≤ b.1 ∧ Module.finrank F U = i.val} ×
        ↥((asFin b.2).powersetCard (r - i.val)) := by
  classical
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · intro z
    let y := z.1
    have hd : Module.finrank F y.1.1.1 = i.val := congrArg Fin.val z.2
    have hw : Module.finrank F y.1.1.1 + y.1.1.2.ncard = r := y.2.2
    refine (⟨y.1.1.1, y.2.1.1, hd⟩, ⟨asFin y.1.1.2, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩)
    · intro a ha
      exact mem_asFin.mpr (y.2.1.2 (mem_asFin.mp ha))
    · rw [card_asFin]
      omega
  · rintro ⟨U, s⟩
    have hs := Finset.mem_powersetCard.mp s.2
    let x : Ambient F K := (U.1, (s.1 : Set K))
    have hx : weight x = r := by
      change Module.finrank F U.1 + (s.1 : Set K).ncard = r
      rw [U.2.2, Set.ncard_coe_finset, hs.2]
      have := i.isLt
      omega
    have hxb : x ≤ b :=
      ⟨U.2.1, fun _ ha => mem_asFin.mp (hs.1 ha)⟩
    exact ⟨⟨⟨x, ordinary_fixed (Or.inl (hx.trans_lt hr))⟩, hxb, hx⟩, Fin.ext U.2.2⟩
  · intro z
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (coe_asFin _))))
  · rintro ⟨U, s⟩
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (asFin_coe _))

private def regroup {A I : Type} (tag : A → I) (T : A → Type) :
    (Σ a, T a) ≃ (Σ i, Σ z : {a : A // tag a = i}, T z.1) where
  toFun x := ⟨tag x.1, ⟨x.1, rfl⟩, x.2⟩
  invFun x := ⟨x.2.1.1, x.2.2⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨i, ⟨a, ha⟩, t⟩; subst i; rfl

private def lowCode (rs : List ℕ) (b : Ambient F K) (small : ∀ i ∈ rs, i < 4) :
    FlagsBelow rs b ≃ Fin (productWays F rs (Module.finrank F b.1) b.2.ncard) := by
  classical
  induction rs generalizing b with
  | nil =>
    exact (Fintype.equivFin Unit).trans (finCongr (by simp [productWays]))
  | cons r rs ih =>
    have hr := small r (List.mem_cons_self ..)
    have hs : ∀ i ∈ rs, i < 4 := fun i hi => small i (List.mem_cons_of_mem _ hi)
    let G (i : Fin (r + 1)) := Grass F (Fin (Module.finrank F b.1) → F) i.val
    let J (i : Fin (r + 1)) := ↥((asFin b.2).powersetCard (r - i.val))
    let W (i : Fin (r + 1)) := productWays F rs i.val (r - i.val)
    let chart (i : Fin (r + 1)) : {y : Choice b r // dimTag y = i} ≃ G i × J i :=
      (splitHead b r hr i).trans ((subChart b.1 i.val).prodCongr (Equiv.refl _))
    let T := Σ i : Fin (r + 1), (G i × J i) × Fin (W i)
    let enc : FlagsBelow (r :: rs) b ≃ T :=
      (regroup (fun y : Choice b r => dimTag y) (fun y => FlagsBelow rs y.1.1)).trans
        (Equiv.sigmaCongrRight (fun i => uniformSigma (chart i) (fun z => by
          have hd : Module.finrank F z.1.1.1.1 = i.val := congrArg Fin.val z.2
          have hw : Module.finrank F z.1.1.1.1 + z.1.1.1.2.ncard = r := z.1.2.2
          have hj : z.1.1.1.2.ncard = r - i.val := by omega
          exact (ih z.1.1.1 hs).trans (finCongr (by
            change productWays F rs (Module.finrank F z.1.1.1.1) z.1.1.1.2.ncard =
              productWays F rs i.val (r - i.val)
            rw [hd, hj])))))
    letI (i : Fin (r + 1)) : Fintype (G i) :=
      @Fintype.ofFinite _ (finiteGrass F (Fin (Module.finrank F b.1) → F) i.val)
    have hc : Fintype.card T = productWays F (r :: rs) (Module.finrank F b.1) b.2.ncard := by
      change Fintype.card (Σ i : Fin (r + 1), (G i × J i) × Fin (W i)) = _
      rw [Fintype.card_sigma, productWays]
      apply Finset.sum_congr rfl
      intro i _
      have hG : Fintype.card (G i) = grassNumber F (Module.finrank F b.1) i.val :=
        Nat.card_eq_fintype_card.symm
      have hJ : Fintype.card (J i) = b.2.ncard.choose (r - i.val) := calc
        _ = ((asFin b.2).powersetCard (r - i.val)).card := Fintype.card_coe _
        _ = _ := by rw [Finset.card_powersetCard, card_asFin]
      simp only [Fintype.card_prod, Fintype.card_fin, hG, hJ, W]
    exact enc.trans ((Fintype.equivFin T).trans (finCongr hc))

theorem lower_flag_recurrence (rs : List ℕ) (b : Ambient F K)
    (small : ∀ i ∈ rs, i < 4) :
    Nat.card (FlagsBelow rs b) = productWays F rs (Module.finrank F b.1) b.2.ncard := by
  rw [Nat.card_congr (lowCode rs b small)]
  simp

/-- Count a row of the hyperplane table, including an arbitrary selected
lower flag. The index type labels the possible largest flats. -/
theorem row_flag_count {A : Type} (b : A → Ambient F K) (d t : ℕ)
    (hd : ∀ a, Module.finrank F (b a).1 = d) (ht : ∀ a, (b a).2.ncard = t)
    (rs : List ℕ) (small : ∀ i ∈ rs, i < 4) :
    Nat.card (Σ a, FlagsBelow rs (b a)) = Nat.card A * productWays F rs d t := by
  let enc (a : A) : FlagsBelow rs (b a) ≃ Fin (productWays F rs d t) :=
    (lowCode rs (b a) small).trans (finCongr (by rw [hd a, ht a]))
  calc
    _ = Nat.card (A × Fin (productWays F rs d t)) :=
      Nat.card_congr (uniformSigma (Equiv.refl A) enc)
    _ = _ := by simp [Nat.card_prod]

theorem coalesced_flag_count (coord : K ≃ₗ[F] (Fin 4 → F)) (p e : ℕ) [ExpChar K p]
    (hq : Fintype.card F = p ^ e) (rs : List ℕ) (small : ∀ i ∈ rs, i < 4) :
    Nat.card (Σ c : Params K, FlagsBelow rs (blockAt F K c)) =
      (Fintype.card F) ^ 16 * productWays F rs 4 1 := by
  have ht (c : Params K) : (blockAt F K c).2.ncard = 1 := Set.ncard_singleton _
  rw [row_flag_count (blockAt F K) 4 1 (block_finrank coord p e hq) ht rs small,
    params_card coord]

theorem geometric_four_flag_count (coord : K ≃ₗ[F] (Fin 4 → F)) (p e : ℕ) [ExpChar K p]
    (hq : Fintype.card F = p ^ e) (rs : List ℕ) (small : ∀ i ∈ rs, i < 4) :
    Nat.card (Σ U : FixedAt (geoVal (F := F) (K := K)), FlagsBelow rs (geoVal U.1)) =
      (Nat.card (Grass F (K × K) 4) - (Fintype.card F) ^ 16) * productWays F rs 4 0 := by
  let b := fun U : FixedAt (geoVal (F := F) (K := K)) => geoVal U.1
  change Nat.card (Σ U, FlagsBelow rs (b U)) = _
  rw [row_flag_count b 4 0 (fun U => U.1.2) (fun _ => Set.ncard_empty) rs small,
    geometric_four_count coord p e hq]

theorem three_one_flag_count (coord : K ≃ₗ[F] (Fin 4 → F)) (p e : ℕ) [ExpChar K p]
    (hq : Fintype.card F = p ^ e) (rs : List ℕ) (small : ∀ i ∈ rs, i < 4) :
    Nat.card (Σ z : FixedAt (mixedVal (F := F) (K := K)), FlagsBelow rs (mixedVal z.1)) =
      (Nat.card (Grass F (K × K) 3) * (Fintype.card F) ^ 4 -
        (Fintype.card F) ^ 16 * Nat.card (Grass F K 3)) * productWays F rs 3 1 := by
  let b := fun z : FixedAt (mixedVal (F := F) (K := K)) => mixedVal z.1
  change Nat.card (Σ z, FlagsBelow rs (b z)) = _
  rw [row_flag_count b 3 1 (fun z => z.1.1.2) (fun z => Set.ncard_singleton z.1.2) rs small,
    three_one_count coord p e hq]

theorem unaffected_flag_count (coord : K ≃ₗ[F] (Fin 4 → F)) (d j : ℕ)
    (shape : d + j < 4 ∨ (d + j = 4 ∧ 2 ≤ j)) (rs : List ℕ)
    (small : ∀ i ∈ rs, i < 4) :
    Nat.card (Σ x : Cell F K d j, FlagsBelow rs x.1.1) =
      (Nat.card (Grass F (K × K) d) * ((Fintype.card F) ^ 4).choose j) *
        productWays F rs d j := by
  rw [row_flag_count (fun x : Cell F K d j => x.1.1) d j
    (fun x => x.2.1) (fun x => x.2.2) rs small, cell_count coord d j shape]

end CFHStage3

#print axioms CFHStage3.Intersections.hull_le
#print axioms CFHStage3.Intersections.fixed_of_mem
#print axioms CFHStage3.Intersections.boundedByGenerator
#print axioms CFHStage3.field_card_four
#print axioms CFHStage3.ordinary_lower_fixed
#print axioms CFHStage3.ordinaryLowerIso
#print axioms CFHStage3.surviving_coatom
#print axioms CFHStage3.block_finrank
#print axioms CFHStage3.block_coatom
#print axioms CFHStage3.block_unique_over_four
#print axioms CFHStage3.hull_of_large_in_block
#print axioms CFHStage3.flat_iff
#print axioms CFHStage3.fixed_four_iff
#print axioms CFHStage3.below_block_iff
#print axioms CFHStage3.block_count
#print axioms CFHStage3.geometric_four_count
#print axioms CFHStage3.three_one_count
#print axioms CFHStage3.cell_count
#print axioms CFHStage3.lowFlagEquiv
#print axioms CFHStage3.low_flag_count
#print axioms CFHStage3.lower_flag_recurrence
#print axioms CFHStage3.row_flag_count
#print axioms CFHStage3.coalesced_flag_count
#print axioms CFHStage3.geometric_four_flag_count
#print axioms CFHStage3.three_one_flag_count
#print axioms CFHStage3.unaffected_flag_count
```

The file classifies the coalesced flats and derives the lower-flag recurrence and all six hyperplane-row contributions in terms of Grassmannian cardinalities; identifying those cardinalities with the verifier’s numerical Gaussian recurrence remains open here.
