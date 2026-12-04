import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2

-- library carried over from sensitivity-block-sensitivity-v3-r1

-- from e01/library/l00
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

-- from e02/library/l00
namespace Problem

noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))

end Problem

-- from e04/library/l00
namespace Problem

theorem seven_cycle_budget_contra (p q u v : ℝ)
    (hs : 18 * p ≤ 2) (hp : 18 * (1 - q) ≤ 2)
    (hss : 4 * (q - p) + 15 * (u - p) ≤ 4 * (1 - p))
    (hps : 2 * (q - p) + 15 * (q - v) ≤ 4 * q)
    (hsss : 6 * (v - u) ≤ 4 * (1 - u)) : False := by
  linarith only [hs, hp, hss, hps, hsss]

end Problem

-- from e05/library/l00
namespace DoubleSlice

def d₀ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x55) <<< 1) ||| ((f >>> 1) &&& 0x55))

def d₁ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x33) <<< 2) ||| ((f >>> 2) &&& 0x33))

def d₂ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x0f) <<< 4) ||| ((f >>> 4) &&& 0x0f))

def fits (f h : BitVec 8) : Prop :=
  let a := d₀ f
  let b := d₁ f
  let c := d₂ f
  let two := (a &&& b) ||| (a &&& c) ||| (b &&& c)
  let e := f ^^^ h
  ((~~~f) &&& (two ||| (e &&& (a ||| b ||| c)))) = 0 ∧
    (f &&& ((a &&& b &&& c) ||| (e &&& two))) = 0

def literal (f : BitVec 8) : Prop :=
  f = 0xaa ∨ f = 0x55 ∨ f = 0xcc ∨ f = 0x33 ∨ f = 0xf0 ∨ f = 0x0f

theorem frozen_or_empty_boundary (f h : BitVec 8)
    (hf : fits f h) (hh : fits h f) :
    f = h ∨ (f = 0 ∧ (h = 0xff ∨ literal h)) ∨
      (h = 0 ∧ (f = 0xff ∨ literal f)) := by
  unfold fits d₀ d₁ d₂ at hf hh
  unfold literal
  bv_decide

theorem fixed_slice_misses_direction (f : BitVec 8) (hf : fits f f) :
    d₀ f = 0 ∨ d₁ f = 0 ∨ d₂ f = 0 := by
  unfold fits d₀ d₁ d₂ at hf
  unfold d₀ d₁ d₂
  bv_decide

theorem three_regions_contra (a b c e A B C : ℝ)
    (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) (hc : 1/4 ≤ c)
    (he : 0 ≤ e) (hvol : a+b+c+e ≤ 1)
    (hA : 2*a*(1-a) ≤ A) (hB : 2*b*(1-b) ≤ B) (hC : 2*c*(1-c) ≤ C)
    (hbd : A+B+C ≤ 4*e) : False := by
  have lower (x : ℝ) (hl : 1/4 ≤ x) (hu : x ≤ 1/2) :
      3/8 ≤ 2*x*(1-x) := by
    have p := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3/4-x by linarith)
    nlinarith only [p]
  have la := lower a ha (by linarith)
  have lb := lower b hb (by linarith)
  have lc := lower c hc (by linarith)
  linarith only [ha,hb,hc,hvol,hA,hB,hC,hbd,la,lb,lc]

end DoubleSlice

namespace CubicGrid

open scoped Classical BigOperators

variable {I : Type} [Fintype I]

noncomputable def delta (g : (I → Bool) → Bool) (B : Finset I) (x : I → Bool) : Bool :=
  decide (g (flip x B) ≠ g x)

/-- Binary degree via iterated additive differences. -/
def DegreeLE : ℕ → ((I → Bool) → Bool) → Prop
  | 0, g => ∀ x y, g x = g y
  | d + 1, g => ∀ B : Finset I, DegreeLE d (delta g B)

noncomputable def star (g : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

noncomputable def active (g : (I → Bool) → Bool) : Finset I :=
  Finset.univ.filter fun i => ∃ x, i ∈ star g x

private noncomputable def supp (g : (I → Bool) → Bool) : Finset (I → Bool) :=
  Finset.univ.filter fun x => g x = true

private theorem undo (x : I → Bool) (B : Finset I) : flip (flip x B) B = x := by
  classical
  funext i
  by_cases h : i ∈ B <;> simp [flip, h]

private theorem diff_size (g : (I → Bool) → Bool) (B : Finset I) :
    (supp (delta g B)).card ≤ 2 * (supp g).card := by
  classical
  let T := fun x : I → Bool => flip x B
  have sub : supp (delta g B) ⊆ supp g ∪ (supp g).image T := by
    intro x hx
    have ne : g (flip x B) ≠ g x := by simpa [supp, delta] using hx
    by_cases h : g x = true
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · have ht : g (flip x B) = true := by
        cases e : g x <;> cases e' : g (flip x B) <;> simp_all
      exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨flip x B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, undo x B⟩))
  have h₁ := Finset.card_le_card sub
  have h₂ := Finset.card_union_le (supp g) ((supp g).image T)
  have h₃ : ((supp g).image T).card ≤ (supp g).card := Finset.card_image_le
  omega

private theorem density (d : ℕ) : ∀ g : (I → Bool) → Bool, DegreeLE d g →
    ∀ x, g x = true → Fintype.card (I → Bool) ≤ 2 ^ d * (supp g).card := by
  classical
  induction d with
  | zero =>
    intro g hd x hx
    have allTrue (z : I → Bool) : g z = true := (hd z x).trans hx
    simp [supp, allTrue]
  | succ d ih =>
    intro g hd x hx
    by_cases hall : ∀ z, g z = true
    · have pos : 0 < (2 : ℕ) ^ (d+1) := by positivity
      simpa [supp, hall] using (Nat.mul_le_mul_right (Fintype.card (I → Bool))
        (show 1 ≤ (2 : ℕ) ^ (d+1) from pos))
    · obtain ⟨y, hy⟩ := not_forall.mp hall
      let B := Finset.univ.filter fun i => x i ≠ y i
      have xy : flip x B = y := by
        funext i
        cases h : x i <;> cases t : y i <;> simp [flip, B, h, t]
      have ht : delta g B x = true := by simp [delta, xy, hx, hy]
      calc
        Fintype.card (I → Bool) ≤ 2 ^ d * (supp (delta g B)).card :=
          ih _ (hd B) x ht
        _ ≤ 2 ^ d * (2 * (supp g).card) := Nat.mul_le_mul_left _ (diff_size g B)
        _ = _ := by rw [pow_succ]; ring

theorem cubic_active_price (g : (I → Bool) → Bool) (hd : DegreeLE 3 g)
    (w : I → ℕ) (s : ℕ) (budget : ∀ y, (∑ i ∈ star g y, w i) ≤ s) :
    (∑ i ∈ active g, w i) ≤ 4*s := by
  classical
  let V := Fintype.card (I → Bool)
  have infBound (i : I) (hi : i ∈ active g) :
      V ≤ 4 * (supp (delta g {i})).card := by
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
    exact density 2 _ (hd {i}) x (by simpa [star, delta] using hx)
  have column (i : I) : w i * (supp (delta g {i})).card =
      ∑ y : I → Bool, if i ∈ star g y then w i else 0 := by
    rw [← Finset.sum_filter]
    simp [supp, delta, star, Nat.mul_comm]
  have row (y : I → Bool) :
      (∑ i ∈ active g, if i ∈ star g y then w i else 0) ≤ s := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ => Nat.zero_le _)).trans (budget y)
  have counted : (∑ i ∈ active g, w i * (supp (delta g {i})).card) ≤ V*s := by
    calc
      _ = ∑ i ∈ active g, ∑ y : I → Bool, if i ∈ star g y then w i else 0 :=
        Finset.sum_congr rfl fun i _ => column i
      _ = ∑ y : I → Bool, ∑ i ∈ active g, if i ∈ star g y then w i else 0 :=
        Finset.sum_comm
      _ ≤ ∑ _y : I → Bool, s := Finset.sum_le_sum fun y _ => row y
      _ = _ := by simp [V]
  have bound : (∑ i ∈ active g, w i) * V ≤ (4*s)*V := by
    calc
      _ = ∑ i ∈ active g, w i * V := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ active g, w i * (4 * (supp (delta g {i})).card) :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (infBound i hi)
      _ = 4 * (∑ i ∈ active g, w i * (supp (delta g {i})).card) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ 4 * (V*s) := Nat.mul_le_mul_left _ counted
      _ = _ := by ring
  by_contra! h
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right h
    (show 0 < V from Fintype.card_pos))

private theorem shrink (g : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) (hB : g (flip x B) ≠ g x) :
    ∃ A ⊆ B, A.Nonempty ∧ g (flip x A) ≠ g x ∧ A ⊆ star g (flip x A) := by
  classical
  let Q : ℕ → Prop := fun k =>
    ∃ A : Finset I, A ⊆ B ∧ g (flip x A) ≠ g x ∧ A.card = k
  have ex : ∃ k, Q k := ⟨B.card, B, fun _ h => h, hB, rfl⟩
  obtain ⟨A, hAB, hA, hk⟩ := Nat.find_spec ex
  have emp : flip x (∅ : Finset I) = x := by funext i; simp [flip]
  refine ⟨A, hAB, Finset.nonempty_iff_ne_empty.mpr (fun e => hA (by rw [e, emp])), hA, ?_⟩
  intro i hi
  have he : g (flip x (A.erase i)) = g x := by
    by_contra bad
    have small := Nat.find_min' ex (show Q (A.erase i).card from
      ⟨A.erase i, fun k h => hAB (Finset.mem_of_mem_erase h), bad, rfl⟩)
    have lt := Finset.card_lt_card (Finset.erase_ssubset hi)
    omega
  have er : flip (flip x A) {i} = flip x (A.erase i) := by
    funext k
    by_cases e : k = i
    · subst k
      simp [flip, hi]
    · simp [flip, e]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [er, he]; exact Ne.symm hA⟩

private theorem two_le (w : I → ℕ) {a : Finset I} {i j : I}
    (hne : i ≠ j) (hi : i ∈ a) (hj : j ∈ a) :
    w i + w j ≤ ∑ k ∈ a, w k := by
  classical
  have sub : ({i, j} : Finset I) ⊆ a := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  simpa [hne] using (Finset.sum_le_sum_of_subset_of_nonneg (f := w) sub
    (fun _ _ _ => Nat.zero_le _))

private theorem ticket_cost (a s : ℕ) :
    4 * ((if 4*a ≤ s then s else s-a) * a^2) ≤ s^2*a := by
  split_ifs with h
  · calc
      _ = (4*a)*(s*a) := by ring
      _ ≤ s*(s*a) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  · by_cases ha : a ≤ s
    · have amgm (u v : ℕ) : 4*u*v ≤ (u+v)^2 := by
        zify
        nlinarith only [sq_nonneg ((u : ℤ) - (v : ℤ))]
      have hs := amgm a (s-a)
      rw [show a+(s-a) = s by omega] at hs
      calc
        _ = (4*a*(s-a))*a := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hs
    · simp [Nat.sub_eq_zero_of_le (by omega : s ≤ a)]

/-- A cubic coordinate-price grid seed with strict excess must already
have a sensitive singleton at its base costing more than a quarter of its
entire star budget. In particular cubic seeds without singletons cannot work. -/
theorem cubic_grid_square_of_light_singletons {J : Type} [Fintype J]
    (g : (I → Bool) → Bool) (hd : DegreeLE 3 g) (x : I → Bool)
    (B : J → Finset I) (w : I → ℕ) (s : ℕ) (hs : 0 < s)
    (budget : ∀ y, (∑ i ∈ star g y, w i) ≤ s)
    (load : ∀ i, (Finset.univ.filter fun j : J => i ∈ B j).card ≤ w i^2)
    (sensitive : ∀ j, g (flip x (B j)) ≠ g x)
    (light : ∀ i ∈ star g x, 4*w i ≤ s) :
    Fintype.card J ≤ s^2 := by
  classical
  let pay := fun i : I => if 4*w i ≤ s then s else s-w i
  have low (i : I) : s-w i ≤ pay i := by dsimp [pay]; split <;> omega
  have covered (j : J) : s ≤ ∑ i ∈ active g, if i ∈ B j then pay i else 0 := by
    obtain ⟨A, sub, ne, flipA, ends⟩ := shrink g x (B j) (sensitive j)
    obtain ⟨i, hi⟩ := ne
    have act (k : I) (hk : k ∈ A) : k ∈ active g :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, flip x A, ends hk⟩
    by_cases other : ∃ k ∈ A, k ≠ i
    · obtain ⟨k, hk, hki⟩ := other
      have joint := (two_le w hki (ends hk) (ends hi)).trans (budget _)
      have pi := low i
      have pk := low k
      have cover₂ : s ≤ pay k + pay i := by omega
      exact cover₂.trans (by
        simpa [sub hk, sub hi] using (two_le
          (fun t => if t ∈ B j then pay t else 0) hki (act k hk) (act i hi)))
    · have eq : A = {i} := by
        ext k
        simp only [Finset.mem_singleton]
        exact ⟨fun h => by_contra fun hn => other ⟨k, h, hn⟩, fun h => h ▸ hi⟩
      have root : i ∈ star g x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [eq] using flipA⟩
      have full : pay i = s := if_pos (light i root)
      have single := Finset.single_le_sum
        (fun k (_ : k ∈ active g) => Nat.zero_le (if k ∈ B j then pay k else 0)) (act i hi)
      simpa [sub hi, full] using single
  have mass : Fintype.card J * s ≤ ∑ i ∈ active g, pay i * w i^2 := by
    calc
      _ = ∑ _j : J, s := by simp
      _ ≤ ∑ j : J, ∑ i ∈ active g, if i ∈ B j then pay i else 0 :=
        Finset.sum_le_sum fun j _ => covered j
      _ = ∑ i ∈ active g, ∑ j : J, if i ∈ B j then pay i else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [← Finset.sum_filter]
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left (pay i) (load i)
  have total : 4*(Fintype.card J*s) ≤ s^2*(4*s) := by
    calc
      _ ≤ 4*(∑ i ∈ active g, pay i * w i^2) := Nat.mul_le_mul_left _ mass
      _ = ∑ i ∈ active g, 4*(pay i * w i^2) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ active g, s^2*w i := Finset.sum_le_sum fun i _ => ticket_cost (w i) s
      _ = s^2*(∑ i ∈ active g, w i) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (cubic_active_price g hd w s budget)
  by_contra! bad
  have bound : Fintype.card J * (4*s) ≤ s^2*(4*s) := by
    calc
      _ = 4*(Fintype.card J*s) := by ring
      _ ≤ _ := total
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right bad (by positivity))

end CubicGrid



end Problem
