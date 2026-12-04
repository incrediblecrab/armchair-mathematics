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

set_option maxHeartbeats 1500000 in
/-- Two forbidden extensions through `u` force a double exchange below `A`. -/
theorem forbidden_fan_double_exchange {I : Type} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ X : Finset I,
      2 * ((Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)).card +
      3 * (X.filter (fun k => g (X.erase k) ≠ g X)).card ≤
        (if g X then 9 else 6))
    (A N : Finset I) (u i j : I)
    (hu : u ∉ A) (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (hi0 : g (A.erase i) = false) (hj0 : g (A.erase j) = false)
    (hAu : g (insert u A) = true) (hsize : 2 ≤ N.card)
    (hN : ∀ v ∈ N, v ∉ insert u A ∧ g (insert v A) = true ∧
      g (insert v (insert u A)) = false) :
    g (insert u ((A.erase i).erase j)) = true := by
  classical
  let up (Y : Finset I) := (Finset.univ \ Y).filter (fun k => g (insert k Y) ≠ g Y)
  let down (Y : Finset I) := Y.filter (fun k => g (Y.erase k) ≠ g Y)
  have cap (Y : Finset I) :
      2 * (up Y).card + 3 * (down Y).card ≤ (if g Y then 9 else 6) := budget Y
  have trim (T : Finset I) {r k : I} (h : r ≠ k) :
      (insert r T).erase k = insert r (T.erase k) := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert]
    grind
  have one (Y : Finset I) (hY : g Y = true)
      (guards : ∀ v ∈ N, v ∉ Y ∧ g (insert v Y) = false) :
      (down Y).card ≤ 1 := by
    have sub : N ⊆ up Y := by
      intro v hv
      obtain ⟨hout, hz⟩ := guards v hv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout⟩, by simp [hz, hY]⟩
    have hc := Finset.card_le_card sub
    have hb := cap Y
    simp [hY] at hb
    omega
  have other (Y : Finset I) (k l : I) (hk : k ∈ Y) (hl : l ∈ Y)
      (hne : k ≠ l) (hY : g Y = true) (hd : (down Y).card ≤ 1)
      (hk0 : g (Y.erase k) = false) : g (Y.erase l) = true := by
    cases he : g (Y.erase l) with
    | true => rfl
    | false =>
      exfalso
      have sub : ({k, l} : Finset I) ⊆ down Y := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with ht | ht <;> subst t
        · exact Finset.mem_filter.mpr ⟨hk, by simp [hk0, hY]⟩
        · exact Finset.mem_filter.mpr ⟨hl, by simp [he, hY]⟩
      have hc := Finset.card_le_card sub
      have htwo : ({k, l} : Finset I).card = 2 := by simp [hne]
      omega
  have uk (k : I) (hk : k ∈ A) : u ≠ k := by
    rintro rfl
    exact hu hk
  have persist (k : I) (hk : k ∈ A) (v : I) (hv : v ∈ N) :
      g (insert v (insert u (A.erase k))) = false := by
    obtain ⟨hout, hvA, hX⟩ := hN v hv
    have hvu : v ≠ u := by
      rintro rfl
      exact hout (Finset.mem_insert_self _ _)
    have hvk : v ≠ k := by
      rintro rfl
      exact hout (Finset.mem_insert_of_mem hk)
    let X := insert v (insert u A)
    have ev : X.erase v = insert u A := by simp [X, hout]
    have eu : X.erase u = insert v A := by
      change (insert v (insert u A)).erase u = _
      rw [trim _ hvu]
      simp [hu]
    have ek : X.erase k = insert v (insert u (A.erase k)) := by
      change (insert v (insert u A)).erase k = _
      rw [trim _ hvk, trim _ (uk k hk)]
    change g X = false at hX
    cases he : g (insert v (insert u (A.erase k))) with
    | false => rfl
    | true =>
      exfalso
      have sub : ({v, u, k} : Finset I) ⊆ down X := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with ht | ht | ht <;> subst t
        · exact Finset.mem_filter.mpr ⟨by simp [X], by simp [ev, hAu, hX]⟩
        · exact Finset.mem_filter.mpr ⟨by simp [X], by simp [eu, hvA, hX]⟩
        · exact Finset.mem_filter.mpr ⟨by simp [X, hk], by simp [ek, he, hX]⟩
      have hc := Finset.card_le_card sub
      have hthree : ({v, u, k} : Finset I).card = 3 := by simp [hvu, hvk, uk k hk]
      have hb := cap X
      simp [hX] at hb
      omega
  have second (k l : I) (hk : k ∈ A) (hl : l ∈ A) (hne : k ≠ l)
      (hk0 : g (A.erase k) = false) (hfirst : g (insert u (A.erase k)) = true) :
      g (insert u ((A.erase k).erase l)) = true := by
    let Y := insert u (A.erase k)
    have guards : ∀ v ∈ N, v ∉ Y ∧ g (insert v Y) = false := by
      intro v hv
      refine ⟨?_, persist k hk v hv⟩
      intro hm
      apply (hN v hv).1
      rcases Finset.mem_insert.mp hm with e | e
      · simp [e]
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mp e).2
    have hout : u ∉ A.erase k := fun h => hu (Finset.mem_erase.mp h).2
    have hz : g (Y.erase u) = false := by simpa [Y, hout] using hk0
    have hlY : l ∈ Y := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hl⟩)
    have H := other Y u l (Finset.mem_insert_self _ _) hlY (uk l hl) hfirst
      (one Y hfirst guards) hz
    simpa only [Y, trim (A.erase k) (uk l hl)] using H
  by_cases hfirst : g (insert u (A.erase i)) = true
  · exact second i j hi hj hij hi0 hfirst
  · have hz : g (insert u (A.erase i)) = false := by
      cases h : g (insert u (A.erase i)) <;> simp_all
    have hd := one (insert u A) hAu (fun v hv => ⟨(hN v hv).1, (hN v hv).2.2⟩)
    have H := other (insert u A) i j (Finset.mem_insert_of_mem hi)
      (Finset.mem_insert_of_mem hj) hij hAu hd (by rwa [trim A (uk i hi)])
    rw [trim A (uk j hj)] at H
    have comm : (A.erase j).erase i = (A.erase i).erase j := by
      ext t
      simp only [Finset.mem_erase]
      tauto
    simpa only [comm] using second j i hj hi hij.symm hj0 H

set_option maxHeartbeats 1500000 in
/-- If the bottom two layers of a face reject exactly one pair, the whole
face rejects precisely the supersets of that pair. The pair need not lie
in `T`: the same statement then propagates an entirely accepting face. -/
theorem forbidden_pair_determines_face {I : Type} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ X : Finset I,
      2 * ((Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)).card +
      3 * (X.filter (fun k => g (X.erase k) ≠ g X)).card ≤
        (if g X then 9 else 6))
    (A T : Finset I) (hAT : Disjoint A T) (u v : I) (huv : u ≠ v)
    (small : ∀ S ⊆ T, S.card ≤ 2 →
      (g (A ∪ S) = false ↔ u ∈ S ∧ v ∈ S)) :
    ∀ S ⊆ T, g (A ∪ S) = false ↔ u ∈ S ∧ v ∈ S := by
  classical
  let up (Y : Finset I) := (Finset.univ \ Y).filter (fun k => g (insert k Y) ≠ g Y)
  let down (Y : Finset I) := Y.filter (fun k => g (Y.erase k) ≠ g Y)
  have cap (Y : Finset I) (hz : g Y = false) :
      2 * (up Y).card + 3 * (down Y).card ≤ 6 := by
    have H : 2 * (up Y).card + 3 * (down Y).card ≤ (if g Y then 9 else 6) := budget Y
    simpa only [hz, Bool.false_eq_true, if_false] using H
  have erase_union (D : Finset I) (hD : D ⊆ T) (a : I) (ha : a ∈ D) :
      (A ∪ D).erase a = A ∪ D.erase a := by
    have hn : a ∉ A := fun h => Finset.disjoint_left.mp hAT h (hD ha)
    ext z
    simp only [Finset.mem_erase, Finset.mem_union]
    grind
  suffices H : ∀ m : ℕ, ∀ S ⊆ T, S.card = m →
      (g (A ∪ S) = false ↔ u ∈ S ∧ v ∈ S) from fun S hS => H _ S hS rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hS hm
    by_cases hs : S.card ≤ 2
    · exact small S hS hs
    have recur (D : Finset I) (hd : D ⊆ S) (hc : D.card < S.card) :=
      ih D.card (by omega) D (hd.trans hS) rfl
    have smaller (k : I) (hk : k ∈ S) : (S.erase k).card < S.card := by
      rw [Finset.card_erase_of_mem hk]
      omega
    constructor
    · intro hz
      by_contra hn
      have sub : S ⊆ down (A ∪ S) := by
        intro k hk
        have hd := Finset.erase_subset k S
        have H := recur (S.erase k) hd (smaller k hk)
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right A hk, ?_⟩
        rw [erase_union S hS k hk, hz]
        exact fun e => hn ⟨hd (H.mp e).1, hd (H.mp e).2⟩
      have hc := Finset.card_le_card sub
      have hb := cap _ hz
      omega
    · rintro ⟨hus, hvs⟩
      have ex : ∃ k ∈ S, k ≠ u ∧ k ≠ v := by
        by_contra he
        have sub : S ⊆ ({u, v} : Finset I) := by
          intro a ha
          by_contra hn
          exact he ⟨a, ha, (fun e => hn (by simp [e])), (fun e => hn (by simp [e]))⟩
        have hc := Finset.card_le_card sub
        have ht : ({u, v} : Finset I).card = 2 := by simp [huv]
        omega
      obtain ⟨k, hk, hku, hkv⟩ := ex
      let R := S.erase k
      have hRS : R ⊆ S := Finset.erase_subset _ _
      have hRT := hRS.trans hS
      have hlt : R.card < S.card := smaller k hk
      have hur : u ∈ R := Finset.mem_erase.mpr ⟨hku.symm, hus⟩
      have hvr : v ∈ R := Finset.mem_erase.mpr ⟨hkv.symm, hvs⟩
      have hz := (recur R hRS hlt).mpr ⟨hur, hvr⟩
      have del (a : I) (ha : a ∈ R) (he : a = u ∨ a = v) : a ∈ down (A ∪ R) := by
        have hd := Finset.erase_subset a R
        have H := recur (R.erase a) (hd.trans hRS) (lt_of_le_of_lt (Finset.card_le_card hd) hlt)
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right A ha, ?_⟩
        rw [erase_union R hRT a ha, hz]
        intro hf
        obtain ⟨hu', hv'⟩ := H.mp hf
        rcases he with rfl | rfl
        · exact (Finset.mem_erase.mp hu').1 rfl
        · exact (Finset.mem_erase.mp hv').1 rfl
      have sub : ({u, v} : Finset I) ⊆ down (A ∪ R) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact del _ hur (Or.inl rfl)
        · exact del _ hvr (Or.inr rfl)
      have hc := Finset.card_le_card sub
      have ht : ({u, v} : Finset I).card = 2 := by simp [huv]
      have hb := cap _ hz
      cases he : g (A ∪ S) with
      | false => rfl
      | true =>
        exfalso
        have hka : k ∉ A := fun h => Finset.disjoint_left.mp hAT h (hS hk)
        have nk : k ∉ A ∪ R := by simp [R, hka]
        have ins : insert k (A ∪ R) = A ∪ S := by
          ext z
          simp only [R, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
          grind
        have hm' : k ∈ up (A ∪ R) := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, nk⟩,
            by simp [ins, he, hz]⟩
        have hp : 0 < (up (A ∪ R)).card := Finset.card_pos.mpr ⟨k, hm'⟩
        omega



end Problem
