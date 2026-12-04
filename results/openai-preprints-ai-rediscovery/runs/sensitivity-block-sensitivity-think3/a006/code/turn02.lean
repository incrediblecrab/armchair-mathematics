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

namespace SingletonGuards

open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def up (g : Finset I → Bool) (X : Finset I) : Finset I :=
  (Finset.univ \ X).filter fun i => g (insert i X) ≠ g X

noncomputable def down (g : Finset I → Bool) (X : Finset I) : Finset I :=
  X.filter fun i => g (X.erase i) ≠ g X

noncomputable def edges (g : Finset I → Bool) (S : Finset I) :
    Finset (Finset I) :=
  ((Finset.univ \ S).powersetCard 2).filter fun B => g B = true

private theorem transpose_count {α β : Type} (A : Finset α) (B : Finset β)
    (p : α → β → Prop) :
    (∑ a ∈ A, (B.filter fun b => p a b).card) =
      ∑ b ∈ B, (A.filter fun a => p a b).card := by
  classical
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, (if p a b then 1 else 0 : ℕ) := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ b ∈ B, ∑ a ∈ A, (if p a b then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- When the accepting singletons exhaust the rejecting addition budget, every
incidence of an accepting pair outside them costs a singleton endpoint a guard. -/
theorem incidence (g : Finset I → Bool) (S : Finset I) (r : ℕ)
    (hS : ∀ i, i ∈ S ↔ g {i} = true)
    (hu : ∀ i ∉ S, (up g {i}).card ≤ S.card)
    (hr : ∀ a ∈ S, (up g {a}).card ≤ r) :
    2 * (edges g S).card ≤ S.card * r := by
  classical
  let V := Finset.univ \ S
  let E := edges g S
  let L (i : I) := S.filter fun a => g (insert a {i}) = false
  have spec (B : Finset I) : B ∈ E ↔ B ⊆ V ∧ B.card = 2 ∧ g B = true := by
    simp [E, edges, V, and_assoc]
  have deg (i : I) (hi : i ∈ V) :
      (E.filter fun B => i ∈ B).card ≤ (L i).card := by
    let U := up g {i}
    have hni := (Finset.mem_sdiff.mp hi).2
    have hg0 : g {i} = false := by
      cases h : g {i} with
      | false => rfl
      | true => exact (hni ((hS i).mpr h)).elim
    have enc : E.filter (fun B => i ∈ B) ⊆
        (U \ S).image (fun j => insert j {i}) := by
      intro B hB
      obtain ⟨hb, hib⟩ := Finset.mem_filter.mp hB
      obtain ⟨hsub, htwo, htrue⟩ := (spec B).mp hb
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (B.erase i).card = 1 by
        rw [Finset.card_erase_of_mem hib, htwo])
      have hj' : j ∈ B.erase i := by simp [hj]
      obtain ⟨hji, hjB⟩ := Finset.mem_erase.mp hj'
      have hpair : insert j {i} = B := by
        calc
          insert j {i} = insert i {j} := Finset.pair_comm _ _
          _ = B := by rw [← hj, Finset.insert_erase hib]
      refine Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hpair⟩
      · simp [U, up, hji, hpair, htrue, hg0]
      · exact (Finset.mem_sdiff.mp (hsub hjB)).2
    have enc_card := (Finset.card_le_card enc).trans Finset.card_image_le
    have cover : S ∪ (U \ S) ⊆ U ∪ L i := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · have hai : a ≠ i := fun e => hni (e ▸ ha)
        cases h : g (insert a {i}) with
        | false => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h⟩)
        | true =>
          exact Finset.mem_union_left _ (by simp [U, up, hai, h, hg0])
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp ha).1
    have hd : Disjoint S (U \ S) :=
      Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
    have hc := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint hd] at hc
    have hU : U.card ≤ S.card := hu i hni
    omega
  have col (a : I) (ha : a ∈ S) :
      (V.filter fun i => g (insert a {i}) = false).card ≤ r := by
    refine (Finset.card_le_card ?_).trans (hr a ha)
    intro i hi
    obtain ⟨hV, hdark⟩ := Finset.mem_filter.mp hi
    have hia : i ≠ a := fun e => (Finset.mem_sdiff.mp hV).2 (e ▸ ha)
    have hpair : g (insert i {a}) = false := by
      rwa [Finset.pair_comm i a]
    simp [up, hia, hpair, (hS a).mp ha]
  have degree_sum :
      (∑ B ∈ E, (V.filter fun i => i ∈ B).card) = E.card * 2 := by
    calc
      _ = ∑ _B ∈ E, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro B hb
        obtain ⟨hsub, htwo, _⟩ := (spec B).mp hb
        have h : V.filter (fun i => i ∈ B) = B := by
          ext i
          exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨hsub hi, hi⟩⟩
        rw [h, htwo]
      _ = _ := by simp
  calc
    2 * E.card = ∑ B ∈ E, (V.filter fun i => i ∈ B).card := by
      rw [degree_sum, Nat.mul_comm]
    _ = ∑ i ∈ V, (E.filter fun B => i ∈ B).card :=
      transpose_count E V fun B i => i ∈ B
    _ ≤ ∑ i ∈ V, (L i).card := Finset.sum_le_sum deg
    _ = ∑ a ∈ S, (V.filter fun i => g (insert a {i}) = false).card :=
      transpose_count V S fun i a => g (insert a {i}) = false
    _ ≤ ∑ _a ∈ S, r := Finset.sum_le_sum col
    _ = _ := by simp

private theorem representatives (F : Finset (Finset I))
    (hf : ∀ B ∈ F, B.Nonempty) :
    ∃ K : Finset I, K.card ≤ F.card ∧ ∀ B ∈ F, ∃ i ∈ B, i ∈ K := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert A F hA ih =>
    obtain ⟨K, hK, hh⟩ := ih (fun B hb => hf B (Finset.mem_insert_of_mem hb))
    obtain ⟨i, hi⟩ := hf A (Finset.mem_insert_self _ _)
    refine ⟨insert i K, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hA]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · intro B hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨i, hi, Finset.mem_insert_self _ _⟩
      · obtain ⟨j, hj, hj'⟩ := hh B hb
        exact ⟨j, hj, Finset.mem_insert_of_mem hj'⟩

private theorem four_or_cover (E : Finset (Finset I)) (he : E.card ≤ 4)
    (hn : ∀ B ∈ E, B.Nonempty) :
    (∃ K : Finset I, K.card ≤ 3 ∧ ∀ B ∈ E, ∃ i ∈ B, i ∈ K) ∨
    (E.card = 4 ∧ ∀ A ∈ E, ∀ B ∈ E, A ≠ B → Disjoint A B) := by
  classical
  by_cases h3 : E.card ≤ 3
  · obtain ⟨K, hk, hh⟩ := representatives E hn
    exact Or.inl ⟨K, hk.trans h3, hh⟩
  by_cases shared : ∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∃ i ∈ A, i ∈ B
  · obtain ⟨A, hA, B, hB, hab, i, hiA, hiB⟩ := shared
    let R := (E.erase A).erase B
    have hb' : B ∈ E.erase A := Finset.mem_erase.mpr ⟨hab.symm, hB⟩
    have hr : R.card ≤ 2 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem hA]
      omega
    obtain ⟨K, hk, hh⟩ := representatives R fun C hc =>
      hn C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
    refine Or.inl ⟨insert i K, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    intro C hc
    by_cases hca : C = A
    · exact ⟨i, hca ▸ hiA, Finset.mem_insert_self _ _⟩
    by_cases hcb : C = B
    · exact ⟨i, hcb ▸ hiB, Finset.mem_insert_self _ _⟩
    obtain ⟨j, hj, hj'⟩ := hh C
      (Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩)
    exact ⟨j, hj, Finset.mem_insert_of_mem hj'⟩
  · refine Or.inr ⟨by omega, fun A ha B hb hab => Finset.disjoint_left.mpr ?_⟩
    intro i hi hj
    exact shared ⟨A, ha, B, hb, hab, i, hi, hj⟩

/-- At `(3,3/2)` with three accepting singletons, either six coordinates
hit every short accepting block, or the entire residual accepting-pair
graph consists of four disjoint edges. -/
theorem three_singleton_dichotomy (g : Finset I → Bool) (hz : g ∅ = false)
    (S : Finset I) (hS : ∀ i, i ∈ S ↔ g {i} = true) (hs : S.card = 3)
    (hw : ∀ X, 2 * (up g X).card + 3 * (down g X).card ≤
      if g X then 9 else 6) :
    (∃ T : Finset I, T.card ≤ 6 ∧
      ∀ B : Finset I, B.card ≤ 2 → g B = true → ∃ i ∈ B, i ∈ T) ∨
    ((edges g S).card = 4 ∧ ∀ A ∈ edges g S, ∀ B ∈ edges g S,
      A ≠ B → Disjoint A B) := by
  classical
  have he := incidence g S 3 hS (by
    intro i hi
    have h : g {i} = false := by
      cases h' : g {i} with
      | false => rfl
      | true => exact (hi ((hS i).mpr h')).elim
    have hb := hw {i}
    rw [h, if_neg (by decide : ¬ false = true)] at hb
    omega) (by
    intro a ha
    have h := (hS a).mp ha
    have hd : a ∈ down g {a} := by simp [down, h, hz]
    have hp := Finset.card_pos.mpr ⟨a, hd⟩
    have hb := hw {a}
    simp only [h, if_true] at hb
    omega)
  rw [hs] at he
  have hspec (B : Finset I) : B ∈ edges g S ↔
      B ⊆ Finset.univ \ S ∧ B.card = 2 ∧ g B = true := by
    simp [edges, and_assoc]
  rcases four_or_cover (edges g S) (by omega) (fun B hb =>
    Finset.card_pos.mp (by rw [((hspec B).mp hb).2.1]; decide)) with h | h
  · obtain ⟨K, hk, hh⟩ := h
    refine Or.inl ⟨S ∪ K, (Finset.card_union_le _ _).trans (by omega), ?_⟩
    intro B hsize htrue
    by_cases hit : ∃ i ∈ B, i ∈ S
    · obtain ⟨i, hi, hi'⟩ := hit
      exact ⟨i, hi, Finset.mem_union_left _ hi'⟩
    have hv : B ⊆ Finset.univ \ S := fun i hi =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hit ⟨i, hi, h⟩⟩
    have htwo : B.card = 2 := by
      by_contra hn
      rcases (show B.card = 0 ∨ B.card = 1 by omega) with h0 | h1
      · have hb := Finset.card_eq_zero.mp h0
        rw [hb, hz] at htrue
        contradiction
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact hit ⟨i, by simp, (hS i).mpr htrue⟩
    obtain ⟨i, hi, hi'⟩ := hh B ((hspec B).mpr ⟨hv, htwo, htrue⟩)
    exact ⟨i, hi, Finset.mem_union_right _ hi'⟩
  · exact Or.inr h

end SingletonGuards



end Problem
