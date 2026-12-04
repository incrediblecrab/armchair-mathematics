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

namespace GuardPressure

set_option maxHeartbeats 2000000 in
theorem guard_cut_disjoint {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool)
    (budget : ∀ X, f X = false →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true).card +
        2 * (X.filter fun j => f (X.erase j) = true).card ≤ 3)
    (V B G : Finset I) (i : I) (hBV : B ⊆ V) (hGV : G ⊆ V)
    (hBG : Disjoint B G) (hi : i ∈ G)
    (cert : ∀ X ⊆ V, B ⊆ X → Disjoint X G → f X = true)
    (blocked : f (insert i B) = false) :
    ∃ K : Finset I, Disjoint (insert i B) K ∧ K ⊆ V ∧
      (K \ G).card ≤ 1 ∧ K.card ≤ G.card ∧
      ∀ X ⊆ V, insert i B ⊆ X → Disjoint X K → f X = false := by
  classical
  let Q := insert i B
  let D (X : Finset I) := X.filter fun j => f (X.erase j) = true
  let U (X : Finset I) := Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true
  have caps (X : Finset I) (hf : f X = false) (hd : i ∈ D X) :
      (D X).card ≤ 1 ∧ (U X).card ≤ 1 := by
    have hp := Finset.card_pos.mpr (show (D X).Nonempty from ⟨i, hd⟩)
    have h := budget X hf
    change (U X).card + 2 * (D X).card ≤ 3 at h
    omega
  have hiQ : i ∈ Q := Finset.mem_insert_self _ _
  have hQV : Q ⊆ V := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hb
    · exact hGV hi
    · exact hBV hb
  let clean (Y : Finset I) := ∀ j ∈ Y, j ∈ G → j = i
  have drop (Y : Finset I) (hv : Y ⊆ V) (hq : Q ⊆ Y) (hc : clean Y) : i ∈ D Y := by
    refine Finset.mem_filter.mpr ⟨hq hiQ, cert _ ((Finset.erase_subset _ _).trans hv) ?_ ?_⟩
    · intro k hk
      refine Finset.mem_erase.mpr ⟨?_, hq (Finset.mem_insert_of_mem hk)⟩
      intro e
      exact Finset.disjoint_left.mp hBG hk (by simpa only [e] using hi)
    · apply Finset.disjoint_left.mpr
      intro k hk hg
      exact (Finset.mem_erase.mp hk).1 (hc k (Finset.mem_erase.mp hk).2 hg)
  let S := V.powerset.filter fun Y => Q ⊆ Y ∧ clean Y ∧ f Y = false
  have hQS : Q ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQV, fun _ h => h, ?_, blocked⟩
    intro j hj hg
    rcases Finset.mem_insert.mp hj with h | hb
    · exact h
    · exact False.elim (Finset.disjoint_left.mp hBG hb hg)
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S Finset.card ⟨Q, hQS⟩
  obtain ⟨hMV', hQM, hclean, hfalse⟩ := Finset.mem_filter.mp hM
  have hMV := Finset.mem_powerset.mp hMV'
  have hUM := (caps M hfalse (drop M hMV hQM hclean)).2
  let K := V \ M
  have hK : K ⊆ G.erase i ∪ U M := by
    intro j hj
    obtain ⟨hv, hm⟩ := Finset.mem_sdiff.mp hj
    by_cases hg : j ∈ G
    · apply Finset.mem_union_left
      refine Finset.mem_erase.mpr ⟨?_, hg⟩
      rintro rfl
      exact hm (hQM hiQ)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ?_⟩
      cases he : f (insert j M) with
      | true => rfl
      | false =>
        have hs : insert j M ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
            hQM.trans (Finset.subset_insert _ _), ?_, he⟩
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact hv
            · exact hMV ha
          · intro a ha haG
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact False.elim (hg haG)
            · exact hclean a ha haG
        have hbad : M.card + 1 ≤ M.card := by simpa [hm] using hmax _ hs
        omega
  have hsmall : K \ G ⊆ U M := by
    intro j hj
    obtain ⟨hk, hg⟩ := Finset.mem_sdiff.mp hj
    exact (Finset.mem_union.mp (hK hk)).resolve_left
      (fun he => hg (Finset.mem_erase.mp he).2)
  refine ⟨K, Finset.disjoint_left.mpr ?_, fun _ hk => (Finset.mem_sdiff.mp hk).1,
    (Finset.card_le_card hsmall).trans hUM, ?_, ?_⟩
  · intro a ha hk
    exact (Finset.mem_sdiff.mp hk).2 (hQM ha)
  · have h₁ := Finset.card_le_card hK
    have h₂ := Finset.card_union_le (G.erase i) (U M)
    have h₃ := Finset.card_erase_of_mem hi
    have h₄ := Finset.card_pos.mpr (show G.Nonempty from ⟨i, hi⟩)
    omega
  · intro X hXV hQX hXK
    have hXM : X ⊆ M := by
      intro a ha
      by_contra hn
      exact Finset.disjoint_left.mp hXK ha (Finset.mem_sdiff.mpr ⟨hXV ha, hn⟩)
    let R := M.powerset.filter fun Y => X ⊆ Y ∧ f Y = false
    have hmR : M ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), hXM, hfalse⟩
    obtain ⟨Y, hY, hmin⟩ := Finset.exists_min_image R Finset.card ⟨M, hmR⟩
    obtain ⟨hYM', hXY, hfy⟩ := Finset.mem_filter.mp hY
    have hYM := Finset.mem_powerset.mp hYM'
    by_cases hyx : Y ⊆ X
    · rwa [Finset.Subset.antisymm hXY hyx]
    · have ex : ∃ j ∈ Y, j ∉ X := by
        by_contra! h
        exact hyx (fun a ha => h a ha)
      obtain ⟨j, hj, hjX⟩ := ex
      have hd := drop Y (hYM.trans hMV) (hQX.trans hXY)
        (fun a ha hg => hclean a (hYM ha) hg)
      have hd₁ := (caps Y hfy hd).1
      have hfdel : f (Y.erase j) = true := by
        cases he : f (Y.erase j) with
        | true => rfl
        | false =>
          have hr : Y.erase j ∈ R := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              ((Finset.erase_subset _ _).trans hYM), ?_, he⟩
            intro a ha
            exact Finset.mem_erase.mpr ⟨fun e => hjX (e ▸ ha), hXY ha⟩
          have hle := hmin _ hr
          have hlt := Finset.card_lt_card (Finset.erase_ssubset hj)
          omega
      have hjD : j ∈ D Y := Finset.mem_filter.mpr ⟨hj, hfdel⟩
      have eji : j = i := Finset.card_le_one.mp hd₁ j hjD i hd
      exact False.elim (hjX (by simpa only [eji] using hQX hiQ))

private theorem certificate_conflict {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (V Q K B G : Finset I)
    (hQV : Q ⊆ V) (hBV : B ⊆ V) (hQK : Disjoint Q K) (hBG : Disjoint B G)
    (rej : ∀ X ⊆ V, Q ⊆ X → Disjoint X K → f X = false)
    (acc : ∀ X ⊆ V, B ⊆ X → Disjoint X G → f X = true) :
    (∃ k ∈ K, k ∈ B) ∨ (∃ k ∈ Q, k ∈ G) := by
  classical
  by_contra! h
  have hv : Q ∪ B ⊆ V := Finset.union_subset hQV hBV
  have hr := rej (Q ∪ B) hv Finset.subset_union_left (by
    apply Finset.disjoint_left.mpr
    intro k hk hK
    rcases Finset.mem_union.mp hk with hq | hb
    · exact Finset.disjoint_left.mp hQK hq hK
    · exact h.1 k hK hb)
  have ha := acc (Q ∪ B) hv Finset.subset_union_right (by
    apply Finset.disjoint_left.mpr
    intro k hk hG
    rcases Finset.mem_union.mp hk with hq | hb
    · exact h.2 k hq hG
    · exact Finset.disjoint_left.mp hBG hb hG)
  rw [ha] at hr
  cases hr

set_option maxHeartbeats 2000000 in
private theorem charge {I J : Type} [DecidableEq I]
    (K Q : Finset I) (A : Finset J) (pos neg : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ A, 0 ≤ w j)
    (load : ∀ k : I, (∑ j ∈ A, if k ∈ pos j then w j else 0) ≤ 1)
    (hit : ∀ j ∈ A, (∃ k ∈ K, k ∈ pos j) ∨ (∃ k ∈ Q, k ∈ neg j)) :
    (∑ j ∈ A, w j) ≤ (K.card : ℝ) +
      ∑ k ∈ Q, ∑ j ∈ A, if k ∈ neg j then w j else 0 := by
  classical
  let col (S : J → Finset I) (j : J) (k : I) : ℝ := if k ∈ S j then w j else 0
  have nn (S : J → Finset I) (j : J) (hj : j ∈ A) (k : I) : 0 ≤ col S j k := by
    dsimp only [col]
    split <;> first | exact hw j hj | exact le_rfl
  have one (T : Finset I) (S : J → Finset I) (j : J) (hj : j ∈ A)
      (h : ∃ k ∈ T, k ∈ S j) : w j ≤ ∑ k ∈ T, col S j k := by
    obtain ⟨k, hk, hs⟩ := h
    have he : col S j k = w j := by simp only [col, if_pos hs]
    rw [← he]
    exact Finset.single_le_sum (fun a (_ : a ∈ T) => nn S j hj a) hk
  have per (j : J) (hj : j ∈ A) :
      w j ≤ (∑ k ∈ K, col pos j k) + ∑ k ∈ Q, col neg j k := by
    rcases hit j hj with h | h
    · exact le_add_of_le_of_nonneg (one K pos j hj h)
        (Finset.sum_nonneg fun k _ => nn neg j hj k)
    · exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ => nn pos j hj k)
        (one Q neg j hj h)
  have pos_cap : (∑ k ∈ K, ∑ j ∈ A, col pos j k) ≤ (K.card : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ K, (1 : ℝ) := Finset.sum_le_sum fun k _ => load k
      _ = _ := by simp
  calc
    (∑ j ∈ A, w j) ≤ ∑ j ∈ A, ((∑ k ∈ K, col pos j k) +
        ∑ k ∈ Q, col neg j k) := Finset.sum_le_sum per
    _ = (∑ j ∈ A, ∑ k ∈ K, col pos j k) +
        ∑ j ∈ A, ∑ k ∈ Q, col neg j k := Finset.sum_add_distrib
    _ = (∑ k ∈ K, ∑ j ∈ A, col pos j k) +
        ∑ k ∈ Q, ∑ j ∈ A, col neg j k :=
      congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
    _ ≤ _ := add_le_add pos_cap le_rfl

set_option maxHeartbeats 2000000 in
theorem guard_column_pressure {I J : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool)
    (budget : ∀ X, f X = false →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true).card +
        2 * (X.filter fun j => f (X.erase j) = true).card ≤ 3)
    (V B G : Finset I) (i : I) (hBV : B ⊆ V) (hGV : G ⊆ V)
    (hBG : Disjoint B G) (hi : i ∈ G)
    (cert : ∀ X ⊆ V, B ⊆ X → Disjoint X G → f X = true)
    (blocked : f (insert i B) = false)
    (A : Finset J) (pos neg : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ A, 0 ≤ w j)
    (load : ∀ k : I, (∑ j ∈ A, if k ∈ pos j then w j else 0) ≤ 1)
    (hpos : ∀ j ∈ A, pos j ⊆ V)
    (hdis : ∀ j ∈ A, Disjoint (pos j) (neg j))
    (pack : ∀ j ∈ A, ∀ X ⊆ V, pos j ⊆ X → Disjoint X (neg j) → f X = true) :
    (∑ j ∈ A, w j) ≤ (G.card : ℝ) +
      ∑ k ∈ insert i B, ∑ j ∈ A, if k ∈ neg j then w j else 0 := by
  classical
  obtain ⟨K, hd, _, _, hsize, cut⟩ :=
    guard_cut_disjoint f budget V B G i hBV hGV hBG hi cert blocked
  have hv : insert i B ⊆ V := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hb
    · exact hGV hi
    · exact hBV hb
  have charged := charge K (insert i B) A pos neg w hw load (fun j hj =>
    certificate_conflict f V (insert i B) K (pos j) (neg j)
      hv (hpos j hj) hd (hdis j hj) cut (pack j hj))
  have hs : (K.card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hsize
  exact charged.trans (add_le_add hs le_rfl)

end GuardPressure



end Problem
