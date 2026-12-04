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

namespace GuardFace

def adds {I : Type} [Fintype I] [DecidableEq I]
    (v : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => v (insert i S) ≠ v S

def dels {I : Type} [DecidableEq I]
    (v : Finset I → Bool) (S : Finset I) : Finset I :=
  S.filter fun i => v (S.erase i) ≠ v S

private theorem two_le {I : Type} [DecidableEq I] {S : Finset I} {i j : I}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) : 2 ≤ S.card := by
  have hsub : ({i, j} : Finset I) ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  simpa [hne] using Finset.card_le_card hsub

private theorem ins_union {I : Type} [DecidableEq I] (i : I) (S T : Finset I) :
    (insert i S) ∪ T = insert i (S ∪ T) := by
  ext j
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

/-- At the weighted search threshold `(L,q) = (3,2)`, isolate one blocking
coordinate as the Boolean argument and retain any unblocked coordinates as
`I`. On the blocked side, acceptance is either impossible or is exactly a
conjunction of one to three retained bits. No symmetry of the table is needed. -/
theorem single_guard_normal_form {I : Type} [Fintype I] [DecidableEq I]
    (f : Bool → Finset I → Bool)
    (budget : ∀ (b : Bool) (S : Finset I),
      (adds (f b) S).card + 2 * (dels (f b) S).card +
        (if f (!b) S ≠ f b S then (if b then 2 else 1) else 0) ≤
          (if f b S = true then 6 else 3))
    (hbase : f false ∅ = true)
    (hfree : ∀ i, f false {i} = true)
    (hguard : f true ∅ = false) :
    (∀ S, f false S = true) ∧
      ((∀ S, f true S = false) ∨
        ∃ R : Finset I, R.Nonempty ∧ R.card ≤ 3 ∧
          ∀ S, (f true S = true ↔ R ⊆ S)) := by
  classical
  have square (S : Finset I) (i j : I) (hi : i ∉ S) (hj : j ∉ S)
      (hne : i ≠ j) (pi : f false (insert i S) = true)
      (pj : f false (insert j S) = true) :
      f false (insert i (insert j S)) = true := by
    let V := insert i (insert j S)
    change f false V = true
    cases hv : f false V with
    | true => rfl
    | false =>
      have ei : V.erase i = insert j S := by
        apply Finset.erase_insert
        simp [hne, hi]
      have ej : V.erase j = insert i S := by
        change (insert i (insert j S)).erase j = insert i S
        rw [Finset.insert_comm i j S]
        apply Finset.erase_insert
        simp [Ne.symm hne, hj]
      have mi : i ∈ dels (f false) V :=
        Finset.mem_filter.mpr ⟨by simp [V], by simp [ei, pj, hv]⟩
      have mj : j ∈ dels (f false) V :=
        Finset.mem_filter.mpr ⟨by simp [V], by simp [ej, pi, hv]⟩
      have htwo := two_le mi mj hne
      have cap := budget false V
      simp [hv] at cap
      omega
  have low (S : Finset I) :
      f false S = true ∧ ∀ i, f false (insert i S) = true := by
    induction S using Finset.induction_on with
    | empty => exact ⟨hbase, by simpa using hfree⟩
    | @insert i S hi ih =>
      refine ⟨ih.2 i, ?_⟩
      intro j
      by_cases hj : j ∈ insert i S
      · simpa only [Finset.insert_eq_of_mem hj] using ih.2 i
      · have hn : j ≠ i ∧ j ∉ S := by
          simpa only [Finset.mem_insert, not_or] using hj
        exact square S j i hn.2 hi hn.1 (ih.2 j) (ih.2 i)
  refine ⟨fun S => (low S).1, ?_⟩
  have lock (S : Finset I) (hs : f true S = false) :
      (dels (f true) S).card = 0 ∧ (adds (f true) S).card ≤ 1 := by
    have cap := budget true S
    simp [hs, (low S).1] at cap
    constructor <;> omega
  have step (S : Finset I) (i : I) (hs : f true S = true) :
      f true (insert i S) = true := by
    by_cases hi : i ∈ S
    · simpa only [Finset.insert_eq_of_mem hi] using hs
    cases he : f true (insert i S) with
    | true => rfl
    | false =>
      have hm : i ∈ dels (f true) (insert i S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
          by simp [Finset.erase_insert hi, hs, he]⟩
      have hp := Finset.card_pos.mpr
        (show (dels (f true) (insert i S)).Nonempty from ⟨i, hm⟩)
      have hz := (lock _ he).1
      omega
  have mono {S T : Finset I} (hst : S ⊆ T) (hs : f true S = true) :
      f true T = true := by
    have aux (B : Finset I) : f true (B ∪ S) = true := by
      induction B using Finset.induction_on with
      | empty => simpa using hs
      | @insert i B _ ih =>
        rw [ins_union]
        exact step _ _ ih
    have he : T ∪ S = T := by
      ext k
      simp only [Finset.mem_union]
      exact ⟨fun h => h.elim id (fun hk => hst hk), Or.inl⟩
    simpa only [he] using aux T
  by_cases has : ∃ T, f true T = true
  · right
    obtain ⟨T₀, ht₀⟩ := has
    let G := Finset.univ.filter fun T : Finset I => f true T = true
    have hG : G.Nonempty :=
      ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
    obtain ⟨R, hr, hmin⟩ :=
      Finset.exists_min_image G (fun T : Finset I => T.card) hG
    have hR : f true R = true := (Finset.mem_filter.mp hr).2
    have delR (i : I) (hi : i ∈ R) : f true (R.erase i) = false := by
      cases he : f true (R.erase i) with
      | false => rfl
      | true =>
        have hm : R.erase i ∈ G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        exact ((not_lt_of_ge (hmin _ hm)) (Finset.card_erase_lt_of_mem hi)).elim
    have hne : R ≠ ∅ := by
      intro he
      simp [he, hguard] at hR
    have hsub : R ⊆ dels (f true) R := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨hi, by simp [delR i hi, hR]⟩
    have hsize : R.card ≤ 3 := by
      have hc := Finset.card_le_card hsub
      have cap := budget true R
      simp [hR, (low R).1] at cap
      omega
    refine ⟨R, Finset.nonempty_iff_ne_empty.mpr hne, hsize, ?_⟩
    have misses (i : I) (hi : i ∈ R) (T : Finset I) :
        i ∉ T → f true (T ∪ R.erase i) = false := by
      induction T using Finset.induction_on with
      | empty =>
        intro _
        simpa using delR i hi
      | @insert j T _ ih =>
        intro hit
        have hni : i ≠ j ∧ i ∉ T := by
          simpa only [Finset.mem_insert, not_or] using hit
        let V := T ∪ R.erase i
        have hz : f true V = false := ih hni.2
        have hc : R ⊆ insert i V := by
          intro k hk
          by_cases e : k = i
          · exact Finset.mem_insert.mpr (Or.inl e)
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨e, hk⟩)))
        have hp := mono hc hR
        have mi : i ∈ adds (f true) V :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp, hz]⟩
        rw [ins_union]
        change f true (insert j V) = false
        cases he : f true (insert j V) with
        | false => rfl
        | true =>
          have mj : j ∈ adds (f true) V :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he, hz]⟩
          have htwo := two_le mi mj hni.1
          have hone := (lock V hz).2
          omega
    intro S
    constructor
    · intro hs i hi
      by_contra hn
      have hz := misses i hi S hn
      have hu : S ⊆ S ∪ R.erase i :=
        fun _ hk => Finset.mem_union.mpr (Or.inl hk)
      have hp := mono hu hs
      simp [hz] at hp
    · intro h
      exact mono h hR
  · left
    intro S
    cases he : f true S with
    | false => rfl
    | true => exact (has ⟨S, he⟩).elim

end GuardFace



end Problem
