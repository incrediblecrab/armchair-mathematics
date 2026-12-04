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

/-- If all accepting sets have size at least `t`, two sensitive deletions at
a rejecting set are not enough to break monotonicity: it suffices that `t`
sensitive deletions at an accepting set forbid any sensitive addition.
In particular this applies at `(L,q) = (3,3/2)` on any zero-based
restriction with no accepting singleton or pair, taking `t = 3`. -/
theorem two_deletions_force_monotone {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U : Finset I) (t : ℕ)
    (hmin : ∀ A ⊆ U, g A = true → t ≤ A.card)
    (hreject : ∀ A ⊆ U, g A = false →
      (A.filter fun i => g (A.erase i) = true).card ≤ 2)
    (hsat : ∀ A ⊆ U, g A = true →
      t ≤ (A.filter fun i => g (A.erase i) = false).card →
      ∀ i ∈ U, g (insert i A) = true)
    (X Y : Finset I) (hXY : X ⊆ Y) (hYU : Y ⊆ U)
    (hX : g X = true) : g Y = true := by
  classical
  have erase_lt {V : Finset I} {i : I} (hi : i ∈ V) :
      (V.erase i).card < V.card := by
    rw [Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr (show V.Nonempty from ⟨i, hi⟩)
    omega
  have away {A B : Finset I} {i : I} (h : A ⊆ B) (hn : i ∉ A) :
      A ⊆ B.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj), h hj⟩
  have miss {A B : Finset I} (h : A ⊆ B) (hne : A ≠ B) :
      ∃ i ∈ B, i ∉ A := by
    by_contra! h'
    exact hne (Finset.ext fun i => ⟨fun hi => h hi, fun hi => h' i hi⟩)
  cases hy : g Y with
  | true => rfl
  | false =>
    exfalso
    let Bad (n : ℕ) := ∃ S : Finset I, S ⊆ U ∧ S.card = n ∧
      g S = false ∧ ∃ B ⊆ S, g B = true
    have hex : ∃ n, Bad n := ⟨Y.card, Y, hYU, rfl, hy, X, hXY, hX⟩
    obtain ⟨S, hSU, hsize, hf, B, hBS, ht⟩ := Nat.find_spec hex
    have pred (i : I) (hi : i ∈ S) (C : Finset I) (hC : C ⊆ S.erase i)
        (hc : g C = true) : g (S.erase i) = true := by
      cases he : g (S.erase i) with
      | true => rfl
      | false =>
        have hw : Bad (S.erase i).card :=
          ⟨_, (Finset.erase_subset _ _).trans hSU, rfl, he, C, hC, hc⟩
        have := Nat.find_min' hex hw
        have := erase_lt hi
        omega
    let Pos (n : ℕ) := ∃ A : Finset I, A ⊆ S ∧ A.card = n ∧ g A = true
    have hex' : ∃ n, Pos n := ⟨B.card, B, hBS, rfl, ht⟩
    obtain ⟨A, hAS, hsize', ha⟩ := Nat.find_spec hex'
    have hdel (j : I) (hj : j ∈ A) : g (A.erase j) = false := by
      cases he : g (A.erase j) with
      | false => rfl
      | true =>
        have hw : Pos (A.erase j).card :=
          ⟨_, (Finset.erase_subset _ _).trans hAS, rfl, he⟩
        have := Nat.find_min' hex' hw
        have := erase_lt hj
        omega
    have hAU := hAS.trans hSU
    have hat := hmin A hAU ha
    obtain ⟨i, hi, hiA⟩ := miss hAS (by rintro rfl; simp [ha] at hf)
    have hAi : A ⊆ S.erase i := away hAS hiA
    have hoi := pred i hi A hAi ha
    by_cases heq : A = S.erase i
    · have hsub : A ⊆ (A.filter fun j => g (A.erase j) = false) :=
        fun j hj => Finset.mem_filter.mpr ⟨hj, hdel j hj⟩
      have hk := hsat A hAU ha (hat.trans (Finset.card_le_card hsub)) i (hSU hi)
      rw [heq, Finset.insert_erase hi, hf] at hk
      contradiction
    obtain ⟨k, hk, hkA⟩ := miss hAi heq
    have hki := (Finset.mem_erase.mp hk).1
    have hks := (Finset.mem_erase.mp hk).2
    have hok := pred k hks A (away hAS hkA) ha
    let D := S.filter fun j => g (S.erase j) = true
    have hd : D.card ≤ 2 := hreject S hSU hf
    have hiD : i ∈ D := Finset.mem_filter.mpr ⟨hi, hoi⟩
    have hkD : k ∈ D := Finset.mem_filter.mpr ⟨hks, hok⟩
    have hsub : A ⊆ ((S.erase i).filter fun j =>
        g ((S.erase i).erase j) = false) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨hAi hj, ?_⟩
      cases he : g ((S.erase i).erase j) with
      | false => rfl
      | true =>
        have hss : (S.erase i).erase j ⊆ S.erase j := by
          intro v hv
          obtain ⟨hvj, hv'⟩ := Finset.mem_erase.mp hv
          exact Finset.mem_erase.mpr ⟨hvj, (Finset.mem_erase.mp hv').2⟩
        have hjD : j ∈ D := Finset.mem_filter.mpr ⟨hAS hj,
          pred j (hAS hj) _ hss he⟩
        have h3 : ({j, k, i} : Finset I) ⊆ D := by
          simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            using And.intro hjD (And.intro hkD hiD)
        have hji : j ≠ i := fun e => hiA (e ▸ hj)
        have hjk : j ≠ k := fun e => hkA (e ▸ hj)
        have hbad := (Finset.card_le_card h3).trans hd
        simp [hji, hjk, hki] at hbad
    have hk' := hsat (S.erase i) ((Finset.erase_subset _ _).trans hSU) hoi
      (hat.trans (Finset.card_le_card hsub)) i (hSU hi)
    rw [Finset.insert_erase hi, hf] at hk'
    contradiction



end Problem
