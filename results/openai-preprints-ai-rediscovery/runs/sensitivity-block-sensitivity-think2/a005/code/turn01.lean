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

def q2Guards {I : Type*} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool) (A : Finset I) : Finset I :=
  Finset.univ.filter fun i => g (insert i A) = false

private theorem q2_fill {I : Type*} [DecidableEq I] (g : Finset I → Bool)
    (hd : ∀ S, g S = false → (S.filter fun i => g (S.erase i) = true).card ≤ 1)
    (X U : Finset I) (hx : g X = true)
    (hu : ∀ i ∈ U, g (insert i X) = true) : g (X ∪ U) = true := by
  classical
  induction U using Finset.induction_on generalizing X with
  | empty => simpa using hx
  | @insert i U hi ih =>
    have hix := hu i (Finset.mem_insert_self i U)
    have step (k : I) (hk : k ∈ U) : g (insert k (insert i X)) = true := by
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      have hkx := hu k (Finset.mem_insert_of_mem hk)
      by_cases hiX : i ∈ X
      · simpa [Finset.insert_eq_of_mem hiX] using hkx
      by_cases hkX : k ∈ X
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hkX : k ∈ insert i X)]
        exact hix
      let S := insert k (insert i X)
      change g S = true
      cases he : g S with
      | true => rfl
      | false =>
        exfalso
        have ei : S.erase i = insert k X := by
          ext a
          simp only [S, Finset.mem_erase, Finset.mem_insert]
          grind
        have ek : S.erase k = insert i X := by
          ext a
          simp only [S, Finset.mem_erase, Finset.mem_insert]
          grind
        have hpair : ({i, k} : Finset I) ⊆ S.filter (fun a => g (S.erase a) = true) := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact Finset.mem_filter.mpr ⟨by simp [S], ei ▸ hkx⟩
          · obtain rfl := Finset.mem_singleton.mp ha
            exact Finset.mem_filter.mpr ⟨by simp [S], ek ▸ hix⟩
        have hle := Finset.card_le_card hpair
        have hc : ({i, k} : Finset I).card = 2 := by simp [Ne.symm hki]
        have := hd S he
        omega
    have heq : X ∪ insert i U = insert i X ∪ U := by
      ext a
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [heq]
    exact ih (X := insert i X) hix step

/-- At budget `(L,q) = (3,2)`, each sensitive addition at an accepting
endpoint gives a transversal. Every accepting block either meets `H` or
has a guard on the fixed positive coordinates `insert j A`. The cost of
`H` is at most the number of guards of `A`, not the ambient dimension. -/
theorem q2_guard_transversal {I : Type*} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ S, g S = false →
      (Finset.univ.filter fun i => g (insert i S) = true).card +
      2 * (S.filter fun i => g (S.erase i) = true).card ≤ 3)
    (A : Finset I) (hA : g A = true) (j : I) (hj : j ∈ q2Guards g A) :
    ∃ H : Finset I, H.card ≤ (q2Guards g A).card ∧
      ∀ B : Finset I, g B = true → Disjoint B H →
        ∃ i ∈ insert j A, i ∈ q2Guards g B := by
  classical
  have hd (S : Finset I) (hs : g S = false) :
      (S.filter fun i => g (S.erase i) = true).card ≤ 1 := by
    have := budget S hs
    omega
  have nonguard {B : Finset I} {i : I} (hi : i ∉ q2Guards g B) :
      g (insert i B) = true := by
    cases he : g (insert i B) <;> simp_all [q2Guards]
  let N := q2Guards g A
  let D := Finset.univ \ N
  have hjN : j ∈ N := hj
  have hAD : A ⊆ D := by
    intro i hi
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [N, q2Guards, Finset.insert_eq_of_mem hi, hA]
  have good (Y : Finset I) (ha : A ⊆ Y) (hy : Y ⊆ D) : g Y = true := by
    have hh := q2_fill g hd A Y hA
      (fun i hi => nonguard (Finset.mem_sdiff.mp (hy hi)).2)
    rwa [Finset.union_eq_right.mpr ha] at hh
  let F := D.powerset.filter fun S => A ⊆ S ∧ g (insert j S) = false
  have hja : g (insert j A) = false := (Finset.mem_filter.mp hj).2
  have hAF : A ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hAD, Finset.Subset.rfl, hja⟩
  obtain ⟨T, ht, hmax⟩ :=
    Finset.exists_max_image F (fun S : Finset I => S.card) ⟨A, hAF⟩
  obtain ⟨htD, hAT, htfalse⟩ := Finset.mem_filter.mp ht
  have hTD : T ⊆ D := Finset.mem_powerset.mp htD
  have hjT : j ∉ T := fun h => (Finset.mem_sdiff.mp (hTD h)).2 hjN
  let V := Finset.univ.filter fun i => g (insert i (insert j T)) = true
  have hV : V.card ≤ 1 := by
    have hm : j ∈ (insert j T).filter (fun i => g ((insert j T).erase i) = true) := by
      apply Finset.mem_filter.mpr
      exact ⟨by simp, by simpa [hjT] using good T hAT hTD⟩
    have hp := Finset.card_pos.mpr ⟨j, hm⟩
    have hb := budget (insert j T) htfalse
    dsimp only [V]
    omega
  let H := N.erase j ∪ V
  refine ⟨H, ?_, ?_⟩
  · have h1 := Finset.card_union_le (N.erase j) V
    have h2 := Finset.card_erase_add_one hjN
    change (N.erase j ∪ V).card ≤ N.card
    omega
  · have cover (i : I) (hi : i ∉ insert j T) : i ∈ H := by
      have hne : i ≠ j := by
        intro e
        subst i
        simp at hi
      have hiT : i ∉ T := fun h => hi (Finset.mem_insert_of_mem h)
      by_cases hin : i ∈ N
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hne, hin⟩))
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have htop : g (insert j (insert i T)) = true := by
        cases he : g (insert j (insert i T)) with
        | true => rfl
        | false =>
          exfalso
          have hDT : insert i T ⊆ D := by
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin⟩
            · exact hTD ha
          have hf : insert i T ∈ F := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hDT, fun a ha => Finset.mem_insert_of_mem (hAT ha), he⟩
          have hle := hmax _ hf
          simpa [hiT] using hle
      simpa only [Finset.insert_comm] using htop
    intro B hB hdis
    by_contra! hnone
    have hBT : B ⊆ insert j T := by
      intro i hi
      by_contra h
      exact Finset.disjoint_left.mp hdis hi (cover i h)
    have hbpos : g (B ∪ insert j A) = true :=
      q2_fill g hd B (insert j A) hB (fun i hi => nonguard (hnone i hi))
    let Y := (B ∪ A).erase j
    have hAY : A ⊆ Y := by
      intro i hi
      apply Finset.mem_erase.mpr
      exact ⟨fun e => hjT (e ▸ hAT hi), Finset.mem_union.mpr (Or.inr hi)⟩
    have hYT : Y ⊆ T := by
      intro i hi
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
      rcases Finset.mem_union.mp hmem with hb | ha
      · exact (Finset.mem_insert.mp (hBT hb)).resolve_left hne
      · exact hAT ha
    have hYj : insert j Y = B ∪ insert j A := by
      ext i
      simp only [Y, Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
      by_cases h : i = j <;> tauto
    have hs (i : I) (hi : i ∈ insert j T) : g (insert i Y) = true := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [hYj] using hbpos
      · apply good
        · exact fun a ha => Finset.mem_insert_of_mem (hAY ha)
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hTD hi
          · exact hTD (hYT ha)
    have hy := q2_fill g hd Y (insert j T) (good Y hAY (hYT.trans hTD)) hs
    have hsub : Y ⊆ insert j T := fun a ha => Finset.mem_insert_of_mem (hYT ha)
    rw [Finset.union_eq_right.mpr hsub, htfalse] at hy
    contradiction



end Problem
