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

namespace CriticalRows

def packing {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (G : Finset (Finset I)) : Prop :=
  (∀ A ∈ G, f (flip x A) ≠ f x) ∧
  (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B)

private theorem shrink_family {I : Type} {f : (I → Bool) → Bool} {x : I → Bool}
    {G H : Finset (Finset I)} (hg : packing f x G) (hh : H ⊆ G) :
    packing f x H :=
  ⟨fun A hA => hg.1 A (hh hA),
   fun A hA B hB => hg.2 A (hh hA) B (hh hB)⟩

private theorem member_nonempty {I : Type} {f : (I → Bool) → Bool} {x : I → Bool}
    {G : Finset (Finset I)} (hg : packing f x G) {A : Finset I} (hA : A ∈ G) :
    A.Nonempty := by
  classical
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  have hz : flip x A = x := by funext i; simp [he, flip]
  exact hg.1 A hA (congrArg f hz)

/-- Tighten any packing without increasing its support. At every input, either
the sum of the sizes of the row-local packings is strictly below the original
packing size, or every local packing is precisely the original whole row.
In particular, splitting one row into `k ≥ 2` disjoint sensitive subblocks
forces at least `k` other rows to have completely monochromatic fibers. -/
theorem critical_row_rigidity {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (blocks : Finset (Finset I))
    (hb : packing f x blocks) :
    ∃ (y : I → Bool) (G : Finset (Finset I)),
      packing f y G ∧ G.card = blocks.card ∧ G.biUnion id ⊆ blocks.biUnion id ∧
      ∀ (z : I → Bool) (Q : Finset I → Finset (Finset I)),
        (∀ A ∈ G, packing f z (Q A)) →
        (∀ A ∈ G, ∀ T ∈ Q A, T ⊆ A) →
        (∑ A ∈ G, (Q A).card) < G.card ∨ (∀ A ∈ G, Q A = {A}) := by
  classical
  let V := blocks.biUnion id
  let feasible := fun U : Finset I =>
    ∃ (y : I → Bool) (G : Finset (Finset I)),
      packing f y G ∧ G.card = blocks.card ∧ G.biUnion id ⊆ U
  let F := V.powerset.filter feasible
  have hV : V ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (by rfl), x, blocks, hb, rfl, by rfl⟩
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image F Finset.card ⟨V, hV⟩
  have hUV : U ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  obtain ⟨y, G, hg, hgc, hGU⟩ := (Finset.mem_filter.mp hU).2
  have critical (z : I → Bool) (H : Finset (Finset I)) (hh : packing f z H)
      (hbig : blocks.card ≤ H.card) (hHU : H.biUnion id ⊆ U) :
      U ⊆ H.biUnion id := by
    obtain ⟨T, hTH, hTc⟩ := Finset.exists_subset_card_eq hbig
    have ht : T.biUnion id ⊆ H.biUnion id := by
      intro i hi
      obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨A, hTH hA, hiA⟩
    have hm : H.biUnion id ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hHU.trans hUV), z, T, shrink_family hh hTH, hTc, ht⟩
    have he := Finset.eq_of_subset_of_card_le hHU (hmin _ hm)
    rw [he]
  refine ⟨y, G, hg, hgc, hGU.trans hUV, ?_⟩
  intro z
  have coverage (Q : Finset I → Finset (Finset I))
      (hp : ∀ A ∈ G, packing f z (Q A))
      (hs : ∀ A ∈ G, ∀ T ∈ Q A, T ⊆ A)
      (hn : G.card ≤ ∑ A ∈ G, (Q A).card) :
      ∀ A ∈ G, ∀ i ∈ A, ∃ T ∈ Q A, i ∈ T := by
    let H := G.biUnion Q
    have hc : H.card = ∑ A ∈ G, (Q A).card := by
      apply Finset.card_biUnion
      intro A hA B hB hne
      apply Finset.disjoint_left.mpr
      intro T hTA hTB
      obtain ⟨i, hi⟩ := member_nonempty (hp A hA) hTA
      exact Finset.disjoint_left.mp (hg.2 A hA B hB hne)
        (hs A hA T hTA hi) (hs B hB T hTB hi)
    have hH : packing f z H := by
      constructor
      · intro T hT
        obtain ⟨A, hA, hTA⟩ := Finset.mem_biUnion.mp hT
        exact (hp A hA).1 T hTA
      · intro T hT S hS hne
        obtain ⟨A, hA, hTA⟩ := Finset.mem_biUnion.mp hT
        obtain ⟨B, hB, hSB⟩ := Finset.mem_biUnion.mp hS
        by_cases he : A = B
        · subst B
          exact (hp A hA).2 T hTA S hSB hne
        · exact Finset.disjoint_left.mpr fun i hiT hiS =>
            Finset.disjoint_left.mp (hg.2 A hA B hB he)
              (hs A hA T hTA hiT) (hs B hB S hSB hiS)
    have hHU : H.biUnion id ⊆ U := by
      intro i hi
      obtain ⟨T, hT, hiT⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨A, hA, hTA⟩ := Finset.mem_biUnion.mp hT
      exact hGU (Finset.mem_biUnion.mpr ⟨A, hA, hs A hA T hTA hiT⟩)
    have hback := critical z H hH (hgc ▸ hc.symm ▸ hn) hHU
    intro A hA i hi
    have hiH : i ∈ H.biUnion id := hback (hGU (Finset.mem_biUnion.mpr ⟨A, hA, hi⟩))
    obtain ⟨T, hT, hiT⟩ := Finset.mem_biUnion.mp hiH
    obtain ⟨B, hB, hTB⟩ := Finset.mem_biUnion.mp hT
    by_cases he : A = B
    · subst B
      exact ⟨T, hTB, hiT⟩
    · exact False.elim (Finset.disjoint_left.mp (hg.2 A hA B hB he)
        hi (hs B hB T hTB hiT))
  intro Q hp hs
  by_cases hlt : (∑ A ∈ G, (Q A).card) < G.card
  · exact Or.inl hlt
  right
  have hcov := coverage Q hp hs (le_of_not_gt hlt)
  have hnon (A : Finset I) (hA : A ∈ G) : (Q A).Nonempty := by
    obtain ⟨i, hi⟩ := member_nonempty hg hA
    obtain ⟨T, hT, _⟩ := hcov A hA i hi
    exact ⟨T, hT⟩
  have rigid (A : Finset I) (hA : A ∈ G) (T : Finset I) (hT : T ∈ Q A) :
      T = A := by
    let R := fun B : Finset I => if B = A then {T} else Q B
    have hRQ (B : Finset I) : R B ⊆ Q B := by
      by_cases he : B = A
      · subst B
        simp [R, hT]
      · simp [R, he]
    have hsize : G.card ≤ ∑ B ∈ G, (R B).card := calc
      G.card = ∑ _B ∈ G, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro B hB
        apply Finset.card_pos.mpr
        by_cases he : B = A
        · simp [R, he]
        · simpa [R, he] using hnon B hB
    have hcover := coverage R (fun B hB => shrink_family (hp B hB) (hRQ B))
      (fun B hB S hS => hs B hB S (hRQ B hS)) hsize
    apply le_antisymm (hs A hA T hT)
    intro i hi
    obtain ⟨S, hS, hiS⟩ := hcover A hA i hi
    have he : S = T := by simpa [R] using hS
    simpa [he] using hiS
  intro A hA
  obtain ⟨T, hT⟩ := hnon A hA
  ext S
  constructor
  · exact fun hS => Finset.mem_singleton.mpr (rigid A hA S hS)
  · intro hS
    have he := Finset.mem_singleton.mp hS
    simpa only [he, rigid A hA T hT] using hT

end CriticalRows



end Problem
