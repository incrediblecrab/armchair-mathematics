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

/-- At the weighted budget `(L,q) = (3,3/2)`, a neutral upper face can fail
to be downward closed only if it contains this exact four-coordinate
restriction: without the center everything accepts; with the center, only
the singleton and the full set accept. -/
theorem neutral_face_return_claw {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U : Finset I)
    (hsmall : ∀ A ⊆ U, A.card ≤ 1 → g A = true)
    (hreject : ∀ A ⊆ U, g A = false →
      3 * (A.filter fun i => g (A.erase i) = true).card +
      2 * ((U \ A).filter fun i => g (insert i A) = true).card ≤ 6)
    (haccept : ∀ A ⊆ U, g A = true →
      (A.filter fun i => g (A.erase i) = false).card ≤ 3)
    (hreturn : ∃ S ⊆ U, g S = true ∧ ∃ B ⊆ S, g B = false) :
    ∃ S ⊆ U, S.card = 4 ∧ ∃ c ∈ S, ∀ A ⊆ S,
      g A = true ↔ c ∉ A ∨ A.card ≤ 1 ∨ A = S := by
  classical
  have ec {T : Finset I} {i : I} (hi : i ∈ T) :
      (T.erase i).card + 1 = T.card := by
    rw [Finset.card_erase_of_mem hi]
    have hp : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have away {A B : Finset I} {i : I} (h : A ⊆ B) (hn : i ∉ A) :
      A ⊆ B.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj), h hj⟩
  have miss {A B : Finset I} (h : A ⊆ B) (hne : A ≠ B) :
      ∃ i ∈ B, i ∉ A := by
    by_contra! h'
    exact hne (Finset.ext fun i => ⟨fun hi => h hi, fun hi => h' i hi⟩)
  have doubleSub (T : Finset I) (i j : I) :
      (T.erase i).erase j ⊆ T.erase j := by
    intro k hk
    obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_erase.mpr ⟨hkj, (Finset.mem_erase.mp hk').2⟩

  let Wit (n : ℕ) : Prop :=
    ∃ S : Finset I, S ⊆ U ∧ S.card = n ∧ g S = true ∧ ∃ B ⊆ S, g B = false
  have hex : ∃ n, Wit n := by
    obtain ⟨S, hS, hg, B, hB, hf⟩ := hreturn
    exact ⟨S.card, S, hS, rfl, hg, B, hB, hf⟩
  obtain ⟨S, hSU, hsize, hg, B, hBS, hB⟩ := Nat.find_spec hex
  have lower (i : I) (hi : i ∈ S) (ht : g (S.erase i) = true)
      (A : Finset I) (hA : A ⊆ S.erase i) : g A = true := by
    cases ha : g A with
    | true => rfl
    | false =>
      have hw : Wit (S.erase i).card :=
        ⟨S.erase i, (Finset.erase_subset _ _).trans hSU, rfl, ht, A, hA, ha⟩
      have hm := Nat.find_min' hex hw
      have he := ec hi
      omega

  -- A rejecting predecessor of S spends two units on the addition back to S.
  have bounce (i : I) (hi : i ∈ S) (hf : g (S.erase i) = false) :
      ((S.erase i).filter fun j => g ((S.erase i).erase j) = true).card ≤ 1 := by
    have hb := hreject (S.erase i) ((Finset.erase_subset _ _).trans hSU) hf
    have hm : i ∈ ((U \ S.erase i).filter fun j => g (insert j (S.erase i)) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hSU hi, by simp⟩,
        by simpa only [Finset.insert_erase hi] using hg⟩
    have hp : 0 < ((U \ S.erase i).filter fun j => g (insert j (S.erase i)) = true).card :=
      Finset.card_pos.mpr ⟨i, hm⟩
    omega
  have hneBS : B ≠ S := by
    intro e
    simp [e, hg] at hB
  obtain ⟨v, hv, hvB⟩ := miss hBS hneBS
  have badV : g (S.erase v) = false := by
    cases he : g (S.erase v) with
    | false => rfl
    | true =>
      have h := lower v hv he B (away hBS hvB)
      simp [hB] at h
  have large : 3 ≤ (S.erase v).card := by
    by_contra! hn
    have hsub : S.erase v ⊆
        ((S.erase v).filter fun j => g ((S.erase v).erase j) = true) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨hj, hsmall _ ?_ ?_⟩
      · exact (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hSU)
      · have he := ec hj
        omega
    have hle := (Finset.card_le_card hsub).trans (bounce v hv badV)
    have ht := hsmall (S.erase v) ((Finset.erase_subset _ _).trans hSU) hle
    simp [badV] at ht

  let D := S.filter fun i => g (S.erase i) = false
  let E := S.filter fun i => g (S.erase i) = true
  have hun : D ∪ E = S := by
    ext i
    simp only [D, E, Finset.mem_union, Finset.mem_filter]
    cases g (S.erase i) <;> simp
  have hdj : Disjoint D E := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have hf : g (S.erase i) = false := (Finset.mem_filter.mp hi).2
    have ht : g (S.erase i) = true := (Finset.mem_filter.mp hj).2
    simp [hf] at ht
  have hsum : D.card + E.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdj, hun]
  have hd : D.card ≤ 3 := haccept S hSU hg
  have he : E.card ≤ 1 := by
    have hsub : E ⊆ ((S.erase v).filter fun j => g ((S.erase v).erase j) = true) := by
      intro j hj
      have hjs : j ∈ S := (Finset.mem_filter.mp hj).1
      have ht : g (S.erase j) = true := (Finset.mem_filter.mp hj).2
      have hjv : j ≠ v := by
        rintro rfl
        simp [badV] at ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjv, hjs⟩,
        lower j hjs ht _ (doubleSub S v j)⟩
    exact (Finset.card_le_card hsub).trans (bounce v hv badV)
  have hfour : S.card = 4 := by
    have hv' := ec hv
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show E.card = 1 by omega)
  have hcE : c ∈ E := by rw [hc]; simp
  have hcS : c ∈ S := (Finset.mem_filter.mp hcE).1
  have hgc : g (S.erase c) = true := (Finset.mem_filter.mp hcE).2
  refine ⟨S, hSU, hfour, c, hcS, ?_⟩
  intro A hAS
  constructor
  · intro ha
    by_cases hn : c ∉ A
    · exact Or.inl hn
    have hcA : c ∈ A := not_not.mp hn
    by_cases hs : A.card ≤ 1
    · exact Or.inr (Or.inl hs)
    apply Or.inr
    apply Or.inr
    by_contra hne
    obtain ⟨i, hi, hiA⟩ := miss hAS hne
    have hic : i ≠ c := by rintro rfl; exact hiA hcA
    have hAi : A ⊆ S.erase i := away hAS hiA
    have hfi : g (S.erase i) = false := by
      cases ht : g (S.erase i) with
      | false => rfl
      | true =>
        have hm : i ∈ E := Finset.mem_filter.mpr ⟨hi, ht⟩
        rw [hc] at hm
        exact (hic (Finset.mem_singleton.mp hm)).elim
    have hne' : A ≠ S.erase i := by
      intro e
      simp [e, hfi] at ha
    obtain ⟨j, hj, hjA⟩ := miss hAi hne'
    have hAij : A = (S.erase i).erase j := by
      apply Finset.eq_of_subset_of_card_le (away hAi hjA)
      have hei := ec hi
      have hej := ec hj
      omega
    have hjc : j ≠ c := by rintro rfl; exact hjA hcA
    have hsub : ({j, c} : Finset I) ⊆
        ((S.erase i).filter fun k => g ((S.erase i).erase k) = true) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with e | e
      · subst k
        exact Finset.mem_filter.mpr ⟨hj, hAij ▸ ha⟩
      · subst k
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hic, hcS⟩,
          lower c hcS hgc _ (doubleSub S i c)⟩
    have htwo := (Finset.card_le_card hsub).trans (bounce i hi hfi)
    simp [hjc] at htwo
  · rintro (hn | hs | e)
    · exact lower c hcS hgc A (away hAS hn)
    · exact hsmall A (hAS.trans hSU) hs
    · simpa only [e] using hg



end Problem
