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

private def packCompose {I K : Type} (f : (I → Bool) → Bool)
    (g : (K → Bool) → Bool) (z : I × K → Bool) : Bool :=
  f (fun i => g (fun k => z (i,k)))

theorem indexed_multiset_lift {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : (K → Bool) → Bool) (y : K → Bool)
    {b m : ℕ} (A : Fin b → Finset I) (B : Fin m → Finset K)
    (cap : ∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ m)
    (hitA : ∀ j, f (flip (fun _ => g y) (A j)) ≠ f (fun _ => g y))
    (hitB : ∀ r, g (flip y (B r)) ≠ g y)
    (sepB : ∀ r t, r ≠ t → Disjoint (B r) (B t)) :
    ∃ C : Fin b → Finset (I × K),
      (∀ j l, j ≠ l → Disjoint (C j) (C l)) ∧
      (∀ j, packCompose f g (flip (fun p => y p.2) (C j)) ≠
        packCompose f g (fun p => y p.2)) := by
  classical
  let slot (i : I) : {j : Fin b // i ∈ A j} ↪ Fin m :=
    { toFun := fun j =>
        ⟨(Fintype.equivFin _ j).val,
          lt_of_lt_of_le (Fintype.equivFin _ j).isLt (cap i)⟩
      inj' := by
        intro j l h
        apply (Fintype.equivFin _).injective
        exact Fin.ext (congrArg (fun v : Fin m => v.val) h) }
  let R (j : Fin b) (i : I) : Finset K :=
    if h : i ∈ A j then B (slot i ⟨j,h⟩) else ∅
  let C (j : Fin b) : Finset (I × K) :=
    Finset.univ.filter fun p => p.2 ∈ R j p.1
  have memC (j : Fin b) (i : I) (k : K) :
      (i,k) ∈ C j ↔ k ∈ R j i := by simp [C]
  refine ⟨C, ?_, ?_⟩
  · intro j l hne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,k⟩ hj hl
    have hj' := (memC j i k).mp hj
    have hl' := (memC l i k).mp hl
    by_cases ha : i ∈ A j
    · by_cases hd : i ∈ A l
      · simp only [R, dif_pos ha] at hj'
        simp only [R, dif_pos hd] at hl'
        have hidx : slot i ⟨j,ha⟩ ≠ slot i ⟨l,hd⟩ :=
          fun h => hne (congrArg Subtype.val ((slot i).injective h))
        exact Finset.disjoint_left.mp (sepB _ _ hidx) hj' hl'
      · simp [R,hd] at hl'
    · simp [R,ha] at hj'
  · intro j
    have row (i : I) :
        (fun k => flip (fun p : I × K => y p.2) (C j) (i,k)) =
          flip y (R j i) := by
      funext k
      simp only [flip, memC]
    have emptyFlip : flip y (∅ : Finset K) = y := by
      funext k
      simp [flip]
    have out :
        (fun i => g (fun k => flip (fun p : I × K => y p.2) (C j) (i,k))) =
          flip (fun _ => g y) (A j) := by
      funext i
      rw [row]
      by_cases ha : i ∈ A j
      · have opp : ∀ a b : Bool, a ≠ b → a = !b := by decide
        simpa only [R, dif_pos ha, flip, if_pos ha] using
          opp _ _ (hitB (slot i ⟨j,ha⟩))
      · rw [show R j i = ∅ by simp [R,ha], emptyFlip]
        simp [flip,ha]
    change f _ ≠ f _
    rw [out]
    exact hitA j



end Problem
