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

namespace FracPack

open Problem
open scoped Classical

private def UnitSeedBound : Prop :=
  ∀ (n : ℕ) (g : (Fin n → Bool) → Bool) (b : ℕ) (A : Fin b → Finset (Fin n)),
    g (fun _ => false) = false →
    (∀ j, g (flip (fun _ => false) (A j)) ≠ g (fun _ => false)) →
    (∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ 1) → b ≤ sensitivity g ^ 2

private theorem P_of_seed_bound (H : UnitSeedBound) : P := by
  classical
  refine ⟨1, ?_⟩
  intro n f
  rw [one_mul]
  suffices hb : blockSensitivity f ≤ sensitivity f ^ 2 by exact_mod_cast hb
  unfold blockSensitivity
  apply Finset.sup_le
  intro x _
  let T (y : Fin n → Bool) : Fin n → Bool := fun i => if y i then !(x i) else x i
  have T0 : T (fun _ => false) = x := by funext i; simp [T]
  have Tf (y : Fin n → Bool) (B : Finset (Fin n)) :
      T (flip y B) = flip (T y) B := by
    funext i
    by_cases hi : i ∈ B <;> cases hy : y i <;> simp [T, Problem.flip, hi, hy]
  let g (y : Fin n → Bool) : Bool := decide (f (T y) ≠ f x)
  have g0 : g (fun _ => false) = false := by simp [g, T0]
  have gs : sensitivity g ≤ sensitivity f := by
    unfold sensitivity
    apply Finset.sup_le
    intro y _
    calc
      sensitivityAt g y ≤ sensitivityAt f (T y) := by
        unfold sensitivityAt
        apply Finset.card_le_card
        intro i hi
        have hn := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro he
        apply hn
        simp only [g, Tf, he]
      _ ≤ _ := Finset.le_sup (Finset.mem_univ (T y))
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro blocks _
  split_ifs with h
  · let E : Fin blocks.card ≃ ↥blocks := by
      simpa using (Fintype.equivFin ↥blocks).symm
    let A (j : Fin blocks.card) : Finset (Fin n) := (E j).val
    have memA (j : Fin blocks.card) : A j ∈ blocks := (E j).property
    have hit (j : Fin blocks.card) :
        g (flip (fun _ => false) (A j)) ≠ g (fun _ => false) := by
      have hn := (h.2 (A j) (memA j)).2
      simp [g, Tf, T0, hn]
    have load (i : Fin n) : Fintype.card {j : Fin blocks.card // i ∈ A j} ≤ 1 := by
      have inj : Function.Injective (fun _ : {j : Fin blocks.card // i ∈ A j} => ()) := by
        intro j k _
        apply Subtype.ext
        apply E.injective
        apply Subtype.ext
        change A j.val = A k.val
        by_contra hn
        exact (Finset.disjoint_left.mp (h.1 _ (memA j.val) _ (memA k.val) hn))
          j.property k.property
      simpa using Fintype.card_le_of_injective _ inj
    exact (H n g _ A g0 hit load).trans (Nat.pow_le_pow_left gs 2)
  · exact Nat.zero_le _

theorem integral_seed_of_notP (h : ¬ P) :
    ∃ (n : ℕ) (g : (Fin n → Bool) → Bool) (b : ℕ) (A : Fin b → Finset (Fin n)),
      g (fun _ => false) = false ∧
      (∀ j, g (flip (fun _ => false) (A j)) ≠ g (fun _ => false)) ∧
      (∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ 1) ∧ sensitivity g ^ 2 < b := by
  classical
  have hn : ¬ UnitSeedBound := fun hb => h (P_of_seed_bound hb)
  unfold UnitSeedBound at hn
  push Not at hn
  exact hn

end FracPack


end Problem
