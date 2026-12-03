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

namespace TriplePins

abbrev I := Fin 33
def grp (i : I) := i.val / 3
def mates (i : I) : Finset I := Finset.univ.filter fun j => grp j = grp i ∧ j ≠ i
def outside (i : I) : Finset I := Finset.univ.filter fun j => grp j ≠ grp i
def third (i j : I) : Finset I := Finset.univ.filter fun k => grp k ≠ grp i ∧ grp k ≠ grp j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sizes : (∀ i, (mates i).card = 2 ∧ (outside i).card = 30) ∧
    (∀ i j, grp i ≠ grp j → (third i j).card = 27) := by decide

def mask (S : Finset I) : I → Bool := fun i => decide (i ∈ S)
def toggle (S : Finset I) (i : I) := if i ∈ S then S.erase i else insert i S
def err (f : (I → Bool) → Bool) (c : Bool) (S : Finset I) : ℕ :=
  if f (mask S) = c then 0 else 1

theorem flip_mask (S : Finset I) (i : I) : flip (mask S) {i} = mask (toggle S i) := by
  classical
  funext j
  by_cases hi : i ∈ S <;> by_cases hj : j = i <;> simp_all [flip, mask, toggle]

variable (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 4)
include hs

theorem cap (S D : Finset I) (c : Bool) (h : f (mask S) = c) :
    (∑ i ∈ D, err f c (toggle S i)) ≤ 4 := by
  classical
  have he : (∑ i ∈ D, err f c (toggle S i)) =
      (D.filter fun i => f (flip (mask S) {i}) ≠ f (mask S)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f (mask (toggle S i)) = c <;> simp [flip_mask, h, err, hi]
  rw [he]
  have hsup {J : Type} [Fintype J] (g : (J → Bool) → Bool) (x : J → Bool) :
      sensitivityAt g x ≤ sensitivity g := by
    unfold sensitivity
    exact Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ x)
  refine le_trans (b := sensitivityAt f (mask S)) (Finset.card_le_card ?_) ((hsup f _).trans hs)
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

theorem propagate (S D : Finset I) (c : Bool) :
    (∑ i ∈ D, err f c (toggle S i)) ≤ 4 + D.card * err f c S := by
  by_cases h : f (mask S) = c
  · simpa [err, h] using cap f hs S D c h
  · have H : (∑ i ∈ D, err f c (toggle S i)) ≤ ∑ _i ∈ D, 1 := by
      exact Finset.sum_le_sum fun i _ => by simp [err]; split <;> omega
    simpa [err, h] using H.trans (Nat.le_add_left _ 4)

theorem pinned (S D G : Finset I) (c : Bool) (h : f (mask S) = c)
    (hd : Disjoint D G) (hg : G.card = 2)
    (hh : ∀ i ∈ G, f (mask (toggle S i)) ≠ c) :
    (∑ i ∈ D, err f c (toggle S i)) ≤ 2 := by
  have H := cap f hs S (D ∪ G) c h
  rw [Finset.sum_union hd] at H
  have hG : (∑ i ∈ G, err f c (toggle S i)) = 2 := by
    calc
      _ = ∑ _i ∈ G, 1 := Finset.sum_congr rfl fun i hi => by simp [err, hh i hi]
      _ = 2 := by simp [hg]
  omega

theorem six (S D : Finset I) (hd : D.card = 6) :
    2 ≤ 2 * err f false S + ∑ i ∈ D, err f true (toggle S i) := by
  by_cases h : f (mask S) = false
  · have H := cap f hs S D false h
    have H' : (∑ i ∈ D, err f false (toggle S i)) + (∑ i ∈ D, err f true (toggle S i)) = 6 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _i ∈ D, 1 := Finset.sum_congr rfl fun i _ => by
          cases hv : f (mask (toggle S i)) <;> simp [err, hv]
        _ = 6 := by simp [hd]
    omega
  · simp [err, h]

theorem grow (i : I) (S : Finset I) (c : Bool)
    (hS : ∀ j ∈ outside i, j ∉ S)
    (hfirst : (∑ j ∈ outside i, err f c (toggle S j)) ≤ 2) :
    (∑ j ∈ outside i, ∑ k ∈ third i j, err f c (insert k (insert j S))) ≤ 174 := by
  have first : (∑ j ∈ outside i, err f c (insert j S)) ≤ 2 := by
    convert hfirst using 1
    exact Finset.sum_congr rfl fun j hj => by rw [toggle, if_neg (hS j hj)]
  calc
    _ ≤ ∑ j ∈ outside i, (4 + 27 * err f c (insert j S)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have H := propagate f hs (insert j S) (third i j) c
      rw [sizes.2 i j (Ne.symm hj')] at H
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) H
      intro k hk
      obtain ⟨hki, hkj⟩ := (Finset.mem_filter.mp hk).2
      have hout : k ∈ outside i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
      have hne : k ≠ j := fun eq => hkj (congrArg grp eq)
      simp [toggle, hne, hS k hout]
    _ ≤ 174 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        (sizes.1 i).2]
      omega

end TriplePins



end Problem
