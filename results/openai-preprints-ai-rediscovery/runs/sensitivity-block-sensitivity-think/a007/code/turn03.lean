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

namespace GuardPeel

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def Hit (A B : Finset I) : Prop := ∃ i ∈ A, i ∈ B

private theorem hit_mono {A B C : Finset I} (h : B ⊆ C) :
    Hit A B → Hit A C := fun ⟨i, hi, hj⟩ => ⟨i, hi, h hj⟩

private theorem count_hits (X : Finset J) (B : J → Finset I) (d : ℕ)
    (load : ∀ i, (X.filter fun j => i ∈ B j).card ≤ d) (S : Finset I) :
    (X.filter fun j => Hit (B j) S).card ≤ S.card * d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Hit]
  | @insert i S hi ih =>
    have sub : (X.filter fun j => Hit (B j) (insert i S)) ⊆
        (X.filter fun j => i ∈ B j) ∪ (X.filter fun j => Hit (B j) S) := by
      intro j hj
      obtain ⟨hj, k, hk, hki⟩ := Finset.mem_filter.mp hj
      rcases Finset.mem_insert.mp hki with rfl | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj, hk⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj, k, hk, h⟩))
    have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul]
    have hl := load i
    omega

/-- A hereditary counting cut for candidate tables. `B` are the positive rows,
`G` their guards, and `cut` is the dual certificate for a single guard. Rows
may repeat and have coordinate congestion `d`. With at most two guards, cuts
of size two, and guard classes of size at most `3*d`, the bound is `9*d`.

The pivot need not have the largest guard set. It is chosen by double counting
*only the rows with a remaining guard*. After charging the failed cuts, every
surviving row shares all of the pivot's remaining guards. -/
theorem guard_class_packing (X : Finset J) (B G : J → Finset I)
    (d k c m : ℕ)
    (load : ∀ i, (X.filter fun j => i ∈ B j).card ≤ d)
    (apart : ∀ j ∈ X, Disjoint (B j) (G j))
    (rank : ∀ j ∈ X, (G j).card ≤ k)
    (fiber : ∀ H : Finset I, (X.filter fun j => G j = H).card ≤ m)
    (cut : ∀ a ∈ X, ∀ i ∈ G a, ∃ K : Finset I, K.card ≤ c ∧
      ∀ j ∈ X, Hit (B j) K ∨ Hit (B a) (G j) ∨ i ∈ G j) :
    X.card ≤ m + (c + 1) * k * d := by
  classical
  have small_load (Y : Finset J) (hY : Y ⊆ X) (i : I) :
      (Y.filter fun j => i ∈ B j).card ≤ d := by
    apply (Finset.card_le_card ?_).trans (load i)
    intro j hj
    exact Finset.mem_filter.mpr ⟨hY (Finset.mem_filter.mp hj).1,
      (Finset.mem_filter.mp hj).2⟩
  have collect (a : J) (ha : a ∈ X) (S : Finset I) (hS : S ⊆ G a) :
      ∃ K : Finset I, K.card ≤ S.card * c ∧ ∀ j ∈ X,
        ¬ Hit (B j) K → ¬ Hit (B a) (G j) → S ⊆ G j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, by simp, fun _ _ _ _ => Finset.empty_subset _⟩
    | @insert i S hi ih =>
      obtain ⟨K, hK, good⟩ := ih (fun _ hx => hS (Finset.mem_insert_of_mem hx))
      obtain ⟨T, hT, goodi⟩ := cut a ha i (hS (Finset.mem_insert_self _ _))
      refine ⟨K ∪ T, ?_, ?_⟩
      · have hu := Finset.card_union_le K T
        rw [Finset.card_insert_of_notMem hi, Nat.add_mul]
        omega
      · intro j hj hn hg
        have hnK : ¬ Hit (B j) K := fun h => hn (hit_mono Finset.subset_union_left h)
        have hnT : ¬ Hit (B j) T := fun h => hn (hit_mono Finset.subset_union_right h)
        exact Finset.insert_subset ((goodi j hj).resolve_left hnT |>.resolve_left hg)
          (good j hj hnK hg)
  have aux (n : ℕ) : ∀ Y : Finset J, Y ⊆ X → ∀ H : Finset I,
      (∀ j ∈ Y, H ⊆ G j) → (∀ j ∈ Y, (G j \ H).card ≤ n) →
      Y.card ≤ m + (c + 1) * n * d := by
    induction n using Nat.strong_induction_on with
    | h n rec =>
      intro Y hY H shared size
      let F := Y.filter fun j => (G j \ H).Nonempty
      have fsub : F ⊆ Y := Finset.filter_subset _ _
      by_cases existsGuard : F.Nonempty
      · let inCost (a : J) := (Y.filter fun j => Hit (B a) (G j \ H)).card
        have balance : (∑ a ∈ F, inCost a) ≤ ∑ a ∈ F, (G a \ H).card * d := by
          calc
            _ = ∑ j ∈ Y, (F.filter fun a => Hit (B a) (G j \ H)).card := by
              simp only [inCost, Finset.card_eq_sum_ones, Finset.sum_filter]
              rw [Finset.sum_comm]
            _ ≤ ∑ j ∈ Y, (G j \ H).card * d := by
              exact Finset.sum_le_sum fun j _ =>
                count_hits F B d (small_load F (fsub.trans hY)) (G j \ H)
            _ = _ := by
              simp only [F, Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro j _
              split_ifs with hn
              · rfl
              · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
        obtain ⟨a, ha, cheap⟩ : ∃ a ∈ F, inCost a ≤ (G a \ H).card * d := by
          by_contra! bad
          obtain ⟨a, ha⟩ := existsGuard
          exact (not_lt_of_ge balance) (Finset.sum_lt_sum
            (fun j hj => (bad j hj).le) ⟨a, ha, bad a ha⟩)
        let S := G a \ H
        have hay := fsub ha
        have hax := hY hay
        have spos : 0 < S.card := Finset.card_pos.mpr (Finset.mem_filter.mp ha).2
        have sle : S.card ≤ n := size a hay
        obtain ⟨K, hK, good⟩ := collect a hax S (fun _ hi => (Finset.mem_sdiff.mp hi).1)
        let Z := Y.filter fun j => S ⊆ G j
        have zsub : Z ⊆ Y := Finset.filter_subset _ _
        have cover : Y ⊆ Z ∪ (Y.filter fun j => Hit (B j) K) ∪
            (Y.filter fun j => Hit (B a) (G j \ H)) := by
          intro j hj
          by_cases h : Hit (B a) (G j \ H)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩)
          apply Finset.mem_union_left
          by_cases h' : Hit (B j) K
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h'⟩)
          apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hj, good j (hY hj) h' ?_⟩
          rintro ⟨i, hi, hig⟩
          exact h ⟨i, hi, Finset.mem_sdiff.mpr ⟨hig, fun hin =>
            Finset.disjoint_left.mp (apart a hax) hi (shared a hay hin)⟩⟩
        have zshared (j : J) (hj : j ∈ Z) : H ∪ S ⊆ G j :=
          Finset.union_subset (shared j (zsub hj)) (Finset.mem_filter.mp hj).2
        have zsize (j : J) (hj : j ∈ Z) : (G j \ (H ∪ S)).card ≤ n - S.card := by
          have sub : S ⊆ G j \ H := by
            intro i hi
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2 hi,
              (Finset.mem_sdiff.mp hi).2⟩
          have eqn : G j \ (H ∪ S) = (G j \ H) \ S := by
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_union]
            tauto
          rw [eqn, Finset.card_sdiff_of_subset sub]
          exact Nat.sub_le_sub_right (size j (zsub hj)) _
        have hz := rec (n - S.card) (by omega) Z (zsub.trans hY) (H ∪ S) zshared zsize
        have charged := (count_hits Y B d (small_load Y hY) K).trans
          (Nat.mul_le_mul_right d hK)
        have hcover := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
        have hu := Finset.card_union_le Z (Y.filter fun j => Hit (B j) K)
        change (Y.filter fun j => Hit (B a) (G j \ H)).card ≤ S.card * d at cheap
        have hrem := Nat.sub_add_cancel sle
        calc
          Y.card ≤ (m + (c + 1) * (n - S.card) * d) + S.card * c * d + S.card * d := by
            omega
          _ = m + (c + 1) * n * d := by
            conv_rhs => rw [← hrem]
            ring
      · have sub : Y ⊆ X.filter fun j => G j = H := by
          intro j hj
          refine Finset.mem_filter.mpr ⟨hY hj, Finset.Subset.antisymm ?_ (shared j hj)⟩
          intro i hi
          by_contra h
          exact existsGuard ⟨j, Finset.mem_filter.mpr
            ⟨hj, i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩⟩
        have hcard := (Finset.card_le_card sub).trans (fiber H)
        omega
  exact aux k X (fun _ h => h) ∅ (fun _ _ => Finset.empty_subset _)
    (fun j hj => by simpa using rank j hj)

end GuardPeel



end Problem
