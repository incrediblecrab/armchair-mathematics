```lean
namespace GuardPacking

open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def cls (G : Fin m → Finset I) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => G j = G i

-- Some row pays, in guard coordinates, for all rows outside its class.
theorem crowded (hm : 0 < m) (B G : Fin m → Finset I)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (sep : ∀ i j, G i ≠ G j →
      2 ≤ (G i ∩ B j).card + (G j ∩ B i).card) :
    ∃ i, m ≤ (cls G i).card + (G i).card := by
  classical
  let c (i j : Fin m) := (G i ∩ B j).card
  let D (i : Fin m) := Finset.univ \ cls G i
  have budget (i : Fin m) : ∑ j, c i j ≤ (G i).card := by
    calc
      _ = (Finset.univ.biUnion (fun j => G i ∩ B j)).card := by
        symm
        apply Finset.card_biUnion
        intro j hj k hk ne
        exact (dis j k ne).mono Finset.inter_subset_right Finset.inter_subset_right
      _ ≤ _ := Finset.card_le_card (by
        intro x hx
        obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_inter.mp hj).1)
  have cross (i : Fin m) : 2 * (D i).card ≤ ∑ j, (c i j + c j i) := by
    calc
      _ = ∑ _j ∈ D i, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ D i, (c i j + c j i) := by
        apply Finset.sum_le_sum
        intro j hj
        apply sep
        intro he
        exact (Finset.mem_sdiff.mp hj).2 (by simp [cls, he])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cross i)
  simp_rw [Finset.sum_add_distrib] at upper
  have swap : (∑ i, ∑ j, c j i) = ∑ i, ∑ j, c i j := Finset.sum_comm
  rw [swap, ← Finset.mul_sum] at upper
  have bud := Finset.sum_le_sum (s := Finset.univ) (fun i _ => budget i)
  by_contra! hn
  have less (i : Fin m) : (G i).card < (D i).card := by
    have hh := hn i
    simp [D, Finset.card_sdiff_of_subset] 
    omega
  have strict : (∑ i, (G i).card) < ∑ i, (D i).card :=
    Finset.sum_lt_sum (fun i _ => (less i).le)
      ⟨⟨0,hm⟩, Finset.mem_univ _, less _⟩
  omega

def up (f : Finset I → Bool) (X : Finset I) : Finset I :=
  (Finset.univ \ X).filter fun k => f (insert k X) ≠ f X

-- Restrict to coordinates outside the common guard. Every row of
-- the class is now a positive certificate. A maximal false site
-- misses a distinct sensitive upward coordinate in each such row.
theorem class_bound (f : Finset I → Bool) (B G : Fin m → Finset I)
    (h0 : f ∅ = false) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (avoid : ∀ i, Disjoint (B i) (G i))
    (cone : ∀ i X, B i ⊆ X → Disjoint X (G i) → f X = true)
    (K : ℝ) (cap : ∀ X, f X = false → ((up f X).card : ℝ) < K)
    (i : Fin m) : ((cls G i).card : ℝ) < K := by
  classical
  let cubes := Finset.univ.filter fun X : Finset I => Disjoint X (G i) ∧ f X = false
  have mem (X : Finset I) : X ∈ cubes ↔ Disjoint X (G i) ∧ f X = false := by simp [cubes]
  have ne : cubes.Nonempty := ⟨∅, (mem _).mpr (by simp [h0])⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image cubes Finset.card ne
  obtain ⟨hx,fx⟩ := (mem X).mp hX
  have eqG (j : ↥(cls G i)) : G j = G i := (Finset.mem_filter.mp j.property).2
  have missing (j : ↥(cls G i)) : ∃ k ∈ B j, k ∉ X := by
    by_contra! hh
    have cf := cone j X hh (by rw [eqG j]; exact hx)
    rw [fx] at cf
    contradiction
  choose k hk out using missing
  have sens (j : ↥(cls G i)) : k j ∈ up f X := by
    have free : k j ∉ G i := by
      rw [← eqG j]
      exact Finset.disjoint_left.mp (avoid j) (hk j)
    cases e : f (insert (k j) X) with
    | true => simp [up, out j, fx, e]
    | false =>
      have ny := (mem _).mpr (And.intro (by
        apply Finset.disjoint_left.mpr
        intro a ha ga
        rcases Finset.mem_insert.mp ha with h | h
        · exact free (h ▸ ga)
        · exact Finset.disjoint_left.mp hx h ga) e)
      have hh := hmax _ ny
      rw [Finset.card_insert_of_notMem (out j)] at hh
      omega
  let hit (j : ↥(cls G i)) : ↥(up f X) := ⟨k j, sens j⟩
  have inj : Function.Injective hit := by
    intro a b he
    have eq : k a = k b := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hn
    exact Finset.disjoint_left.mp (dis a b hn) (hk a) (eq.symm ▸ hk b)
  have le : (cls G i).card ≤ (up f X).card := by
    simpa using Fintype.card_le_of_injective hit inj
  exact lt_of_le_of_lt (by exact_mod_cast le) (cap X fx)

end GuardPacking
```
