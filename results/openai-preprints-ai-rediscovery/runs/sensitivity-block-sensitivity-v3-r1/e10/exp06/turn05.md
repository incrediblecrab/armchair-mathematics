```lean
namespace SpanRepair

open _root_.Problem.Problem.N60Repair

def Represents {I : Type} (f : (I → Bool) → Bool) (B : Finset I) (i : I) : Prop :=
  ∃ A ⊆ B, A.Nonempty ∧ ∀ z, f (flip z {i}) = f (flip z A)

noncomputable def spanDirs {I : Type} (f : (I → Bool) → Bool)
    (U B : Finset I) : Finset I := U.filter (Represents f B)

def Dead {I : Type} (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) : Prop :=
  ∀ A ⊆ B, f (flip y A) = f y

noncomputable def lost {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : K → Finset I) (i : I) : Finset K :=
  Finset.univ.filter fun k => Dead f (flip x {i}) (W k)

private theorem swap {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext j
  by_cases a : j ∈ A <;> by_cases b : j ∈ B <;> simp [flip, a, b]

private theorem remove_bits {I : Type} [DecidableEq I] (x : I → Bool)
    (A B : Finset I) (sub : A ⊆ B) :
    flip (flip x B) A = flip x (B \ A) := by
  funext j
  by_cases a : j ∈ A
  · simp [flip, a, sub a]
  · simp [flip, a]

private theorem restore_bits {I : Type} [DecidableEq I] (x : I → Bool)
    (A B : Finset I) (sub : A ⊆ B) :
    flip (flip x (B \ A)) A = flip x B := by
  funext j
  by_cases a : j ∈ A
  · simp [flip, a, sub a]
  · simp [flip, a]

private theorem reach {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) (i : I) (h : Represents f B i) :
    ∃ T ⊆ B, f (flip (flip x {i}) T) = f (flip x B) := by
  classical
  obtain ⟨A, sub, _, eq⟩ := h
  refine ⟨B \ A, Finset.sdiff_subset, ?_⟩
  rw [swap, eq, restore_bits x A B sub]

theorem joint_charge {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card)) (U : Finset I) :
    (∑ k, (spanDirs f U (W k)).card) +
      (∑ i ∈ U.filter (fun i => f (flip x {i}) = f x), (lost f x W i).card) ≤
      Fintype.card K * sensitivity f := by
  classical
  let V := U.filter fun i => f (flip x {i}) = f x
  let L (k : K) := V.filter fun i => Dead f (flip x {i}) (W k)
  have tight := squeeze floor x W pack.1 rfl (fun k => ⟨W k, Finset.Subset.rfl, pack.2 k⟩)
  have neutral {i : I} (h : i ∈ V) : f (flip x {i}) = f x := (Finset.mem_filter.mp h).2
  have cap (k : K) : (spanDirs f U (W k)).card + (L k).card ≤ sensitivity f := by
    have sep : Disjoint (spanDirs f U (W k)) (L k) := by
      apply Finset.disjoint_left.mpr
      intro i hi hl
      obtain ⟨T, sub, eq⟩ := reach f x (W k) i (Finset.mem_filter.mp hi).2
      obtain ⟨hv, dead⟩ := Finset.mem_filter.mp hl
      exact pack.2 k (eq.symm.trans ((dead T sub).trans (neutral hv)))
    have hits : spanDirs f U (W k) ∪ L k ⊆
        Finset.univ.filter (fun i => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hs | hl
      · obtain ⟨A, sub, hn, eq⟩ := (Finset.mem_filter.mp hs).2
        have proper : W k \ A ≠ W k := by
          intro e
          obtain ⟨j, hj⟩ := hn
          have bad : j ∈ W k \ A := e.symm ▸ sub hj
          exact (Finset.mem_sdiff.mp bad).2 hj
        have same : f (flip x (W k \ A)) = f x := by
          by_contra h
          exact proper ((tight k _ Finset.sdiff_subset).1 h)
        rw [eq, remove_bits x A (W k) sub, same]
        exact (pack.2 k).symm
      · obtain ⟨hv, dead⟩ := Finset.mem_filter.mp hl
        rw [swap, dead (W k) Finset.Subset.rfl, neutral hv]
        exact (pack.2 k).symm
    calc
      _ = (spanDirs f U (W k) ∪ L k).card := (Finset.card_union_of_disjoint sep).symm
      _ ≤ sensitivityAt f (flip x (W k)) := Finset.card_le_card hits
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  have count : (∑ k, (L k).card) = ∑ i ∈ V, (lost f x W i).card := by
    calc
      _ = ∑ k, ∑ i ∈ V, if Dead f (flip x {i}) (W k) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_filter]
        simp [L]
      _ = ∑ i ∈ V, ∑ k, if Dead f (flip x {i}) (W k) then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simp [lost]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => cap k)
  rw [Finset.sum_add_distrib, count] at h
  simpa [V] using h

theorem full_span {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card)) (U : Finset I)
    (owner : ∀ i ∈ U, ∃ k, i ∈ W k) :
    (U.filter (fun i => f (flip x {i}) = f x)).card + (∑ k, (spanDirs f U (W k)).card) ≤
      Fintype.card K * sensitivity f := by
  classical
  let V := U.filter fun i => f (flip x {i}) = f x
  have low : V.card ≤ ∑ i ∈ V, (lost f x W i).card := by
    calc
      _ = ∑ _i ∈ V, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hu, hn⟩ := Finset.mem_filter.mp hi
        obtain ⟨d, hd⟩ := owner i hu
        obtain ⟨k, _, hk⟩ := some_loss f x W pack floor d hd hn
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have cap := joint_charge f x W pack floor U
  change (∑ k, (spanDirs f U (W k)).card) + (∑ i ∈ V, (lost f x W i).card) ≤ _ at cap
  change V.card + _ ≤ _
  omega

end SpanRepair
```
