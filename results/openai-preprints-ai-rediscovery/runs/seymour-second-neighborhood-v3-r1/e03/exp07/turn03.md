```lean
namespace FixedPaleyRows

open HallPaley (X)
open _root_.Problem.Problem (signedNeighbor good_of_blowup_dual)

def L : Finset X := Finset.univ \ HallPaley.H

def firstSources (w : X) : Finset X :=
  L.filter (fun i => HallPaley.r i w)

def forcedSecondSources (w : X) : Finset X :=
  L.filter (fun i => w ≠ i ∧ ¬ HallPaley.r i w ∧
    ∃ u ∈ L, HallPaley.r i u ∧ HallPaley.r u w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem column_counts :
    ∀ w : X, (firstSources w).card = 2 ∧
      (forcedSecondSources w).card = (if w ∈ L then 2 else 3) := by
  decide

theorem one_mem_L : (1 : X) ∈ L := by decide

def PreservesRows (q : X → X → Prop) : Prop :=
  ∀ i ∈ L, ∀ w, q i w ↔ HallPaley.r i w

theorem indicator_column {V : Type} [Fintype V] [DecidableEq V]
    (s : Finset V) (q : V → V → Prop) (w : V) :
    (∑ i, (if i ∈ s then (1 : ℤ) else 0) * signedNeighbor q i w) =
      ((s.filter (fun i => w ∈ firstNeighbors q i)).card : ℤ) -
      ((s.filter (fun i => w ∈ secondNeighbors q i)).card : ℤ) := by
  classical
  have he : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  calc
    _ = ∑ i ∈ s, signedNeighbor q i w := by
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, he]
    _ = _ := by
      clear he
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        by_cases hf : w ∈ firstNeighbors q a <;>
          by_cases hs : w ∈ secondNeighbors q a <;>
          simp [signedNeighbor, Finset.filter_insert, hf, hs, ha] <;> omega

theorem completion_residual (q : X → X → Prop) (hq : PreservesRows q) (w : X) :
    (∑ i, (if i ∈ L then (1 : ℤ) else 0) * signedNeighbor q i w) ≤
      (if w ∈ L then 0 else -1) := by
  classical
  have hf : L.filter (fun i => w ∈ firstNeighbors q i) = firstSources w := by
    ext i
    simp only [firstSources, firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right (fun hi => hq i hi w)
  have hs : forcedSecondSources w ⊆ L.filter (fun i => w ∈ secondNeighbors q i) := by
    intro i hi
    obtain ⟨hil, hwi, hn, u, hul, hiu, huw⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨hil, ?_⟩
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hwi, fun h => hn ((hq i hil w).mp h), u,
      (hq i hil u).mpr hiu, (hq u hul w).mpr huw⟩
  have hc := Finset.card_le_card hs
  obtain ⟨h₁, h₂⟩ := column_counts w
  rw [indicator_column, hf, h₁]
  by_cases hw : w ∈ L
  · rw [if_pos hw] at h₂ ⊢
    omega
  · rw [if_neg hw] at h₂ ⊢
    omega

theorem blowup_completion {W : Type} [Fintype W] {q : X → X → Prop}
    (ho : IsOriented q) (hq : PreservesRows q) {p : W → X}
    (hp : Function.Surjective p) :
    ∃ a : W,
      (firstNeighbors (fun u v => q (p u) (p v)) a).card ≤
      (secondNeighbors (fun u v => q (p u) (p v)) a).card := by
  classical
  apply good_of_blowup_dual ho hp (fun i => if i ∈ L then (1 : ℤ) else 0)
  · intro i
    split <;> decide
  · exact ⟨1, by simp [one_mem_L]⟩
  · intro w
    exact (completion_residual q hq w).trans (by split <;> decide)

end FixedPaleyRows
```
