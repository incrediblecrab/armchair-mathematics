```lean
namespace FiveRowCertificate

open _root_.Problem.Problem (signedNeighbor signedNeighbor_row)

abbrev I := Fin 5

def pred (j : I) : Finset I := {j - 1, j - 2}

def closure (A : Finset I) : Finset I := A ∪ A.biUnion pred

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask_test :
    ∀ A : Finset I, 2 * A.card ≤ (closure A).card ↔ A.card ≤ 2 := by
  decide

variable {V : Type} [Fintype V]

noncomputable def mask (r : V → V → Prop) (e : I → V) (w : V) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => r (e i) w)

theorem column_bound (r : V → V → Prop) (hr : IsOriented r) (e : I → V)
    (core : ∀ i j, i ∈ pred j → r (e i) (e j)) (w : V) :
    (∑ i : I, signedNeighbor r (e i) w) ≤
      2 * ((mask r e w).card : ℤ) - (closure (mask r e w)).card := by
  classical
  let A := mask r e w
  have memA (i : I) : i ∈ A ↔ r (e i) w := by simp [A, mask]
  have hf (i : I) : w ∈ firstNeighbors r (e i) ↔ i ∈ A := by
    simpa [firstNeighbors] using (memA i).symm
  have hs {i : I} (hd : i ∈ closure A) (hn : i ∉ A) :
      w ∈ secondNeighbors r (e i) := by
    rcases Finset.mem_union.mp hd with ha | hb
    · exact (hn ha).elim
    · obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hb
      have h₁ := core i j hij
      have h₂ := (memA j).mp hj
      simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun h => hn ((memA i).mpr h), e j, h₁, h₂⟩
      intro he
      exact hr.asymmetric h₁ (he ▸ h₂)
  have bound (i : I) : signedNeighbor r (e i) w ≤
      2 * (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ closure A then 1 else 0) := by
    by_cases ha : i ∈ A
    · have hd : i ∈ closure A := Finset.mem_union_left _ ha
      by_cases h : w ∈ secondNeighbors r (e i) <;>
        simp [signedNeighbor, hf i, ha, hd, h]
    · by_cases hd : i ∈ closure A
      · simp [signedNeighbor, hf i, ha, hd, hs hd ha]
      · by_cases h : w ∈ secondNeighbors r (e i) <;>
          simp [signedNeighbor, hf i, ha, hd, h]
  have count (s : Finset I) : (∑ i : I, if i ∈ s then (1 : ℤ) else 0) = s.card := by
    have he : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ s), (1 : ℤ) := by
        rw [Finset.sum_filter]
      _ = _ := by rw [he]; simp
  calc
    _ ≤ ∑ i : I, (2 * (if i ∈ A then (1 : ℤ) else 0) -
        (if i ∈ closure A then 1 else 0)) := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, count, count]

theorem total_gap_bound (r : V → V → Prop) (hr : IsOriented r) (e : I → V)
    (core : ∀ i j, i ∈ pred j → r (e i) (e j)) :
    (∑ i : I, (((firstNeighbors r (e i)).card : ℤ) - (secondNeighbors r (e i)).card)) ≤
      ∑ w : V, (2 * ((mask r e w).card : ℤ) - (closure (mask r e w)).card) := by
  simp_rw [← signedNeighbor_row]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun w _ => column_bound r hr e core w)

theorem good_in_core (r : V → V → Prop) (hr : IsOriented r) (e : I → V)
    (core : ∀ i j, i ∈ pred j → r (e i) (e j))
    (hm : ∀ w, (mask r e w).card ≤ 2) :
    ∃ i : I, (firstNeighbors r (e i)).card ≤ (secondNeighbors r (e i)).card := by
  classical
  have hcol (w : V) : 2 * ((mask r e w).card : ℤ) - (closure (mask r e w)).card ≤ 0 := by
    have h := (mask_test (mask r e w)).mpr (hm w)
    omega
  have ht := (total_gap_bound r hr e core).trans (Finset.sum_nonpos (fun w _ => hcol w))
  by_contra! hbad
  have hrow (i : I) : 0 < ((firstNeighbors r (e i)).card : ℤ) -
      (secondNeighbors r (e i)).card := sub_pos.mpr (by exact_mod_cast hbad i)
  exact (not_lt_of_ge ht) (Finset.sum_pos' (fun i _ => (hrow i).le)
    ⟨0, Finset.mem_univ _, hrow 0⟩)

end FiveRowCertificate
```
